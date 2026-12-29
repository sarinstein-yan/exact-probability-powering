"""Time both exact samplers with live generation (Appendix F.3).

The program picks problems by the concentration of their recorded
answers. For each one it requests fresh generations in batches of 32.
Both samplers at every k = 2, ..., 5 read this common stream in request
order and carry unused labels over to their next output. A problem ends
when both samplers at k = 4 have three outputs, or at the time cap. The
time of an output is the arrival of the batch that completes it plus the
sampler's own processing of that batch. One line per problem is appended
to <output>/latency_<model>.jsonl, and a restarted run skips the
problems in this file.
"""

import argparse
import json
import time
from pathlib import Path

from vllm import LLM, SamplingParams

from answers.incremental import CollisionMapCFTP, EarlyAbortRejection
from answers.labels import answer_label
from answers.pools import POWERS, Pool, load_pools
from answers.problems import (
    MAX_TOKENS,
    MODELS,
    chat_prompt,
    load_problems,
    request_seed,
)

BATCH = 32
TARGET_OUTPUTS = 3
CAP_SECONDS = {"1.5b": 300, "7b": 480}
SAMPLERS = {"cftp": CollisionMapCFTP, "rejection": EarlyAbortRejection}
# Data set, concentration and number of problems.
SELECTION = {
    "1.5b": [
        ("1.5B, MATH500", "diffuse", 30),
        ("1.5B, MATH500", "intermediate", 10),
        ("1.5B, MATH500", "concentrated", 10),
    ],
    "7b": [
        ("7B, MATH500", "diffuse", 15),
        ("7B, MATH500", "intermediate", 5),
        ("7B, MATH500", "concentrated", 5),
        ("7B, AIME", "diffuse", 7),
        ("7B, AIME", "intermediate", 7),
        ("7B, AIME", "concentrated", 1),
    ],
}


def select_problems(pools: list[Pool], model: str) -> list[Pool]:
    """Pick problems of each kind in a fixed pseudo-random order."""
    order = sorted(
        pools,
        key=lambda pool: request_seed("select", pool.benchmark, pool.problem),
    )
    selected = []
    for inputs, concentration, number in SELECTION[model]:
        matching = [
            pool
            for pool in order
            if (pool.inputs, pool.concentration) == (inputs, concentration)
        ]
        if len(matching) < number:
            raise SystemExit(
                f"The pools contain {len(matching)} {concentration} problems "
                f"for {inputs}, but {number} are needed. Generate the full "
                "pools first."
            )
        selected += matching[:number]
    return selected


def generate_batch(engine, prompt, requests, deadline) -> list[str] | None:
    """Return the labels of a batch, or None if the deadline came first.

    ``requests`` maps the names of the requests to their parameters.
    """
    labels = {}
    for name, parameters in requests.items():
        engine.add_request(name, prompt, parameters)
    while len(labels) < len(requests) and time.monotonic() < deadline:
        for result in engine.step():
            if result.finished and result.request_id in requests:
                output = result.outputs[0]
                labels[result.request_id] = answer_label(
                    output.text, output.finish_reason
                )
    if len(labels) < len(requests) or time.monotonic() > deadline:
        engine.abort_request([name for name in requests if name not in labels])
        return None
    return [labels[name] for name in requests]


def time_problem(engine, prompt: str, pool: Pool) -> dict:
    """Run all samplers on one problem and return their output times."""
    cap = CAP_SECONDS[pool.model]
    streams = {
        (method, k): {"sampler": build(k), "outputs": 0, "processing": 0.0}
        for method, build in SAMPLERS.items()
        for k in POWERS
    }
    outputs = []
    generations = 0
    start = time.monotonic()
    while any(streams[m, 4]["outputs"] < TARGET_OUTPUTS for m in SAMPLERS):
        names = [f"{pool.name}-{generations + i}" for i in range(BATCH)]
        requests = {
            name: SamplingParams(
                temperature=1.0,
                max_tokens=MAX_TOKENS[pool.benchmark],
                seed=request_seed("latency", name),
            )
            for name in names
        }
        labels = generate_batch(engine, prompt, requests, start + cap)
        if labels is None:
            break
        generations += BATCH
        arrival = time.monotonic() - start
        for (method, k), stream in streams.items():
            if stream["outputs"] == TARGET_OUTPUTS:
                continue
            begin = time.perf_counter()
            for label in labels:
                output = stream["sampler"].feed(label)
                if output is None:
                    continue
                spent = time.perf_counter() - begin
                stream["outputs"] += 1
                outputs.append(
                    {
                        "method": method,
                        "k": k,
                        "index": stream["outputs"],
                        "label": output,
                        "seconds": arrival + spent,
                        "processing_seconds": stream["processing"] + spent,
                    }
                )
                if stream["outputs"] == TARGET_OUTPUTS:
                    break
            stream["processing"] += time.perf_counter() - begin
    return {
        "model": pool.model,
        "benchmark": pool.benchmark,
        "problem": pool.problem,
        "concentration": pool.concentration,
        "cap_seconds": cap,
        "generations": generations,
        "outputs": outputs,
    }


def main() -> None:
    """Time the selected problems of one model."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", choices=MODELS, required=True)
    parser.add_argument(
        "--pools", type=Path, default=Path("generated/answers/pools")
    )
    parser.add_argument(
        "--output", type=Path, default=Path("generated/answers")
    )
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    path = args.output / f"latency_{args.model}.jsonl"
    done = set()
    if path.exists():
        with path.open(encoding="utf-8") as stream:
            rows = map(json.loads, stream)
            done = {(row["benchmark"], row["problem"]) for row in rows}

    repository, revision = MODELS[args.model]
    llm = LLM(
        model=repository,
        revision=revision,
        tokenizer_revision=revision,
        dtype="half",
        max_model_len=8192,
        max_num_seqs=BATCH,
        gpu_memory_utilization=0.88,
        enforce_eager=True,
    )
    problems = {}
    for pool in select_problems(load_pools(args.pools), args.model):
        if (pool.benchmark, pool.problem) in done:
            continue
        if pool.benchmark not in problems:
            problems[pool.benchmark] = load_problems(pool.benchmark)
        problem = problems[pool.benchmark][pool.problem]
        prompt = chat_prompt(llm.get_tokenizer(), problem)
        row = time_problem(llm.llm_engine, prompt, pool)
        with path.open("a", encoding="utf-8") as stream:
            stream.write(json.dumps(row, ensure_ascii=False) + "\n")
        print(f"{pool.name}: {len(row['outputs'])} outputs", flush=True)


if __name__ == "__main__":
    main()
