"""Generate the answer pools of Appendix F.1 with vLLM.

Every generation is a separate request with its own random seed, so the
generations for a problem are independent. Requests cycle through the
problems of a benchmark, which gives all its problems the same number of
generations up to one. The totals are those of the paper. Every batch of
64 requests is appended to <output>/<model>.jsonl, one line per
generation, and an interrupted run continues where the file ends.
"""

import argparse
import itertools
import json
from pathlib import Path

from vllm import LLM, SamplingParams

from answers.labels import answer_label
from answers.problems import (
    MAX_TOKENS,
    MODELS,
    chat_prompt,
    load_problems,
    request_seed,
)

GENERATIONS = {
    "7b": {"math500": 43_456, "aime2024": 1_920, "aime2025": 1_920},
    "1.5b": {"math500": 163_648},
}
BATCH = 64


def main() -> None:
    """Generate all missing answers of one model."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", choices=MODELS, required=True)
    parser.add_argument(
        "--output", type=Path, default=Path("generated/answers/pools")
    )
    parser.add_argument(
        "--limit", type=int, help="number of generations per benchmark"
    )
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    path = args.output / f"{args.model}.jsonl"
    done = set()
    if path.exists():
        with path.open(encoding="utf-8") as stream:
            rows = map(json.loads, stream)
            done = {(r["benchmark"], r["problem"], r["sample"]) for r in rows}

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
    for benchmark, total in GENERATIONS[args.model].items():
        if args.limit is not None:
            total = min(args.limit, total)
        problems = load_problems(benchmark)
        prompts = [chat_prompt(llm.get_tokenizer(), p) for p in problems]
        keys = ((i % len(problems), i // len(problems)) for i in range(total))
        missing = (key for key in keys if (benchmark, *key) not in done)
        for batch in itertools.batched(missing, BATCH):
            parameters = [
                SamplingParams(
                    temperature=1.0,
                    max_tokens=MAX_TOKENS[benchmark],
                    seed=request_seed(
                        "pool", args.model, benchmark, problem, sample
                    ),
                )
                for problem, sample in batch
            ]
            results = llm.generate([prompts[p] for p, _ in batch], parameters)
            lines = []
            for (problem, sample), result in zip(batch, results):
                output = result.outputs[0]
                row = {
                    "model": args.model,
                    "benchmark": benchmark,
                    "problem": problem,
                    "sample": sample,
                    "label": answer_label(output.text, output.finish_reason),
                    "finish_reason": output.finish_reason,
                    "text": output.text,
                }
                lines.append(json.dumps(row, ensure_ascii=False) + "\n")
            with path.open("a", encoding="utf-8") as stream:
                stream.write("".join(lines))


if __name__ == "__main__":
    main()
