"""Benchmarks, models, prompt and random seeds of the generations."""

import hashlib
import json

from huggingface_hub import hf_hub_download

MODELS = {
    "7b": (
        "Qwen/Qwen2.5-7B-Instruct",
        "a09a35458c702b33eeacc393d103063234e8bc28",
    ),
    "1.5b": (
        "Qwen/Qwen2.5-1.5B-Instruct",
        "989aa7980e4cf806f80c7fef2b1adb7bc71aa306",
    ),
}
BENCHMARKS = {
    "math500": (
        "HuggingFaceH4/MATH-500",
        "6e4ed1a2a79af7d8630a6b768ec859cb5af4d3be",
        "test.jsonl",
    ),
    "aime2024": (
        "HuggingFaceH4/aime_2024",
        "2fe88a2f1091d5048c0f36abc874fb997b3dd99a",
        "data/train-00000-of-00001.parquet",
    ),
    "aime2025": (
        "math-ai/aime25",
        "563bb8404243c5f09de6ec262f2db674fe5bce9b",
        "test.jsonl",
    ),
}
MAX_TOKENS = {"math500": 2048, "aime2024": 4096, "aime2025": 4096}
SYSTEM = "You are a helpful assistant."
REQUEST = (
    "Can you solve the following math problem? {problem} Please reason "
    "step by step, and put your final answer within \\boxed{{}}."
)


def load_problems(benchmark: str) -> list[str]:
    """Download a benchmark and return its problem statements in order."""
    repository, revision, name = BENCHMARKS[benchmark]
    path = hf_hub_download(
        repository, name, repo_type="dataset", revision=revision
    )
    if name.endswith(".parquet"):
        import pyarrow.parquet

        rows = pyarrow.parquet.read_table(path).to_pylist()
    else:
        with open(path, encoding="utf-8") as stream:
            rows = [json.loads(line) for line in stream]
    return [row["problem"] for row in rows]


def chat_prompt(tokenizer, problem: str) -> str:
    """Return the request for one problem in the model's chat template."""
    messages = [
        {"role": "system", "content": SYSTEM},
        {"role": "user", "content": REQUEST.format(problem=problem)},
    ]
    return tokenizer.apply_chat_template(
        messages, tokenize=False, add_generation_prompt=True
    )


def request_seed(*parts) -> int:
    """Return a 63-bit seed from the SHA-256 hash of the given parts."""
    text = "|".join(map(str, parts)).encode()
    return int.from_bytes(hashlib.sha256(text).digest()[:8], "little") >> 1
