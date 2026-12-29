"""Answer labels: the content of the last \\boxed{} after normalization.

Two generations collide when their labels are equal as strings, so
equivalent answers that are written differently keep different labels.
"""

import re
import unicodedata
from fractions import Fraction

INVALID = "INVALID"
IGNORED = ["\\left", "\\right", "\\,", "\\!", "\\;", "\\:"]
IGNORED += ["\\quad", "\\qquad"]
NUMBER = re.compile(r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:/[+-]?\d+)?")
LATEX_FRACTION = re.compile(r"\\frac\{([+-]?\d+)\}\{([+-]?\d+)\}")


def normalize(answer: str) -> str:
    """Return the canonical form of an answer.

    Unicode is normalized; whitespace, spacing commands, \\left and
    \\right are removed; and integers, decimals and fractions written as
    a/b or \\frac{a}{b} are reduced. Other answers are kept as text.
    """
    text = unicodedata.normalize("NFKC", answer).strip().strip("$")
    for command in IGNORED:
        text = text.replace(command, "")
    text = text.replace("\\dfrac", "\\frac").replace("\\tfrac", "\\frac")
    text = re.sub(r"\s+", "", text)
    fraction = LATEX_FRACTION.fullmatch(text)
    try:
        if fraction:
            return str(Fraction(int(fraction[1]), int(fraction[2])))
        if NUMBER.fullmatch(text):
            return str(Fraction(text))
    except (ValueError, ZeroDivisionError):
        pass
    return text


def boxed(text: str) -> str | None:
    """Return the content of the last complete \\boxed{}, if any."""
    found = None
    for match in re.finditer(r"\\boxed\s*\{", text):
        start, depth, escaped = match.end(), 1, False
        for i in range(start, len(text)):
            if escaped:
                escaped = False
            elif text[i] == "\\":
                escaped = True
            elif text[i] == "{":
                depth += 1
            elif text[i] == "}":
                depth -= 1
                if depth == 0:
                    found = text[start:i]
                    break
    return found


def answer_label(text: str, finish_reason: str) -> str:
    """Return the label of a generation.

    Generations that were cut off at the token limit or have no boxed
    answer all share the label INVALID.
    """
    answer = None if finish_reason == "length" else boxed(text)
    return (normalize(answer) if answer is not None else "") or INVALID
