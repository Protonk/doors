"""Run the Python experiments with python3 -m examples.<name> from the root."""

from pathlib import Path


OUTPUT = Path(__file__).resolve().parents[1] / "out"


def output_path(name):
    """Keep local renders separate from published figures."""
    OUTPUT.mkdir(exist_ok=True)
    return OUTPUT / name
