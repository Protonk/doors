"""Run the Python experiments with python3 -m python.examples.<name> from the root."""

from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / "out"


def output_path(name):
    """Keep local renders separate from published figures."""
    OUTPUT.mkdir(exist_ok=True)
    return OUTPUT / name
