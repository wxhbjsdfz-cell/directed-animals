#!/usr/bin/env python3
"""Generate OEIS A011791 from the wall model, starting at n=0."""
import sys
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    from common.cli import run
    run(4, "A011791")
