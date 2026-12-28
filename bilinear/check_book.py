"""Replay the integer checks accompanying Binary43_book.pdf. Python 3.10+."""
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise SystemExit("Enable assertion checking before running this program.")

base = Path(__file__).resolve().parent
checks = base / "checks"

def replay(script, *args, expected=None):
    print(f"Checking {script}", flush=True)
    result = subprocess.run([sys.executable, "-B", script, *args],
                            check=True, cwd=checks,
                            capture_output=False if not expected else True,
                            text=True)
    if expected and result.stdout != (checks / expected).read_text():
        print(result.stdout)
        raise RuntimeError(f"Output differs from {expected}")

replay("CheckFlag30.py")
replay("check_gains.py")
replay("check_short.py")
replay("check_rectangle.py")
replay("check_coverage.py", expected="coverage.txt")
replay("check_independent.py", expected="independent.txt")
replay("check_incidences.py")
replay("check_block.py")
replay("check_rows.py")
replay("check_square.py")
replay("check_nine.py", expected="nine.txt")
replay("CheckPriceBoth.py", expected="prices.txt")
replay("CheckPriceEight.py", "pn9.txt", "pn8.txt", expected="eight.txt")
replay("CheckPriceSeven.py", "pn8.txt", "pn7.txt", expected="seven.txt")
replay("CheckSquareSeven.py", "pn7.txt", expected="square7.txt")
replay("../check_count.py")
print("All calculations passed.")
