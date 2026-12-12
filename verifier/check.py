"""Check one record on standard input."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from spectral_inertia.exact_qi import CertError
from spectral_inertia.records import MAX_BYTES, verify_record


if __name__ == "__main__":
    try:
        verify_record(sys.stdin.buffer.read(MAX_BYTES + 1))
    except CertError:
        sys.exit(1)
    print("OK")
