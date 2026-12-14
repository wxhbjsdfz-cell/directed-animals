"""Reproduce all tabulated counts and check the model in several representations."""
from __future__ import annotations

import argparse
import csv
from decimal import Decimal, localcontext
from hashlib import sha256
from math import comb
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from common.adsorption import critical, density, finite_mean
from common.layers import layer_rows
from common.series import coefficients, contact_rows, lagrange, phi

# SHA-256 of the normalized two-column b-files retrieved on 2026-12-14.
# Lines beginning with # and empty lines are omitted. See VERIFICATION.md.
REFERENCE = {
    "011791": (16, "8b5fbed1e6f6a231daaa78d57a134fff561969368321a658b395adb0ee72b79b"),
    "011792": (13, "38c5a348676a979f9ddfb2070532b77ddd9fe9514e2fb1c5b5e8c1fa01e1ed3c"),
    "259757": (531, "616cdcefdc4270dc4f8cea29b64f48a4fc9282458f8e078ce36471c59c373058"),
    "295537": (501, "158b521b8855ac2eafd1b422879744af0656303a2eccd8920b02aab186e5635e"),
}


def require(test: bool, label: str) -> None:
    if not test:
        raise AssertionError(label)


def table(values: list[int]) -> bytes:
    return "".join(f"{i} {v}\n" for i, v in enumerate(values)).encode("ascii")


def reference(number: str, values: list[int], folder: Path | None) -> None:
    n, digest = REFERENCE[number]
    require(len(values) >= n, f"A{number} insufficient data")
    require(sha256(table(values[:n])).hexdigest() == digest, f"A{number} digest")
    if folder is None:
        return
    # Permit a later extension of the table but require every archived entry.
    lines = (folder / f"b{number}.txt").read_text(encoding="utf-8").splitlines()
    actual = [tuple(map(int, line.split())) for line in lines
              if line.strip() and not line.lstrip().startswith("#")]
    require(len(actual) >= n, f"A{number} truncated b-file")
    for i, pair in enumerate(actual[:len(values)]):
        require(pair == (i, values[i]), f"A{number} mismatch at {i}")


def brute(k: int, limit: int) -> list[list[int]]:
    """Grow literal point sets one site at a time. No layer representation."""
    animals = {frozenset({(0, 0)})}
    rows = [[0]]
    for n in range(1, limit + 1):
        row = [0] * (n + 1)
        for patch in animals:
            c = sum(2 * i == (k - 1) * j for i, j in patch)
            row[c] += 1
        rows.append(row)
        if n < limit:
            animals = {patch | {(i + h, j + 1)}
                       for patch in animals for i, j in patch for h in range(k)
                       if (i + h, j + 1) not in patch
                       and 2 * (i + h) <= (k - 1) * (j + 1)}
    return rows


def independent_polynomial(k: int, width: int) -> list[int]:
    """Brute force the auxiliary independent sets as a polynomial in z."""
    # Even k: one vertex per position. Odd k: both colours at each position.
    sites = [(x, x % 2) for x in range(width)] if k % 2 == 0 else [
        (x, c) for x in range(width) for c in (0, 1)]
    radius = k - 1 if k % 2 == 0 else k // 2
    forbidden = [(1 << i) | (1 << j)
                 for i, (a, c) in enumerate(sites)
                 for j, (b, d) in enumerate(sites[:i])
                 if c != d and abs(a - b) <= radius]
    counts = [0] * (width + 1)
    for s in range(1 << len(sites)):
        if not any(s & pair == pair for pair in forbidden):
            counts[s.bit_count()] += 1
    return counts


def strip_test(k: int) -> None:
    g = 1 + k % 2
    a, b = 2 // g, (k + 1) // g
    upto = 13 if g == 1 else 7
    zz = [independent_polynomial(k, i) for i in range(upto + 1)]
    for n in range(min(b, upto + 1)):
        # Below the recurrence threshold all opposite-colour pairs conflict.
        u, v = ((n + 1) // 2, n // 2) if g == 1 else (n, n)
        initial = [1] + [comb(u, j) + comb(v, j) for j in range(1, n + 1)]
        require(zz[n] == initial, f"short strip k={k}, width={n}")
    for n in range(b, upto + 1):
        expected = [0] * (n + 1)
        for i, v in enumerate(zz[n - a]):
            expected[i] += v
            expected[i + 1] += v
        for i, v in enumerate(zz[n - b]):
            expected[i + 1] += v
        require(zz[n] == expected, f"strip k={k}, width={n}")


def adsorption_test(k: int) -> None:
    """Check the critical point independently in the variable F and test limits."""
    with localcontext() as ctx:
        ctx.prec = 50
        g = 1 + k % 2
        cp = critical(k)
        y = (cp.tau - 1) / g
        p = dp = ddp = Decimal(0)
        for c in reversed(phi(k)):
            p, dp, ddp = y * p + c, y * dp + p, y * ddp + 2 * dp
        err = Decimal("1e-40")
        require(abs(cp.rho * p - y) < err, f"critical F, k={k}")
        require(abs(cp.rho * dp - 1) < err, f"critical derivative, k={k}")
        require(abs((cp.amplitude/g)**2 - 2*p/ddp) < err, f"amplitude, k={k}")
        if k == 2 or k % 2:
            known = 3 if k == 2 else (k + 1) // 2
            require(abs(cp.weight - known) < err, f"threshold, k={k}")
        require(density(k, Decimal(1)) == density(k, cp.weight) == 0, "zero density")
        eps = Decimal("1e-14")
        slope = density(k, cp.weight * (1 + eps)) / eps
        require(abs(slope - cp.scale**2 / 2) < Decimal("1e-11"), f"slope, k={k}")
        curve = [density(k, cp.weight * n) for n in (2, 3, 10, 10**24)]
        require(all(u < v for u, v in zip([0] + curve, curve)), f"density, k={k}")
        require(abs(curve[-1] - Decimal(g)/2) < Decimal("1e-10"), f"saturation, k={k}")


def check_case(k: int, seq: str, alt: str, direct: int, folder: Path | None) -> None:
    base = ROOT / f"OEIS-A{seq}"
    actual = coefficients(k, 1001)
    require(lagrange(k, 1001) == actual, f"two algebraic methods, k={k}")
    reference(seq, actual[1:], folder)
    reference(alt, [1] + actual[1:], folder)
    require((base / "results/counts.txt").read_bytes() == table(actual[1:]),
            f"committed counts, k={k}")
    by_contact = contact_rows(k, 50)
    require([sum(row) for row in by_contact] == actual[:51], f"wall totals, k={k}")
    expected = [["n", "sites", "contacts", "count"]]
    for n, row in enumerate(by_contact):
        for c, value in enumerate(row):
            if value:
                require(value > 0 and 1 <= c <= (n + 1) // 2, f"wall support {k},{n},{c}")
                expected.append(list(map(str, (n - 1, n, c, value))))
    with (base / "results/contacts.csv").open(newline="", encoding="utf-8") as f:
        require(list(csv.reader(f)) == expected, f"committed contacts, k={k}")
    require(layer_rows(k, direct) == by_contact[:direct + 1], f"grid, k={k}")
    for method in ("grid", "lagrange", "series"):
        out = subprocess.check_output([sys.executable, str(base / "code/count.py"),
                                       "8", "--method", method], text=True)
        require(out == table(actual[1:10]).decode(), f"command {method}, k={k}")
    for method in ("grid", "series"):
        out = subprocess.check_output([sys.executable, str(base / "code/count.py"),
                                       "8", "--contacts", "--method", method], text=True)
        prefix = [expected[0]] + [r for r in expected[1:] if int(r[0]) <= 8]
        require(list(csv.reader(out.splitlines())) == prefix, f"contacts {method}, k={k}")
    print(f"A{seq} and A{alt} PASS | n=0..1000 | grid through {direct} sites"
          f" | last grid sum {actual[direct]}", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bfiles", type=Path, help="directory of downloaded OEIS b-files")
    args = parser.parse_args()
    require(phi(4) == [1, 2, 4, 3, 1], "four-step polynomial")
    require(phi(6) == [1, 3, 9, 13, 11, 5, 1], "six-step polynomial")
    for k in range(2, 11):
        strip_test(k)
        adsorption_test(k)
        by_contact = contact_rows(k, 8)
        require(layer_rows(k, 8) == by_contact, f"small layers k={k}")
        require(lagrange(k, 8) == [sum(row) for row in by_contact], f"Lagrange k={k}")
        require(brute(k, 5) == by_contact[:6], f"literal sets k={k}")
        for row in by_contact[1:]:
            weights = [value * 3**c for c, value in enumerate(row)]
            mean = Decimal(sum(c * v for c, v in enumerate(weights))) / sum(weights)
            require(finite_mean(row, Decimal(3)) == mean, f"mean k={k}")
    print("k=2..10 PASS | literal point sets to size 5 | layers and contacts to size 8"
          " | brute-force interval recurrences", flush=True)
    print("Adsorption PASS | characteristic equations, means, slopes and saturation",
          flush=True)
    check_case(4, "011791", "259757", 20, args.bfiles)
    check_case(6, "011792", "295537", 16, args.bfiles)
    print("All checks passed.")


if __name__ == "__main__":
    main()
