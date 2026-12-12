"""Re-run two slices of the modular search for MathOverflow 508886, Q1.

Pure Python 3.8+. The slices are selected after discovery. This is not a
census of all triples. The proofs of the reported hits are in TwoTriples.lean.
"""
from math import gcd, isqrt


def cube_roots_to_test(seven_full, coefficient, sign, lower, upper):
    """Keep v when coefficient*v^3 + sign*seven_full can be square locally."""
    residues, period = [0], 1
    for modulus in (64, 7, 13, 19):
        squares = {i * i % modulus for i in range(modulus)}
        acceptable = {
            i for i in range(modulus)
            if (coefficient * i**3 + sign * seven_full) % modulus in squares
        }
        residues = [
            r + period * j
            for r in residues
            for j in range(modulus)
            if (r + period * j) % modulus in acceptable
        ]
        period *= modulus
    for r in residues:
        yield from range(lower + (r - lower) % period, upper, period)


def search(z, coefficient, sign, lower, upper):
    for v in cube_roots_to_test(z, coefficient, sign, lower, upper):
        y = coefficient * v**3
        x = y + sign * z
        if x <= 0 or isqrt(x)**2 != x or gcd(z, y) != 1:
            continue
        a, b, c = sorted((x, y, z))
        if a + b == c and c > 902_576_261_010_649:
            yield a, b, c


if __name__ == "__main__":
    hits = set(search(667**7, 11**4, -1, 1, 1_000_000))
    hits.update(search(5**9 * 179**7, 1, 1, 40_000_000, 45_000_000))
    for a, b, c in sorted(hits, key=lambda row: row[2]):
        print(f"{a} + {b} = {c}")
    expected = {334659627361425212759, 90324999851548061463616}
    if not expected.issubset({c for _, _, c in hits}):
        raise RuntimeError("Expected examples were not recovered.")
