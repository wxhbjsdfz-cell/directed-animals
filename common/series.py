"""Exact integer series for half-plane directed animals. Python 3.10+.

k is the outdegree. Coefficient indices throughout this module are site counts,
including the source. The two OEIS entries use n = number of sites - 1.
"""
from math import comb


def _validate(k: int, limit: int) -> None:
    if not isinstance(k, int) or k < 2:
        raise ValueError("outdegree k must be an integer >= 2")
    if not isinstance(limit, int) or limit < 0:
        raise ValueError("the degree bound must be a nonnegative integer")


def _exact(a: int, b: int) -> int:
    q, r = divmod(a, b)
    if r:
        raise ArithmeticError(f"inexact division by {b}")
    return q


def coefficients(k: int, limit: int) -> list[int]:
    """Return [0, f_1, ..., f_limit] via Q^a = 1 + x + x Q^b.

    Q = 1 + g F, g = gcd(2,k-1), a = 2/g, b = (k+1)/g.
    Given Q through n, get D_n = [x^n]Q^b from Q D' = b D Q'.
    Neither symbolic software nor a table of initial terms is used.
    """
    _validate(k, limit)
    g = 1 + k % 2
    b = (k + 1) // g
    q, d = [1], [1]
    for n in range(1, limit + 1):
        v = d[n - 1] + int(n == 1)
        if g == 1:
            v = _exact(v - sum(q[i] * q[n - i] for i in range(1, n)), 2)
        q.append(v)
        if n < limit:
            d.append(_exact(sum(((b + 1) * i - n) * q[i] * d[n - i]
                                for i in range(1, n + 1)), n))
    return [0] + [_exact(v, g) for v in q[1:]]


def phi(k: int) -> list[int]:
    """Ascending coefficients of the polynomial Phi in F = x Phi(F)."""
    _validate(k, 0)
    if k % 2:
        b = (k + 1) // 2
        return [1] + [comb(b, j) << (j - 1) for j in range(1, b + 1)]
    return [1] + [sum(comb(h, j - 1) for h in range(1, k, 2))
                  for j in range(1, k + 1)]


def lagrange(k: int, limit: int) -> list[int]:
    """Independent coefficient extraction f_n = [u^(n-1)] Phi(u)^n / n."""
    _validate(k, limit)
    poly = phi(k)
    power = [1] + [0] * limit
    out = [0]
    for n in range(1, limit + 1):
        for j in range(min(n * (len(poly) - 1), limit - 1), 0, -1):
            power[j] += sum(poly[h] * power[j - h]
                            for h in range(1, min(len(poly) - 1, j) + 1))
        out.append(_exact(power[n - 1], n))
    return out


def contact_rows(k: int, limit: int) -> list[list[int]]:
    """Row n, column c counts animals with n sites, c on the wall.

    Weight the source too. The return series is R = (g F - x)/(1 + g F).
    The coefficient of weight w^c is F(1 - R) R^(c-1), c >= 1.
    Returns triangular integer rows including the zero column.
    """
    f = coefficients(k, limit)
    g = 1 + k % 2
    r = [0] * (limit + 1)
    for n in range(1, limit + 1):
        r[n] = g * f[n] - (n == 1) - g * sum(f[i] * r[n - i] for i in range(1, n))
    rows = [[0] * (n + 1) for n in range(limit + 1)]
    for n in range(1, limit + 1):
        rows[n][1] = f[n] - sum(f[i] * r[n - i] for i in range(1, n))
        for c in range(2, n + 1):
            rows[n][c] = sum(rows[i][c - 1] * r[n - i] for i in range(c - 1, n))
    return rows
