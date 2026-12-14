"""Numerical consequences of the wall-contact formula.

The finite-size counts are exact integers. Limiting constants are numerical
values of proved formulas, not rigorously rounded interval enclosures.
"""
from dataclasses import dataclass
from decimal import Decimal, localcontext


@dataclass(frozen=True)
class Critical:
    k: int
    tau: Decimal
    rho: Decimal
    amplitude: Decimal  # coefficient of -sqrt(1-x/rho) in Q
    r: Decimal
    r1: Decimal

    @property
    def weight(self) -> Decimal:
        return 1 / self.r

    @property
    def scale(self) -> Decimal:
        """At criticality Pr(C_N/sqrt(N) > y) tends to exp(-(y/scale)^2)."""
        return 2 * self.r / self.r1


def critical(k: int) -> Critical:
    if not isinstance(k, int) or k < 2:
        raise ValueError("k must be an integer >= 2")
    g = 1 + k % 2
    a, b = 2 // g, (k + 1) // g
    with localcontext() as ctx:
        ctx.prec += 12
        lo, hi = Decimal(1), Decimal(3)
        for _ in range(4 * ctx.prec):
            t = (lo + hi) / 2
            if (b - a) * t**b - b * t**(b - a) - a < 0:
                lo = t
            else:
                hi = t
        tau = (lo + hi) / 2
        rho = a / (b * tau**(b - a))
        amp = (2 * (tau**a - 1) * tau**(2 - a) / (a * (b - a))).sqrt()
        r = 1 - (1 + rho) / tau
        r1 = amp * (1 + rho) / tau**2
        return Critical(k, tau, rho, amp, r, r1)


def density(k: int, weight: Decimal) -> Decimal:
    """Return the limiting expected wall fraction, with weight per contact."""
    if weight <= 0:
        raise ValueError("weight must be positive")
    cp = critical(k)
    if weight <= cp.weight:
        return Decimal(0)
    g = 1 + k % 2
    a, b = 2 // g, (k + 1) // g
    # Parameterise the pole by Q=t, x=(t^a-1)/(1+t^b).
    with localcontext() as ctx:
        ctx.prec += 8
        lo, hi = Decimal(1), cp.tau
        for _ in range(4 * ctx.prec):
            t = (lo + hi) / 2
            x = (t**a - 1) / (1 + t**b)
            if weight * (1 - (1 + x) / t) < 1:
                lo = t
            else:
                hi = t
        t = (lo + hi) / 2
        x = (t**a - 1) / (1 + t**b)
        dx = (a * t**(a - 1) - x * b * t**(b - 1)) / (1 + t**b)
        dr = (1 + x - t * dx) / t**2
        return dx / (weight * x * dr)


def finite_mean(row: list[int], weight: Decimal) -> Decimal:
    if weight <= 0 or not any(row):
        raise ValueError("need positive weight and a nonempty population")
    # Evaluate w Z'(w) and Z(w) using Horner's rule.
    z = dz = Decimal(0)
    for c in range(len(row) - 1, -1, -1):
        z = weight * z + row[c]
        dz = weight * dz + c * row[c]
    return dz / z
