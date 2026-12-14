#!/usr/bin/env python3
"""Regenerate the article's numeric data and the coordinates of its graph."""
from argparse import ArgumentParser
from decimal import Decimal, localcontext
from math import pi
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from common.adsorption import critical, density, finite_mean
from common.series import contact_rows


def partition(row, w):
    z = Decimal(0)
    for c in reversed(row):
        z = w * z + c
    return z


def rayleigh_transform(s, scale):
    """Moment series for the limit in Theorem 7, evaluated here only at ±1."""
    x = scale * s
    # t_j = x^j Gamma(1+j/2)/j!,  t_(j+2)/t_j = x^2/(2j+2).
    terms = [Decimal(1), x * Decimal(str(pi)).sqrt() / 2]
    for j in range(60):
        terms.append(terms[j] * x**2 / (2 * (j + 1)))
    return sum(terms)


def datasets():
    crit = ["k,tau,rho,growth_constant,wc,critical_scale"]
    for k in range(2, 11):
        cp = critical(k)
        crit.append(f"{k},{cp.tau:.16f},{cp.rho:.16f},{1/cp.rho:.16f},"
                    f"{cp.weight:.16f},{cp.scale:.16f}")
    yield "results/critical.csv", crit
    pressure = ["k,w,density"]
    graph = ["% Produced by article/reproduce.py. Coordinates are (w, density)."]
    for k, style in ((4, "four"), (6, "six")):
        cp = critical(k)
        weights = sorted([Decimal(i) / 10 for i in range(10, 141)] + [cp.weight])
        points = []
        for w in weights:
            y = density(k, w)
            pressure.append(f"{k},{w:.12f},{y:.12f}")
            points.append(f"({w:.8f},{y:.8f})")
        graph.append(r"\draw[" + style + "] plot coordinates {")
        graph.extend(" ".join(points[j:j + 4]) for j in range(0, len(points), 4))
        graph.append("};")
    yield "results/density.csv", pressure
    yield "paper/density.tex", graph
    columns = "mean_at_1,mean_at_wc_over_sqrt_N,mean_at_2wc_over_N"
    samples = ["k,N," + columns]
    limits = ["k," + columns]
    window = ["k,N,s,partition_ratio,limiting_transform"]
    for k in (4, 6):
        cp = critical(k)
        rows = contact_rows(k, 160)
        for n in (10, 20, 40, 80, 160):
            samples.append(f"{k},{n},{finite_mean(rows[n], Decimal(1)):.10f},"
                           f"{finite_mean(rows[n], cp.weight)/Decimal(n).sqrt():.10f},"
                           f"{finite_mean(rows[n], 2*cp.weight)/n:.10f}")
            base = partition(rows[n], cp.weight)
            for s in (-1, 1):
                w = cp.weight * (s / Decimal(n).sqrt()).exp()
                ratio = partition(rows[n], w) / base
                limit = rayleigh_transform(s, cp.scale)
                window.append(f"{k},{n},{s},{ratio:.10f},{limit:.10f}")
        low = 1 + cp.rho / (1 + cp.rho) + 2 * cp.r / (1 - cp.r)
        at = cp.scale * Decimal(str(pi)).sqrt() / 2
        high = density(k, 2 * cp.weight)
        limits.append(f"{k},{low:.10f},{at:.10f},{high:.10f}")
    yield "results/finite.csv", samples
    yield "results/limits.csv", limits
    yield "results/window.csv", window


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    args = parser.parse_args()
    with localcontext() as ctx:
        ctx.prec = 45
        for name, lines in datasets():
            text = "\n".join(lines) + "\n"
            target = HERE / name
            if args.check:
                if target.read_text(encoding="utf-8") != text:
                    raise RuntimeError(f"stale output: {name}")
            else:
                target.write_text(text, encoding="utf-8")
            print(name, len(lines) - 1)


if __name__ == "__main__":
    main()
