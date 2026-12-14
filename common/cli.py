"""Command line shared by the two individual problem folders."""
import argparse
import sys

from .layers import layer_rows
from .series import coefficients, contact_rows, lagrange


def run(k: int, seq: str) -> None:
    parser = argparse.ArgumentParser(
        description=f"{seq}: directed animals with {k} outgoing steps and a wall")
    parser.add_argument("n", nargs="?", type=int, default=16,
                        help="last index, inclusive. An animal has n+1 sites")
    parser.add_argument("--method", choices=("series", "lagrange", "grid"),
                        default="series", help="grid enumerates row configurations")
    parser.add_argument("--contacts", action="store_true",
                        help="emit CSV with counts by number of wall contacts")
    args = parser.parse_args()
    if args.n < 0:
        parser.error("n must be nonnegative")
    if args.method == "lagrange" and args.contacts:
        parser.error("contact counts are available with series and grid")
    size = args.n + 1
    # Only locally computed integers are formatted after parsing the options.
    # The default digit limit can be reached for indices in the thousands.
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if args.contacts:
        method = layer_rows if args.method == "grid" else contact_rows
        print("n,sites,contacts,count")
        for j, row in enumerate(method(k, size)[1:], start=1):
            for c, value in enumerate(row):
                if value:
                    print(j - 1, j, c, value, sep=",")
        return
    if args.method == "grid":
        values = [sum(row) for row in layer_rows(k, size)]
    else:
        values = (lagrange if args.method == "lagrange" else coefficients)(k, size)
    for n, value in enumerate(values[1:]):
        print(n, value)
