"""Transfer in the original grid coordinates, independent of the series proof."""
from collections import defaultdict
from itertools import combinations
from math import comb


def _bits(mask: int):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def layer_rows(k: int, limit: int) -> list[list[int]]:
    """Count up to limit sites by exact wall multiplicity, including the root.

    An active state stores the available columns for the next row, the
    previous number of sites and contacts, and a count of histories.
    A row is a subset of available sites. Taking a union of outgoing
    neighborhoods prevents a site with two parents from being counted twice.
    """
    if k < 2 or limit < 0:
        raise ValueError("require k >= 2 and limit >= 0")
    rows = [[0] * (n + 1) for n in range(limit + 1)]
    active = {(1, 0, 0): 1}  # row zero can only be the source
    for j in range(limit):
        next_states = defaultdict(int)
        edge = (k - 1) * j
        wall = 0 if edge % 2 else 1 << (edge // 2)
        allowed = (1 << ((edge + k - 1) // 2 + 1)) - 1
        children = (1 << k) - 1
        for (mask, used, contacts), histories in active.items():
            left = limit - used
            touches = bool(mask & wall)
            free = mask.bit_count() - touches
            # Finish here. For a fixed size, the binomial theorem accounts
            # for all possible last rows without constructing them explicitly.
            for t in range(1, min(free + touches, left) + 1):
                rows[used + t][contacts] += histories * comb(free, t)
                if touches:
                    rows[used + t][contacts + 1] += histories * comb(free, t - 1)
            if left <= 1:
                continue
            bits = tuple(_bits(mask))
            # Each chosen column i makes i..i+k-1 available on the next row.
            for t in range(1, min(len(bits), left - 1) + 1):
                for choice in combinations(bits, t):
                    reach = 0
                    for bit in choice:
                        reach |= bit * children
                    hit = int(choice[-1] == wall)
                    next_states[reach & allowed, used + t, contacts + hit] += histories
        active = next_states
    return rows
