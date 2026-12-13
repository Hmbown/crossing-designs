"""Exact small instances for the two routing layouts in crossing-designs.pdf (standard library)."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb


def octonion_sign(p, q):
    """The three-bit sign in equation (12) of Claude (Anthropic), A 2^{o(n)} Time Algorithm for 3-SAT."""
    a, b, c = ((p >> i) & 1 for i in range(3))
    x, y, z = ((q >> i) & 1 for i in range(3))
    exponent = a * (x + y + z) + b * (y + z) + c * z + x * b * c + a * y * c + a * b * z
    return -1 if exponent % 2 else 1


def eight_symbol_terms():
    terms = []
    for swap in (False, True):
        for tag in range(8):
            factor = {(i, i ^ tag): octonion_sign(i, i ^ tag) for i in range(8)}
            terms.append((swap, factor))
    return terms


def design8_terms():
    """Closed-form crossing design D(8,8,4) on F_2^3 x F_2^3 (16 terms of 4 unit entries).

    Tag t = i ^ a. Layout: swapped iff wt(t) > 1. Group: (t, <h(t), i>) with h(t) = t for
    odd wt(t), else t ^ 7. Sign: (-1)^(i^T U a), U upper-triangular all-ones.
    """
    wt = int.bit_count
    groups = defaultdict(dict)
    for i, a in product(range(8), repeat=2):
        t = i ^ a
        h = t if wt(t) % 2 else t ^ 7
        exponent = sum(wt(a >> s) for s in range(3) if (i >> s) & 1)
        groups[t, wt(h & i) % 2][i, a] = -1 if exponent % 2 else 1
    return [(wt(t) > 1, factor) for (t, _), factor in sorted(groups.items())]


def exterior_terms(q, degree):
    """Rank-one factors indexed by the intermediate exterior basis vector."""
    plus, minus = defaultdict(dict), defaultdict(dict)
    for label, subset in enumerate(combinations(range(q), degree)):
        mask = sum(1 << i for i in subset)
        for i in range(q):
            sign = (-1) ** ((mask & ((1 << i) - 1)).bit_count())
            if mask & (1 << i):
                minus[mask ^ (1 << i)][i, label] = sign
            else:
                plus[mask | (1 << i)][i, label] = sign
    return [(False, f) for f in plus.values()] + [(True, f) for f in minus.values()]


def check(name, q, p, terms, scale=1):
    """Sum sparse outer products. All entries are integers in units of 1/scale."""
    total = defaultdict(int)
    off_absolute = 0
    for swap, factor in terms:
        for (i, a), left in factor.items():
            for (j, b), right in factor.items():
                weight = left * right
                key = (i, j, b, a) if swap else (i, j, a, b)
                total[key] += weight
                if i != j or a != b:
                    off_absolute += abs(weight)

    for i, j, a, b in product(range(q), range(q), range(p), range(p)):
        actual = total.get((i, j, a, b), 0)
        target = scale if i == j and a == b else 0
        if actual != target:
            raise ValueError((name, (i, j, a, b), actual, target))

    n = q * p
    r = len(terms)
    cancelled = Fraction(off_absolute, 2 * scale)
    block_size, remainder = divmod(n, r)
    cancel_lower = r * comb(block_size, 2) + remainder * block_size
    if cancelled < cancel_lower:
        raise ValueError(f"Bound failure for {name}")
    print(f"{name:18} {n:4} {r:4} {n*n:8} {str(cancelled):>9} {cancel_lower:9}")
    return r, cancelled, cancel_lower


def check_design(q, p, terms, k):
    """Verify the partition, coordinates, crossing rule and sign products."""
    owners = {}
    for g, (_, factor) in enumerate(terms):
        if (len(factor) != k or len({i for i, a in factor}) != k
                or len({a for i, a in factor}) != k):
            raise ValueError(f"Invalid group {g}")
        for cell, sign in factor.items():
            if cell in owners or sign not in (-1, 1):
                raise ValueError(f"Repeated cell or nonunit sign at {cell}")
            owners[cell] = g
    if set(owners) != set(product(range(q), range(p))):
        raise ValueError("Incomplete partition")
    for swap, factor in terms:
        seen = set()
        for (i, a), (j, b) in combinations(factor, 2):
            g = owners[i, b]
            other_swap, other = terms[g]
            if (g in seen or owners[j, a] != g or other_swap == swap
                    or factor[i, a]*factor[j, b] != -other[i, b]*other[j, a]):
                raise ValueError(f"Invalid crossing at {(i, j, a, b)}")
            seen.add(g)


if __name__ == "__main__":
    print("construction          N    r  entries         C     bound")
    reference = check("eight-square", 8, 8, eight_symbol_terms(), scale=2)
    design = design8_terms()
    check_design(8, 8, design, 4)
    optimum = check("crossing design", 8, 8, design)
    if reference != (16, 224, 96) or optimum != (16, 96, 96):
        raise ValueError("Unexpected eight-symbol result")
    for b in range(1, 5):
        q, p = 2*b, comb(2*b, b)
        terms = exterior_terms(q, b)
        check_design(q, p, terms, b+1)
        r, c, bound = check(f"exterior, b={b}", q, p, terms)
        if c != bound or r*(b+1) != q*p:
            raise ValueError("Unexpected exterior result")
