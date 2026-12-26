"""Compute the polynomials in Corollary 4 and exact length counts.

This implements Sections 3 and 5 of Duowen Pan's paper. It is a numerical
companion, outside the trusted Lean proof. Python 3.8+ with no dependencies.
The sieve is finite but can be expensive when the base is large.
"""
import argparse
from collections import Counter, defaultdict
from math import gcd

from crosscheck import digits, screen


def least_shift(u, v, base):
    """Least t >= 0 with u | v * base**t, or None if no t exists."""
    q = u // gcd(u, v)
    t = 0
    while q > 1:
        g = gcd(q, base)
        if g == 1:
            return None
        q //= g
        t += 1
    return t


def pair_polynomial(base):
    """Group the eligible ordered pairs by s(a,b) = 2*d0 + e0."""
    m = (base - 1).bit_length()
    power = base**m
    groups = defaultdict(list)
    for a in range(1, base):
        groups[a // gcd(a, power)].append(a)
    result = Counter()
    for group in groups.values():
        for a in group:
            for b in group:
                d0 = max(1, least_shift(b, a, base))
                e0 = least_shift(a, b, base)
                result[2*d0 + e0] += 1
    return result


def first_padding(base, core, word):
    """Lemma 3. Test all suffixes and compute the least padding per block."""
    t = 0
    for i in range(len(word)):
        u = 0
        for x in word[i:]:
            u = base*u + x
            if u:
                shift = least_shift(u, core, base)
                if shift is None:
                    return None
                t = max(t, shift)
        if core % u:  # A core ends in a nonzero digit, so this suffix is positive.
            return None
    return t


def exceptional_cores(base):
    """Return distinct cores as {integer: (number of digits, minimum padding)}."""
    m = (base - 1).bit_length()
    result = {}
    _, rows = screen(base)
    for a, b, d, z, h in rows:
        k = least_shift(z, h, base)
        if k is None or k < 1:
            raise ArithmeticError("Invalid sieve output")
        y = h * base**k // z
        core = (a * base**d + b)*base**k + y
        word = digits(core, base)
        if not (0 < y < base**k and y % base and len(word) == 1+d+k <= m*m):
            raise ArithmeticError("Core bounds failed")
        t = first_padding(base, core, word)
        if t is not None:
            if t > m**3:
                raise ArithmeticError("Padding bound failed")
            result[core] = len(word), t
    return result


def count(base, n, pairs, extra):
    """Coefficient of x**n in (5). No enumeration of n-digit integers."""
    if n < 1:
        raise ValueError("A length must be positive")
    doubles = sum(c * (1 + (n-s)//2) for s, c in pairs.items() if s <= n)
    return base-1 + doubles + sum(c for s, c in extra.items() if s <= n)


def arithmetic_check(x, base):
    """Independent literal test by integer division and remainder (Section 9)."""
    v = x
    while v:
        power = base
        while True:
            u = v % power
            if u and x % u:
                return False
            if power > v:
                break
            power *= base
        v //= base
    return True


def require(test, context):
    if not test:
        raise ArithmeticError(context)


def self_test():
    examples = {
        6: ({2: 8, 3: 5, 4: 3, 5: 1}, {195: (3, 5)},
            [5, 13, 18, 29, 35, 46, 52, 64, 70, 81]),
        10: ({2: 14, 3: 7, 4: 5, 5: 3, 6: 1, 7: 1}, {},
             [9, 23, 30, 49, 59, 79, 90, 110, 121, 141]),
    }
    inputs = 0
    for base in range(2, 31):
        m = (base-1).bit_length()
        pairs = pair_polynomial(base)
        cores = exceptional_cores(base)
        extra = Counter(length+t for length, t in cores.values())
        if base in examples:
            q, c, values = examples[base]
            require(pairs == q and cores == c, ("polynomials", base))
            require([count(base, n, pairs, extra) for n in range(1, 11)] == values,
                    ("Table 3", base))
        if base == 30:
            require(cores.get(975) == (3, 5), "Proposition 6")
        for v, (length, t) in cores.items():
            require(arithmetic_check(v*base**t, base), ("admission", base, v, t))
            if t:
                require(not arithmetic_check(v*base**(t-1), base), ("minimality", base, v, t))
        # All complete lengths below the chosen budget, including the top value.
        n = 1
        while base**n <= 70000:
            lo, hi = base**(n-1), base**n
            total = sum(arithmetic_check(x, base) for x in range(lo, hi))
            require(total == count(base, n, pairs, extra), ("direct", base, n, total))
            inputs += hi-lo
            n += 1
        for n in (m*m + m**3, m*m + m**3 + 1):
            a, b, c = [count(base, n+i, pairs, extra) for i in range(3)]
            require(c-a == sum(pairs.values()), ("recurrence", base, n))
            require(b-a == sum(v for s, v in pairs.items() if (s-n) % 2),
                    ("one step", base, n))
    print(f"PASS. Bases 2 to 30, {inputs:,} direct integer tests, tables and core thresholds.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("base", type=int, nargs="?")
    p.add_argument("length", type=int, nargs="*")
    p.add_argument("--self-test", action="store_true")
    a = p.parse_args()
    if a.self_test:
        return self_test()
    if a.base is None or a.base < 2 or any(n <= 0 for n in a.length):
        p.error("give a base >= 2 and optional positive lengths, or --self-test")
    pairs = pair_polynomial(a.base)
    cores = exceptional_cores(a.base)
    extra = Counter(length+t for length, t in cores.values())
    print("Base", a.base)
    print("Q_B coefficients {exponent: multiplicity}", dict(sorted(pairs.items())))
    print("E_B coefficients {exponent: multiplicity}", dict(sorted(extra.items())))
    print("K_B =", sum(pairs.values()))
    for v, (length, t) in sorted(cores.items()):
        print(f"Exceptional core {digits(v, a.base)} with at least {t} trailing zeros")
    for n in a.length or range(1, 11):
        print(f"C_{a.base}({n}) = {count(a.base, n, pairs, extra)}")


if __name__ == "__main__":
    main()
