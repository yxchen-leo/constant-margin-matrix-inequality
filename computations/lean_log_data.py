"""Regenerate the integer data of the logarithmic enclosures in Sections 6–7.

The independent Python calculations use different arithmetic. Here we also
check that every printed gap and score agrees with their stored results.
Lean proves the inequalities directly from the displayed integers.
"""
from ast import literal_eval
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
C, PREC = 1 << 64, 52
D = 1 << PREC
LOG2_LO, LOG2_HI = 6931471803, 6931471808  # units of 10^-10


def require(test, msg):
    if not test:
        raise ValueError(msg)


def source(module):
    return (ROOT / 'lean' / (module + '.lean')).read_text(encoding='utf-8')


def block(text, label):
    match = re.search(r'^def ' + label + r'\b.*?:=\s*(\[.*?\])', text, re.M | re.S)
    if match is None:
        raise ValueError(label)
    return literal_eval(match[1])


def code(i):
    k = i.bit_length() - 1
    v, out = i*C // (1 << k), k
    for _ in range(PREC):
        t = v*v // C
        digit = int(t >= 2*C)
        v, out = t >> digit, 2*out + digit
    require(C <= v < 2*C, 'mantissa')
    return out


LG = [0] + [code(i) for i in range(1, 88)]
LF = [sum(LG[:j+1]) for j in range(88)]


def choose(n, k):
    centre = LF[n] - LF[k] - LF[n-k]
    return max(0, centre-2*n), centre+2*n


def components(n, m):
    other = n-m
    left = m*LG[m] + other*LG[other]
    right = n*LG[n]
    lo, hi = choose(n, m)
    constant = (hi + left + 2*n - right)*n**3
    weights = []
    for b in range(n):
        d = n-b
        j, r = divmod(m*d, n)
        high = (n-r)*choose(d, j)[1] + r*choose(d, j+1)[1] + b*(right+2*n)
        low = n*lo + b*left
        weights.append((n*n+3*d*d)*(high-low))
    return constant, weights


def slope(n, constant, weights):
    def accepts(s):
        return s >= 0 and all(4*v + constant < (4*b-n)*s for b, v in enumerate(weights))

    default = max(0, max(0, -constant)//n - 10000*n**2)
    if accepts(default):
        return None
    lower = max(Fraction(4*v+constant, 4*b-n) for b, v in enumerate(weights) if 4*b > n)
    upper = min(Fraction(4*v+constant, 4*b-n) for b, v in enumerate(weights) if 4*b < n)
    candidate = int((lower+upper)/2)
    require(accepts(candidate), f'No affine majorant at n={n}')
    return candidate


def verify():
    saved = json.loads((ROOT / 'computations/results/check_four.json').read_bytes())
    packed = sum(v << (64*i) for i, v in enumerate(LF))
    require(max(LF) < C and f'def packed : ℕ :=\n  {packed}\n' in source('DyadicLogs'),
            'packed logarithms')
    bottom = [0, 100000000] + [
        j*100000000 + (LF[j]*LOG2_LO - j*(LG[j]+2)*LOG2_HI)//(100*D)
        for j in range(2, 12)]
    grid = source('GridPrecision')
    require(block(grid, 'bottom') == bottom, 'Poisson interpolation')
    require(block(grid, 'gridData') == [
        (t['m'], t['rows'], t['gap_lower_1000']) for t in saved['poisson']], 'grid data')
    exceptions = [(t['n'], t['m'], t['divisor'], t['score_upper_millionths'],
                   -t['nondivisible_upper_millionths']) for t in saved['exceptions']]
    require(sorted(block(source('ExceptionRows'), 'exceptional')) == sorted(exceptions),
            'exceptional data')
    special = {(n, m): (d, u, v) for n, m, d, u, v in exceptions}
    slopes, count = [], 0
    for m in range(1, 12):
        for n in range(2*m, 8*m):
            constant, weights = components(n, m)
            if (n, m) not in special:
                count += 1
                s = slope(n, constant, weights)
                if s is not None:
                    slopes.append((m, n, s))
                continue
            d, u, v = special[n, m]
            for a in product(range(n), repeat=4):
                if sum(a) == n:
                    score = constant + sum(weights[i] for i in a)
                    ceiling = -v if any(i % d for i in a) else u
                    l2 = LOG2_HI if score >= 0 else LOG2_LO
                    require(score*l2 < ceiling*10000*D*n**3, (n, m, a))
    given = re.findall(r'if m=(\d+) ∧ n=(\d+) then (\d+) else', source('AffineRows'))
    require(count == 390 and slopes == [tuple(map(int, row)) for row in given], 'slopes')
    print('PASS 88 packed log-factorials, 10 grid rows, 390 affine tests and six exceptions')


if __name__ == '__main__':
    verify()
