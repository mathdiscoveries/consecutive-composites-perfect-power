"""Checker's recomputation of Corollary T1 (report section 3.4).

Interval arithmetic (mpmath.iv) for Ubar(100000) and sigma(100000), the
monotonicity of each term on a grid (a sanity check; the proof is by
calculus, written in check.md), and remark 4 (the largest D allowed at
k = 100000).
"""
# Standard Library
import sys
from fractions import Fraction

# Third Party
from mpmath import iv, mp, mpf
from sympy import primepi, primerange

iv.dps = 50
mp.dps = 50


def consts(m1):
    ps = list(primerange(2, 200))[:m1]
    delta = Fraction(1)
    for p in ps:
        delta *= Fraction(p - 1, p)
    c = -iv.log(iv.mpf(delta.numerator) / iv.mpf(delta.denominator))
    lam = sum((iv.log(p) / (p - 1) for p in ps), iv.mpf(0))
    theta = sum((iv.log(p) for p in ps), iv.mpf(0))
    return ps, delta, c, lam, theta


def ubar(k, m1, budget):
    ps, delta, c, lam, theta = consts(m1)
    e = 2**(m1 - 1)
    lk = iv.log(k)
    lk2 = iv.log(k - 2)
    t1 = 2 * (lk + c) / lk2
    t2 = (1 + 3 / (2 * lk)) * (1 + c / lk)
    t3 = (budget + e - m1) * (lk + c) / k
    t4 = ((m1 - iv.mpf(1) / 2) * lk + 1 + lam + theta) / k
    sigma = 2 / lk2 + (1 + 3 / (2 * lk)) / lk + iv.mpf(budget + e - m1) / k
    return (t1, t2, t3, t4), t1 + t2 + t3 + t4, sigma, c + lam, (c, lam,
                                                                  theta,
                                                                  delta)


def main():
    ok = True
    m1 = 6
    for name, budget in (('all l >= 3 (R = 2047)', 2047),
                         ('l = 3 (R = 364)', 364),
                         ('odd l >= 5 (R = 174)', 174)):
        terms, total, sigma, big, (c, lam, theta, delta) = ubar(
            100000, m1, budget)
        print(name)
        print('  delta =', delta, ' c in', c, ' lambda in', lam)
        print('  theta in', theta, ' c + lambda in', big)
        print('  terms:', [str(t) for t in terms])
        print('  Ubar(100000) in', total, ' sigma in', sigma)
        margin = big - total
        print('  margin (c + lambda - Ubar) in', margin)
        good = total.b < big.a and sigma.b < 1
        ok &= good
        print('  Ubar < c + lambda and sigma < 1:', good)
    # each term decreasing on a grid of k >= 100000 (sanity only)
    prev = None
    mono = True
    for k in [10**5, 10**5 + 1, 10**5 + 2, 2 * 10**5, 10**6, 10**7, 10**9,
              10**12, 10**20, 10**50, 10**200]:
        terms, total, sigma, big, _ = ubar(k, m1, 2047)
        cur = [t.b for t in terms] + [sigma.b]
        if prev is not None:
            mono &= all(c_ <= p_ for c_, p_ in zip(cur, prev))
        prev = [t.a for t in terms] + [sigma.a]
    print('each term and sigma non-increasing on the grid:', mono)
    ok &= mono
    # remark 4: largest D for which (star) holds at k = 100000, true pi
    k = 100000
    ps, delta, c, lam, theta = consts(m1)
    pik1 = int(primepi(k - 1))
    r, e = 2047, 32
    lk = iv.log(k)

    def star(d):
        s = d + pik1 - m1 + r + e
        lhs = s * (lk + c) + (m1 - iv.mpf(1) / 2) * lk + 1 + lam + theta
        return s <= k - 1 and lhs.b < (k * (c + lam)).a

    lo, hi = 0, k
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if star(mid):
            lo = mid
        else:
            hi = mid
    lkf = mp.log(k)
    print('pi(99999) =', pik1, ' largest D with (star) at k = 100000:', lo)
    print('  D / (k / log k) =', mp.nstr(lo / (k / lkf), 6),
          ' D / (k loglog k / log k) =',
          mp.nstr(lo / (k * mp.log(lkf) / lkf), 6))
    print('  2 (k - 2) / log(k - 2) =',
          mp.nstr(2 * mpf(k - 2) / mp.log(k - 2), 12))
    ok &= (lo == 19276)
    # Rosser-Schoenfeld (3.2) and Montgomery-Vaughan on a finite range
    # (sanity only; the theorems are cited, not proved here)
    print('ALL OK' if ok else 'SOME MISMATCH')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
