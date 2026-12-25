"""Checker's recomputation of Corollary C (report sections 3.5 and 3.6).

Written from the statements of Lemma D and Lemma C, not from cert_count.py.
Exact integer arithmetic throughout (numpy int64; the largest product is
(k - 2)(a_i + 1) < 2^21 * 2^36).

V(k)    = max over m1 of 2k - Hc(k, m1) - |O| - (3^(m1+1) + 1)/2
Dmax(k) = min(maxcop30030(k - 2), sieve bounds for i = 7..15)
A cube block of span k with m > k^3 needs V(k) <= 2 Dmax(k).
"""
# Standard Library
import argparse
import sys
from fractions import Fraction
from math import isqrt

# Third Party
import numpy as np


def sieve(n):
    is_p = np.ones(n + 1, dtype=bool)
    is_p[:2] = False
    for i in range(2, isqrt(n) + 1):
        if is_p[i]:
            is_p[i * i::i] = False
    return is_p


def maxwin_30030():
    mod = 30030
    cop = np.ones(mod, dtype=np.int64)
    for p in (2, 3, 5, 7, 11, 13):
        cop[::p] = 0
    pre = np.concatenate(([0], np.cumsum(np.concatenate((cop, cop)))))
    out = np.zeros(mod, dtype=np.int64)
    starts = np.arange(mod)
    for r in range(mod):
        out[r] = (pre[starts + r] - pre[starts]).max()
    return out, int(cop.sum())


def dmax_all(kmax, primes):
    """Dmax(k) for k = 0..kmax (meaningful for k >= 4), and its two parts."""
    k = np.arange(kmax + 1, dtype=np.int64)
    w = np.maximum(k - 2, 0)
    mw, phi = maxwin_30030()
    first = phi * (w // 30030) + mw[w % 30030]
    best = first.copy()
    delta = Fraction(1)
    for i, p in enumerate(primes[:15], start=1):
        delta *= Fraction(p - 1, p)
        if i >= 7:
            a_i = (delta.numerator << 36) // delta.denominator
            bound = (w * (a_i + 1)) // (1 << 36) + (1 << i) - 1
            best = np.minimum(best, bound)
    return best, first


def v_all(kmax, is_p, primes, m1max):
    k = np.arange(kmax + 1, dtype=np.int64)
    n = np.maximum(k - 1, 0)
    # omega(n): number of distinct prime factors
    omega = np.zeros(kmax + 1, dtype=np.int64)
    for p in np.nonzero(is_p)[0]:
        omega[p::p] += 1
    cum_omega = np.cumsum(omega)  # sum_{t <= x} omega(t) = sum_p floor(x/p)
    pi = np.cumsum(is_p.astype(np.int64))
    big_a = cum_omega[n]  # sum over p < k of floor((k-1)/p)
    big_b = pi[n]  # pi(k - 1)
    # correction: primes p < k with p^2 >= k and floor((k-1)/p) = 0 mod 3
    smin = np.zeros(kmax + 1, dtype=np.int64)
    smin[1:] = np.array([isqrt(x - 1) + 1 for x in range(1, kmax + 1)],
                        dtype=np.int64)  # least s with s^2 >= k
    corr = np.zeros(kmax + 1, dtype=np.int64)
    j = 3
    while j <= isqrt(kmax) + 2:
        hi = n // j
        lo = np.maximum(n // (j + 1), smin - 1)
        cnt = pi[hi] - pi[np.minimum(lo, hi)]
        corr += np.where(hi > lo, cnt, 0)
        j += 3
    hc0 = big_a + big_b - corr
    best = np.full(kmax + 1, -10**15, dtype=np.int64)
    best_m1 = np.zeros(kmax + 1, dtype=np.int64)
    hc = hc0.copy()
    for m1 in range(0, m1max + 1):
        if m1 >= 1:
            p = primes[m1 - 1]
            jj = n // p
            cap = jj + 1 - ((jj % 3 == 0) & (p * p >= k)).astype(np.int64)
            hc = hc - cap
            valid = k > p
        else:
            valid = np.ones(kmax + 1, dtype=bool)
        val = 2 * k - hc - (big_b - m1) - (3**(m1 + 1) + 1) // 2
        upd = valid & (val > best)
        best = np.where(upd, val, best)
        best_m1 = np.where(upd, m1, best_m1)
    return best, best_m1


def v_brute(k, primes, m1max):
    """V(k) from the definition, one prime at a time."""
    ps = [p for p in primes if p < k]
    best = None
    for m1 in range(0, m1max + 1):
        if m1 >= 1 and (m1 > len(ps) or primes[m1 - 1] >= k):
            break
        o = ps[m1:]
        hc = 0
        for p in o:
            j = (k - 1) // p
            hc += j + 1 - (1 if (j % 3 == 0 and p * p >= k) else 0)
        val = 2 * k - hc - len(o) - (3**(m1 + 1) + 1) // 2
        best = val if best is None else max(best, val)
    return best


def maxcop_brute(w):
    best = 0
    for s in range(30030):
        c = 0
        for x in range(s, s + w):
            if (x % 2 and x % 3 and x % 5 and x % 7 and x % 11 and x % 13):
                c += 1
        best = max(best, c)
    return best


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('-k', '--kmax', type=int, default=2000000,
                    help='largest span')
    ap.add_argument('-a', '--assert-from', type=int, default=55,
                    help='assert V > 2 Dmax from this span on')
    ap.add_argument('-b', '--brute', type=int, default=400,
                    help='compare with the definitions up to this span')
    ap.add_argument('-m', '--m1max', type=int, default=17,
                    help='largest number of small primes')
    args = ap.parse_args()
    kmax = args.kmax
    is_p = sieve(kmax + 10)
    primes = [int(p) for p in np.nonzero(is_p[:200])[0]]
    dmax, first = dmax_all(kmax, primes)
    v, vm1 = v_all(kmax, is_p[:kmax + 1], primes, args.m1max)
    bad = 0
    all_primes = [int(p) for p in np.nonzero(is_p[:args.brute + 1])[0]]
    for k in range(4, min(args.brute, kmax) + 1):
        if v_brute(k, all_primes, args.m1max) != int(v[k]):
            bad += 1
    print(f'V(k) against the definition, spans 4..{args.brute}:'
          f' mismatches {bad}')
    bad_d = 0
    for w in list(range(0, 41)) + [97, 211, 400]:
        if w + 2 <= kmax and maxcop_brute(w) != int(first[w + 2]):
            bad_d += 1
    print('largest number of integers coprime to 30030 in w consecutive,'
          f' w = 0..40, 97, 211, 400, by brute force: mismatches {bad_d}')
    ks = np.arange(kmax + 1)
    not_excl = ks[(ks >= 4) & (v <= 2 * dmax)]
    print('spans 4..kmax with V(k) <= 2 Dmax(k):', len(not_excl),
          'largest', int(not_excl.max()) if len(not_excl) else None)
    print('  they are:', ' '.join(str(int(x)) for x in not_excl))
    rng = ks >= args.assert_from
    margin = (v - 2 * dmax)[rng]
    kk = ks[rng]
    i = int(np.argmin(margin))
    print(f'smallest margin V - 2 Dmax on [{args.assert_from}, {kmax}]:',
          int(margin[i]), 'at k =', int(kk[i]))
    rel = margin[kk >= 1000] / kk[kk >= 1000]
    if len(rel):
        print('smallest (V - 2 Dmax)/k for k >= 1000:', float(rel.min()))
    for k in (8, 9, 55, 100, 1000, 10000, 100000, 1000000, kmax):
        if k <= kmax:
            print(f'  k={k} V={int(v[k])} (m1={int(vm1[k])})'
                  f' Dmax={int(dmax[k])}')
    ok = bool((margin > 0).all()) and bad == 0 and bad_d == 0
    print(f'every span {args.assert_from} <= k <= {kmax} has V > 2 Dmax:',
          bool((margin > 0).all()))
    np.save('logs/dmax.npy', dmax)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
