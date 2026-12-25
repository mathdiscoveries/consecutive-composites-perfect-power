"""Checker's recomputation of Theorem 3 and the open pairs (report 3.10).

Written from the statements of Lemma Q and Corollary Q, not from
cert_expo.py or check_expo.py.  Exact integers.

N(k, m1) = k - Dmax(k) - sum over p in O of (floor((k - 1)/p) + 1).
(a) (k, l) is impossible if C(N + l - 2, l - 1) > l^m1 for some m1, N >= 1.
(b) if N - 1 > m1 >= 1, g(l) = C(N + l - 2, l - 1) / l^m1 is non-decreasing
    for l >= l0 = ceil(m1 (N - 1) / (N - 1 - m1)).
L(k) = min over such splits of the least L >= l0 with g(L) > 1.
"""
# Standard Library
import argparse
import sys
from math import comb

# Third Party
import numpy as np

sys.path.insert(0, 'code')
import count_bound as cb  # noqa: E402


def n_values(k, primes, dmax):
    ps = [p for p in primes if p < k]
    out = []
    for m1 in range(0, len(ps) + 1):
        o = ps[m1:]
        out.append(k - dmax - sum((k - 1) // p + 1 for p in o))
    return out


def excluded_a(k, l, ns):
    return any(n >= 1 and comb(n + l - 2, l - 1) > l**m1
               for m1, n in enumerate(ns))


def big_l(k, ns, extra):
    """L(k) by a linear scan; also checks g > 1 on [L, L + extra]."""
    best, best_m1 = None, None
    for m1, n in enumerate(ns):
        if not (m1 >= 1 and n - 1 > m1):
            continue
        l0 = -(-(m1 * (n - 1)) // (n - 1 - m1))
        l0 = max(l0, 3)
        l = l0
        while (best is None or l < best) and l < 200000:
            if comb(n + l - 2, l - 1) > l**m1:
                break
            l += 1
        else:
            continue
        if best is None or l < best:
            # monotone from l0 on: check without using the lemma
            for ll in range(l, l + extra + 1):
                assert comb(n + ll - 2, ll - 1) > ll**m1, (k, m1, ll)
            best, best_m1 = l, m1
    return best, best_m1


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('-a', '--kmin', type=int, default=7, help='first span')
    ap.add_argument('-b', '--kmax', type=int, default=2184,
                    help='last span')
    ap.add_argument('-o', '--odd-max', type=int, default=318,
                    help='last span for the prime exponents')
    ap.add_argument('-x', '--extra', type=int, default=300,
                    help='check g > 1 on [L, L + extra]')
    ap.add_argument('-f', '--pairs-file', default='logs/open_pairs_check.txt',
                    help='where the open pairs are written')
    args = ap.parse_args()
    is_p = cb.sieve(max(args.kmax, 400) + 10)
    primes = [int(p) for p in np.nonzero(is_p)[0]]
    small = primes[:46]
    dmax, _ = cb.dmax_all(args.kmax, small)
    big = {}
    for k in range(4, args.kmax + 1):
        ns = n_values(k, primes, int(dmax[k]))
        big[k] = (big_l(k, ns, args.extra if k <= 400 else 40), ns)
    for k in (4, 5, 6):
        print(f'k={k}: L = {big[k][0][0]} (None: Lemma Q gives no bound)')
    ok = True
    lk = {k: big[k][0][0] for k in range(args.kmin, args.kmax + 1)}
    missing = [k for k, v in lk.items() if v is None]
    print('spans', args.kmin, '..', args.kmax, 'with no L(k):', missing)
    ok &= not missing
    mx = max(lk.values())
    print('largest L(k):', mx, 'at spans',
          [k for k, v in lk.items() if v == mx])
    print('L(7), L(8), L(9), L(10) =', lk[7], lk[8], lk[9], lk[10])
    print('max L on spans 10..30:', max(lk[k] for k in range(10, 31)))
    shown = [k for k in range(100, args.kmax + 1, 100)] + [318, args.kmax]
    print('L at the multiples of 100, 318 and', args.kmax, ':',
          sorted(set(lk[k] for k in shown)))
    print('  L(100), L(318), L(2184) =', lk[100], lk[318], lk[args.kmax])
    ok &= (mx == 110 and lk[8] == 110 and lk[9] == 110)
    # l = 4 by (a)
    four = [k for k in range(9, args.kmax + 1)
            if excluded_a(k, 4, big[k][1])]
    print('spans 9..', args.kmax, 'where (a) excludes l = 4:', four[:20],
          'count', len(four))
    # the prime exponents
    pairs = []
    for k in range(args.kmin, args.odd_max + 1):
        for q in primes:
            if q < 5:
                continue
            if q >= lk[k]:
                break
            if not excluded_a(k, q, big[k][1]):
                pairs.append((k, q))
    main_pairs = [(k, q) for k, q in pairs if k >= 9]
    print('pairs (k, q), q prime >= 5, q < L(k), not excluded by (a):',
          len(pairs), 'for spans', args.kmin, '..', args.odd_max, ';',
          len(main_pairs), 'for spans 9 ..', args.odd_max)
    q5 = [k for k, q in main_pairs if q == 5]
    q7 = [k for k, q in main_pairs if q == 7]
    q11 = [(k, q) for k, q in main_pairs if q >= 11]
    print('  q = 5:', len(q5), 'spans; q = 7:', len(q7), 'spans, largest',
          max(q7), '; q >= 11:', len(q11), 'pairs on spans',
          sorted(set(k for k, _ in q11)), 'largest q',
          max(q for _, q in q11), 'at spans',
          [k for k, q in q11 if q == max(q for _, q in q11)])
    ok &= (len(main_pairs) == 478 and len(pairs) == 510 and len(q5) == 310
           and len(q7) == 64 and max(q7) == 285 and len(q11) == 104)
    with open(args.pairs_file, 'w') as fh:
        for k, q in pairs:
            fh.write(f'{k} {q}\n')
    # the hand check of the report for k = 9
    print('C(114,5) =', comb(114, 5), '> 110^4 =', 110**4, ':',
          comb(114, 5) > 110**4, '; C(113,5) =', comb(113, 5),
          '< 109^4 =', 109**4, ':', comb(113, 5) < 109**4)
    print('ALL OK' if ok else 'SOME MISMATCH')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
