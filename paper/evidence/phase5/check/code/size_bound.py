"""Checker's recomputation of Theorem 2 (report section 3.5), inequality (W1).

Written from the statement of Lemma W, not from cert_size.py.

For a span k and a number m1 of small primes (z = the m1-th prime, z < k):
  |O| = pi(k - 1) - m1,  T = k - Dmax(k) - |O| - R,  b = T - |O| - 1.
If b >= 1 and c_b >= k (c_i = the composites with no prime factor <= z),
an l-th power block of span k needs
  sum_{p in O} log p + log c_1 + ... + log c_b
      <= sum_{p in O} v_p((k - 1)!) log p.
The span is excluded when, for some m1, a lower enclosure of the left side
exceeds an upper enclosure of the right side.

The fixed-point table starts with F(n) = floor(2^36 * log n) from float64.
Directed MPFR arithmetic checks F(n) - 2 <= 2^36 log n <= F(n) + 3 for
every entry before any span comparison uses the table.
"""
# Standard Library
import argparse
import sys

# Third Party
import gmpy2
import numpy as np

sys.path.insert(0, 'code')
import count_bound as cb  # noqa: E402  (the checker's own Dmax)

SHIFT = 36
R5 = [0, 1, 6, 14, 34, 78, 174, 394, 882, 1974, 4418, 9880, 22096]


def verify_log_bounds(flog, shift):
    """Validate both endpoints of every scaled logarithm used below."""
    with gmpy2.context(precision=96, round=gmpy2.RoundDown):
        for n, entry in enumerate(flog[2:], start=2):
            # n is exact. Scaling the downward-rounded log by 2^shift is
            # exact, so its next MPFR number also bounds the true value.
            lower = gmpy2.mul_2exp(gmpy2.log(n), shift)
            upper = gmpy2.next_above(lower)
            estimate = int(entry)
            if estimate - 2 > lower or estimate + 3 < upper:
                raise ValueError(f'Log enclosure failed at n={n}')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('-k', '--kmax', type=int, default=300000,
                    help='largest span')
    ap.add_argument('-m', '--m1max', type=int, default=12,
                    help='largest number of small primes')
    ap.add_argument('-s', '--sieve', type=int, default=8000000,
                    help='sieve limit for the rough composites')
    args = ap.parse_args()
    kmax, lim = args.kmax, args.sieve
    is_p = cb.sieve(lim)
    small = [int(p) for p in np.nonzero(is_p[:200])[0]]
    dmax, _ = cb.dmax_all(kmax, small)
    ints = np.arange(lim + 1, dtype=np.float64)
    ints[0] = 1.0
    flog = np.floor(np.log(ints) * float(1 << SHIFT)).astype(np.int64)
    verify_log_bounds(flog, SHIFT)
    lo_log = flog - 2
    hi_log = flog + 3
    lo_log[:2] = 0
    hi_log[:2] = 0
    k = np.arange(kmax + 1, dtype=np.int64)
    n = np.maximum(k - 1, 0)
    pi = np.cumsum(is_p[:kmax + 1].astype(np.int64))
    pik1 = pi[n]
    # lower enclosure of theta(x) = sum of log p, p <= x
    theta_lo = np.cumsum(np.where(is_p[:kmax + 1], lo_log[:kmax + 1], 0))
    classes = {
        'all l >= 3 (budget of l = 4)': [(4**m - 1) // 2
                                         for m in range(args.m1max + 1)],
        'odd l >= 5 (budget of l = 5)': R5[:args.m1max + 1],
        'l = 3': [(3**m - 1) // 2 for m in range(args.m1max + 1)],
    }
    excluded = {name: np.zeros(kmax + 1, dtype=bool) for name in classes}
    margin_at = {name: {} for name in classes}
    rough = np.ones(lim + 1, dtype=bool)
    rough[:2] = False
    primes_k = np.nonzero(is_p[:kmax + 1])[0]
    for m1 in range(0, args.m1max + 1):
        z = small[m1 - 1] if m1 >= 1 else 1
        if m1 >= 1:
            rough[::z] = False
        comp = np.nonzero(rough & ~is_p)[0]  # rough composites, increasing
        comp_lo = np.concatenate(([0], np.cumsum(lo_log[comp])))
        # right side: G(N) = sum_{n <= N} sum_{p^a || n, p > z} a log p
        g = np.zeros(kmax + 1, dtype=np.int64)
        for p in primes_k:
            if p <= z:
                continue
            q = int(p)
            while q <= kmax:
                g[q::q] += hi_log[p]
                q *= int(p)
        big_g = np.cumsum(g)
        rhs_hi = big_g[n]
        o_size = pik1 - m1
        theta_o_lo = theta_lo[n] - (theta_lo[z] if z >= 2 else 0)
        valid = k > z
        for name, budgets in classes.items():
            r = budgets[m1]
            t = k - dmax - o_size - r
            b = t - o_size - 1
            ok_b = valid & (b >= 1) & (k >= 4)
            if b.max() > len(comp):
                raise SystemExit(f'sieve too short for m1={m1}: need'
                                 f' {int(b.max())} rough composites,'
                                 f' have {len(comp)}')
            bb = np.where(ok_b, b, 1)
            c_b = comp[bb - 1]
            ok_b &= (c_b >= k)
            lhs_lo = theta_o_lo + comp_lo[bb]
            exc = ok_b & (lhs_lo > rhs_hi)
            excluded[name] |= exc
            for kk in (2185, 2187, 319, 321, 10000, 100000, 300000):
                if kk <= kmax and exc[kk]:
                    mg = float(lhs_lo[kk] - rhs_hi[kk]) / float(1 << SHIFT)
                    if mg > margin_at[name].get(kk, (0, -1))[0]:
                        margin_at[name][kk] = (mg, m1)
    ok = True
    expect = {
        'all l >= 3 (budget of l = 4)': (2179, 2184),
        'odd l >= 5 (budget of l = 5)': (293, 318),
        'l = 3': (None, 320),
    }
    ks = np.arange(kmax + 1)
    for name in classes:
        ne = ks[(ks >= 4) & ~excluded[name]]
        cnt, largest = len(ne), int(ne.max())
        e_cnt, e_largest = expect[name]
        good = (largest == e_largest) and (e_cnt is None or cnt == e_cnt)
        ok &= good
        print(f'class {name}: spans 4..{kmax} not excluded: {cnt},'
              f' largest {largest}; report says count {e_cnt},'
              f' largest {e_largest}: {"OK" if good else "MISMATCH"}')
        print('   every span', largest + 1, '<= k <=', kmax, 'is excluded:',
              bool(excluded[name][largest + 1:].all()))
        gaps = [int(x) for x in ne if x > 8][:0]
        first_exc = ks[(ks >= 4) & excluded[name]]
        print('   smallest excluded span:', int(first_exc.min()),
              '; not excluded spans above 250:',
              ' '.join(str(int(x)) for x in ne if x > 250)[:400])
        for kk, (mg, m1) in sorted(margin_at[name].items()):
            print(f'   k={kk}: best margin {mg:.4f} (m1={m1}),'
                  f' = {mg / (kk * np.log(kk)):.6f} k log k')
    print('ALL OK' if ok else 'SOME MISMATCH')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
