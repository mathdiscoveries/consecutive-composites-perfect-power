"""Exact checks behind Lemma 1, Lemma S and Theorem A (report.md).

1. Lemma 1: every integer 22 <= n <= 62 has a prime p with n/3 < p <= n/2.
2. Lemma S (sanity check of the written proof): below 10^6 the only
   consecutive 3-smooth pairs start at 1, 2, 3, 8, and the only runs of three
   consecutive 5-smooth integers start at 1, 2, 3, 4, 8.
3. Small spans: for 2 <= k <= 199 the bound M(k) on the start m of a block
   all of whose composite members are k-smooth (m > 13 for version I):
     version I:  m <= floor(((k-1)!)^(1/t)),  t = k - dmax(k-2) - pi(k) >= 1
     version J:  m <= 2 floor(((h-1)!)^(1/(h - pi(k)))) for both
                 h in {floor(k/2), ceil(k/2)}, needing h >= 2, h > pi(k)
   M(k) is the smaller of the two that exist; k = 3 and k = 5 have neither
   and are settled by Lemma S.
4. Large spans: no prime p < 2010760 is followed by a gap g >= 101 with
   p < 50 g.
Output: one line per k in the log named on the command line, and a summary.
"""
# Standard Library
import bisect
import math
import sys

# Third Party
import gmpy2

GAPTOP = 2010760 + 2000
BRUTE = 10**7


def init_primes(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b'\x00\x00'
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return [i for i in range(2, n + 1) if sieve[i]]


def smooth_set(top, ps):
    out = {1}
    frontier = [1]
    while frontier:
        nxt = []
        for a in frontier:
            for p in ps:
                b = a * p
                if b <= top and b not in out:
                    out.add(b)
                    nxt.append(b)
        frontier = nxt
    return out


def init_dmax(wmax, mod=30030):
    cop = [1 if math.gcd(i, mod) == 1 else 0 for i in range(mod)]
    pref = [0]
    for i in range(mod + wmax + 2):
        pref.append(pref[-1] + cop[i % mod])
    return [max(pref[a + w] - pref[a] for a in range(mod))
            for w in range(wmax + 1)]


def main(outfile):
    primes = init_primes(GAPTOP)
    fail = []

    def pi(x):
        return bisect.bisect_right(primes, x)

    # 1
    bad = [n for n in range(22, 63)
           if not any(n < 3 * p and 2 * p <= n for p in primes[:30])]
    print('Lemma 1, 22 <= n <= 62, integers with no prime in (n/3, n/2]:', bad)
    if bad:
        fail.append('lemma1')

    # 2
    set3 = smooth_set(10**6 + 2, (2, 3))
    set5 = smooth_set(10**6 + 2, (2, 3, 5))
    pairs3 = sorted(a for a in set3 if a + 1 in set3 and a <= 10**6)
    triples5 = sorted(a for a in set5
                      if a + 1 in set5 and a + 2 in set5 and a <= 10**6)
    print('3-smooth a, a+1 with a <= 10^6: a in', pairs3)
    print('5-smooth a, a+1, a+2 with a <= 10^6: a in', triples5)
    if pairs3 != [1, 2, 3, 8] or triples5 != [1, 2, 3, 4, 8]:
        fail.append('lemmaS')

    # 3
    dmax = init_dmax(200)
    worst = (0, 0)
    none = []
    with open(outfile, 'w') as out:
        out.write('# k pi(k) dmax(k-2) M_I M_J M\n')
        for k in range(2, 200):
            t = k - dmax[max(k - 2, 0)] - pi(k)
            m_i = int(gmpy2.iroot(gmpy2.fac(k - 1), t)[0]) if t >= 1 else None
            m_j = 0
            for h in {k // 2, (k + 1) // 2}:
                tj = h - pi(k)
                if h < 2 or tj < 1:
                    m_j = None
                    break
                m_j = max(m_j, 2 * int(gmpy2.iroot(gmpy2.fac(h - 1), tj)[0]))
            cands = [v for v in (m_i, m_j) if v is not None]
            m_k = min(cands) if cands else None
            out.write(f'{k} {pi(k)} {dmax[max(k - 2, 0)]} {m_i} {m_j} {m_k}\n')
            if m_k is None:
                none.append(k)
            elif m_k > worst[0]:
                worst = (m_k, k)
        out.write(f'# spans with no bound: {none}; largest M (M, k): {worst}\n')
    print('spans 2 <= k <= 199 with neither bound:', none)
    print('largest M(k), 2 <= k <= 199 (M, k):', worst)
    if none != [3, 5]:
        fail.append('unexpected spans without a bound')
    if max(worst[0], 16, 13) + 198 > BRUTE:
        fail.append('brute range too small')

    # 4
    big = (0, 0)
    hits = []
    for p, q in zip(primes, primes[1:]):
        if p >= 2010760:
            break
        g = q - p
        if g > big[0]:
            big = (g, p)
        if g >= 101 and p < 50 * g:
            hits.append((p, g))
    print('largest gap after a prime p < 2010760 (gap, p):', big)
    print('primes p < 2010760 with gap g >= 101 and p < 50 g:', hits)
    if hits:
        fail.append('gap')
    print('failures:', fail)
    return 1 if fail else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
