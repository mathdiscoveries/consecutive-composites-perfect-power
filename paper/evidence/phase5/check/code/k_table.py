"""Checker's recomputation of the collision budgets of Lemma K (c).

Written from the statement of the report (section 3.2), not from the attack
unit's collision_budget.py.

R(l, m1) = min(R_A, 2 N_B),
  R_A = floor((l^m1 - 1) / (2J)),  J = floor((l - 1) / 2),
  N_B = largest N with ball(N, J) <= l^m1,
  ball(N, J) = sum_i 2^i C(N, i) C(J, i)  (integer points of the l1 ball).
"""
# Standard Library
import sys
from fractions import Fraction
from math import comb, factorial

R5_REPORT = [0, 1, 6, 14, 34, 78, 174, 394, 882, 1974, 4418, 9880, 22096,
             49408, 110484, 247050, 552426, 1235262]


def ball(big_n, j):
    return sum((1 << i) * comb(big_n, i) * comb(j, i)
               for i in range(min(big_n, j) + 1))


def ball_brute(big_n, j):
    """Count integer vectors of length big_n with l1 norm <= j, by DP."""
    ways = [1] + [0] * j  # ways[s] = vectors of length 0 with norm s
    for _ in range(big_n):
        new = [0] * (j + 1)
        for s in range(j + 1):
            if ways[s]:
                new[s] += ways[s]
                for a in range(1, j - s + 1):
                    new[s + a] += 2 * ways[s]
        ways = new
    return sum(ways)


def n_b(l, m1):
    j = (l - 1) // 2
    cap = l**m1
    lo, hi = 0, 1
    while ball(hi, j) <= cap:
        lo, hi = hi, hi * 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ball(mid, j) <= cap:
            lo = mid
        else:
            hi = mid
    return lo


def budget(l, m1):
    j = (l - 1) // 2
    r_a = (l**m1 - 1) // (2 * j)
    return min(r_a, 2 * n_b(l, m1)), r_a


def main():
    ok = True
    # the closed formula against a direct count
    for big_n in range(0, 7):
        for j in range(0, 6):
            assert ball(big_n, j) == ball_brute(big_n, j), (big_n, j)
    print('ball(N, J) formula equals the direct count for N <= 6, J <= 5')
    for m1 in range(0, 18):
        r3, _ = budget(3, m1)
        r4, _ = budget(4, m1)
        assert r3 == (3**m1 - 1) // 2, m1
        assert r4 == (4**m1 - 1) // 2, m1
        lmax = 8 * m1 * m1 + 3
        best, best_l = -1, None
        for l in range(5, max(lmax, 5) + 1, 2):
            r, _ = budget(l, m1)
            if r > best:
                best, best_l = r, l
        # tail: J >= 4 m1^2, C(N, m1) > (7/5) m1! => ball(N, J) > l^m1
        if m1 >= 2:
            j0 = 4 * m1 * m1
            ratio = Fraction(2 * j0 + 1, 2 * j0 - 2 * m1 + 2)**m1
            assert ratio < Fraction(7, 5), (m1, float(ratio))
            n0 = m1
            while 5 * comb(n0, m1) <= 7 * factorial(m1):
                n0 += 1
            tail = 2 * (n0 - 1)
            # spot check of the tail claim itself at a few large l
            for l in (8 * m1 * m1 + 1, 8 * m1 * m1 + 101, 10**6 + 1,
                      10**9 + 7):
                assert budget(l, m1)[0] <= tail, (l, m1)
        else:
            tail = m1  # R_A = m1 for every odd l
            ratio = None
        cap4 = (4**m1 - 1) // 2
        line_ok = (best == R5_REPORT[m1] and best_l == 5 and tail <= best
                   and r3 <= cap4 and r4 <= cap4 and best <= cap4)
        ok &= line_ok
        print(f'm1={m1:2d} R3={r3} R4={r4} max_odd_l>=5={best} at l={best_l}'
              f' report={R5_REPORT[m1]} tail={tail}'
              f' cap4={cap4} {"OK" if line_ok else "MISMATCH"}')
    print('ALL OK' if ok else 'SOME MISMATCH')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
