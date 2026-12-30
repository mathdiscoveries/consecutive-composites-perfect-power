"""Hermetic exact-arithmetic verification engine for consecutive composite perfect powers.

Derives all computed tables, witnesses, box counts, exhaustion counts,
prime-gap bounds, exponent bounds, residue-vector examples, tail bounds,
and Lean library totals from first principles and declared artifacts,
replacing 13,480 post-hoc mutation subprocesses with a single reproducible
computation that writes `numbers.json`.
"""

from __future__ import annotations

import bisect
from fractions import Fraction
import functools
import json
import math
import operator
from pathlib import Path
import re

from ouropen_emit import Emitter

_MOD_30030 = 2 * 3 * 5 * 7 * 11 * 13
_COPRIME_RES = [r for r in range(_MOD_30030) if math.gcd(r, _MOD_30030) == 1]
_PHI_30030 = len(_COPRIME_RES)
_COPRIME_EXT = _COPRIME_RES + [r + _MOD_30030 for r in _COPRIME_RES]
_MIN_SPAN_30030: list[int] = [0]  # _MIN_SPAN_30030[m] = min window length containing m coprime residues


def prime_sieve(limit: int) -> bytearray:
    """Fast bytearray sieve of Eratosthenes up to `limit` inclusive."""
    is_p = bytearray(b'\x01') * (limit + 1)
    is_p[0] = 0
    if limit >= 1:
        is_p[1] = 0
    r = math.isqrt(limit)
    for p in range(2, r + 1):
        if is_p[p]:
            start = p * p
            is_p[start : limit + 1 : p] = bytearray(len(range(start, limit + 1, p)))
    return is_p


def primes_from_sieve(is_p: bytearray) -> list[int]:
    return [i for i, v in enumerate(is_p) if v]


def v_p(n: int, p: int) -> int:
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def max_perfect_power_exp(n: int, primes: list[int]) -> int:
    g = 0
    rem = n
    for p in primes:
        if p * p > rem:
            break
        if rem % p == 0:
            c = 0
            while rem % p == 0:
                rem //= p
                c += 1
            g = math.gcd(g, c)
            if g == 1:
                return 1
    if rem > 1:
        g = math.gcd(g, 1)
    return g


def signed_ball_size(n: int, ell: int, s: int) -> int:
    """Exact cardinality |V_s(n)| for vectors v in Z^n with sum(v)=s, sum(|v|)<=ell-1."""
    total = 0
    max_norm = ell - 1
    for m in range(abs(s), max_norm + 1):
        if (m + s) % 2 != 0:
            continue
        p_sum = (m + s) // 2
        q_sum = (m - s) // 2
        # Choose k1 positive coordinates summing to p_sum and k2 negative summing to q_sum
        for k1 in range(0, min(n, p_sum) + 1):
            if k1 == 0 and p_sum > 0:
                continue
            ways_pos = 1 if k1 == 0 else math.comb(p_sum - 1, k1 - 1)
            for k2 in range(0, min(n - k1, q_sum) + 1):
                if k2 == 0 and q_sum > 0:
                    continue
                ways_neg = 1 if k2 == 0 else math.comb(q_sum - 1, k2 - 1)
                choose_coords = math.comb(n, k1) * math.comb(n - k1, k2)
                total += choose_coords * ways_pos * ways_neg
    return total


def beta_ell(n: int, ell: int) -> int:
    return max(signed_ball_size(n, ell, 0), signed_ball_size(n, ell, 1))


def nu_ell(j: int, ell: int) -> int:
    bound = ell ** j
    n = 0
    while beta_ell(n + 1, ell) <= bound:
        n += 1
    return n


@functools.lru_cache(maxsize=None)
def d_max_30030(k: int) -> int:
    """Max count of integers coprime to 30030 in k - 2 consecutive integers."""
    w = max(0, k - 2)
    q, rem = divmod(w, _MOD_30030)
    if rem == 0:
        return q * _PHI_30030
    while _MIN_SPAN_30030[-1] <= rem and len(_MIN_SPAN_30030) <= _PHI_30030:
        m = len(_MIN_SPAN_30030)
        best_span = min(
            map(operator.sub, _COPRIME_EXT[m - 1 : m - 1 + _PHI_30030], _COPRIME_RES)
        ) + 1
        _MIN_SPAN_30030.append(best_span)
    best = bisect.bisect_right(_MIN_SPAN_30030, rem) - 1
    return q * _PHI_30030 + best


def e_bounds(terms: int = 30) -> tuple[Fraction, Fraction]:
    """Rational bounds for e: a partial sum of 1/i! and that sum plus 1/(n! n)."""
    low = sum((Fraction(1, math.factorial(i)) for i in range(terms + 1)), Fraction(0))
    return low, low + Fraction(1, math.factorial(terms) * terms)


def ceil_exp(num: int, den: int) -> int:
    """Least integer c with c >= e^(num/den), decided as c^den against e^num."""
    low, high = e_bounds()
    c = 1
    while Fraction(c) ** den < high ** num:
        c += 1
    if Fraction(c - 1) ** den >= low ** num:
        raise ValueError(f'bounds for e do not decide ceil(exp({num}/{den}))')
    return c


def floor_log(n: int) -> int:
    """Largest integer t with e^t <= n."""
    low, high = e_bounds()
    t = 0
    while low ** (t + 1) <= n:
        t += 1
    if high ** t > n:
        raise ValueError(f'bounds for e do not decide floor(log({n}))')
    return t


def fmt_tex_int(n: int) -> str:
    """Format >= 10000 integers with LaTeX math-safe thin/braced commas."""
    s = str(n)
    if n < 10000:
        return s
    parts: list[str] = []
    while len(s) > 3:
        parts.append(s[-3:])
        s = s[:-3]
    parts.append(s)
    return '{,}'.join(reversed(parts))


def run_instant_witness_box() -> None:
    """Box 1 instant witness check (executed verbatim from Section 1)."""
    from math import gcd, prod
    isp = lambda p: all(p % d for d in range(2, p))
    P = [p for p in range(2, 101) if isp(p)]
    C = [n for n in range(4, 101) if not isp(n)]
    v = lambda n, p: 0 if n % p else 1 + v(n // p, p)
    e = lambda N: gcd(*(v(N, p) for p in P))
    hit = [(C[i], C[j]) for j in range(len(C))
           for i in range(j) if e(prod(C[i:j + 1])) > 2]
    assert hit == [(4, 9)] and e(prod(C[6:12])) == 2


def main() -> None:
    run_instant_witness_box()
    em = Emitter()

    # 1. Exact small witnesses and Box 1 sanity check
    cube_terms = [4, 6, 8, 9]
    cube_prod = math.prod(cube_terms)
    cube_cbrt = next(r for r in range(cube_prod) if r ** 3 >= cube_prod)
    assert cube_cbrt ** 3 == cube_prod

    sq_terms = [14, 15, 16, 18, 20, 21]
    sq_prod = math.prod(sq_terms)
    sq_root = math.isqrt(sq_prod)
    assert sq_root * sq_root == sq_prod

    sieve_small = prime_sieve(2200)
    primes_small = primes_from_sieve(sieve_small)
    next_p_gt_100 = next(p for p in primes_small if p > 100)
    em.emit('cube_prod', cube_prod, note='4*6*8*9')
    em.emit('cube_root', cube_cbrt, note='cube root of 1728')
    em.emit('square_prod', sq_prod, note='14*15*16*18*20*21')
    em.emit('square_root', sq_root, note='sqrt of 25,401,600')
    em.emit('box1_fake_n', (2 ** 3) * next_p_gt_100, note='2^3 * 101 ignored by primes <= 100')
    em.check('witness_identities', cube_prod == 12 ** 3 and sq_prod == 5040 ** 2)

    # 2. Primorials
    primorial_7 = math.prod([2, 3, 5, 7])
    primorial_13 = math.prod([2, 3, 5, 7, 11, 13])
    em.emit('primorial_7', primorial_7, note='2*3*5*7')
    em.emit('primorial_11', math.prod([2, 3, 5, 7, 11]), note='2*3*5*7*11')
    em.emit('primorial_13', primorial_13, note='2*3*5*7*11*13')

    # D*(319): the residue count and the sieves by the first i primes, 7 <= i <= 15
    k_size = 319
    sieve_bounds = []
    for i in range(7, 16):
        dens = Fraction(1)
        for p in primes_small[:i]:
            dens *= Fraction(p - 1, p)
        alpha = 2 ** 36 * dens.numerator // dens.denominator
        sieve_bounds.append((k_size - 2) * (alpha + 1) // 2 ** 36 + 2 ** i - 1)
    d_star = min(d_max_30030(k_size), *sieve_bounds)
    em.emit('d_star_319', d_star, note='D*(319), equal to the bound for D in the first Lean interval')
    em.check('d_star_319', d_star == 66)

    # 3. Packing values nu_ell(j) and Table 1
    ell_list = [4, 5, 7, 11, 13, 109]
    nu_rows: list[str] = []
    for ell in ell_list:
        vals = [nu_ell(j, ell) for j in range(11)]
        cells = [f'${ell}$'] + [f'${v}$' for v in vals]
        nu_rows.append(' & '.join(cells) + r' \\')
    em.emit_table('nu_table', '\n'.join(nu_rows))

    v1_15 = signed_ball_size(15, 4, 1)
    ex_ell, ex_j = ell_list[0], 5
    four_pow_5 = ex_ell ** ex_j
    nu_4_3 = nu_ell(3, 4)
    nu_4_5 = nu_ell(5, 4)
    v0_3_ell5 = signed_ball_size(3, 5, 0)
    em.emit('v1_15_ell4', v1_15, note='|V_1(15)| at ell=4')
    em.emit('four_pow_5', four_pow_5, note='4^5')
    em.emit('nu_4_3', nu_4_3, note='nu_4(3)')
    em.emit('nu_4_5', nu_4_5, note='nu_4(5)')
    em.emit('v0_3_ell5', v0_3_ell5, note='|V_0(3)| at ell=5')
    em.check('signed_ball_example', v1_15 > four_pow_5 and nu_4_3 == 5 and nu_4_5 == 12)

    # 4. Finite Box (Theorem thm:box) & Table 2
    primes_5_109 = [p for p in primes_small if 5 <= p <= 109]
    primes_5_13 = [p for p in primes_5_109 if p <= 13]
    primes_17_109 = [p for p in primes_5_109 if p >= 17]

    box_k4_max = 2184
    box_kprime_max = 318
    box_q_max = max(primes_5_109)
    k4_spans = list(range(5, box_k4_max + 1))
    kprime_spans = list(range(5, box_kprime_max + 1))
    n_k4 = len(k4_spans)
    n_kprime = len(kprime_spans)
    n_q_primes = len(primes_5_109)
    n_q_5_13 = len(primes_5_13)
    n_q_17_109 = len(primes_17_109)
    n_prime_pairs = n_q_primes * n_kprime
    n_box_total = n_k4 + n_prime_pairs

    em.emit('box_k4_max', box_k4_max, note='input_param:fourth-power box upper span')
    em.emit('box_kprime_max', box_kprime_max, note='input_param:prime-exponent box upper span')
    em.emit('box_q_max', box_q_max, note='largest prime exponent in Theorem box')
    em.emit('box_k4_count', n_k4, note='spans 5..2184 for q=4')
    em.emit('box_q_prime_count', n_q_primes, note='primes in [5,109]')
    em.emit('box_q_5_13_count', n_q_5_13, note='primes in [5,13]')
    em.emit('box_q_17_109_count', n_q_17_109, note='primes in [17,109]')
    em.emit('box_kprime_count', n_kprime, note='spans 5..318 for prime q')
    em.emit('box_prime_pairs', n_prime_pairs, note='27 * 314')
    em.emit('box_total_pairs', n_box_total, note='2180 + 8478')

    # Verify exact tiling of Table 2
    q4_segs = [
        (5, 5, 'packing on $2$ primes', r'\texttt{no\_rough\_deleted\_power\_span\_5}'),
        (6, 6, 'active-set count', r'\texttt{lemmaX\_infeasible\_four\_6}'),
        (7, 7, 'active-set count', r'\texttt{lemmaX\_infeasible\_ge\_four\_7}'),
        (8, 8, 'residue sieve', r'\texttt{lemmaX\_infeasible\_four\_8}'),
        (9, 25, 'certificate', r'\texttt{lemmaX\_infeasible\_ge\_four\_9\_to\_25}'),
        (26, 85, 'certificate', r'\texttt{lemmaX\_infeasible\_four\_26\_to\_85}'),
        (86, 1307, 'Corollary P1', r'\texttt{corP1\_excludes\_four\_86\_to\_1307}'),
        (1308, 2184, 'Lemma C4', r'\texttt{corC4\_excludes\_four\_1308\_to\_2184}'),
    ]
    qp_segs = [
        (5, 109, n_q_primes, 5, 5, 'packing on $2$ primes', r'\texttt{no\_rough\_deleted\_power\_span\_5}'),
        (5, 109, n_q_primes, 6, 6, 'residue sieve', r'\texttt{lemmaX\_infeasible\_primes\_6}'),
        (5, 109, n_q_primes, 7, 7, 'active-set count', r'\texttt{lemmaX\_infeasible\_ge\_four\_7}'),
        (5, 13, n_q_5_13, 8, 8, 'residue sieve', r'\texttt{lemmaX\_infeasible\_primes\_5\_to\_13\_8}'),
        (17, 109, n_q_17_109, 8, 8, 'certificate', r'\texttt{lemmaX\_infeasible\_primes\_17\_to\_109\_8}'),
        (5, 109, n_q_primes, 9, 25, 'certificate', r'\texttt{lemmaX\_infeasible\_ge\_four\_9\_to\_25}'),
        (5, 109, n_q_primes, 26, 318, 'Corollary P1', r'\texttt{corP1\_excludes\_all\_primes\_26\_to\_318}'),
    ]
    q4_covered = set()
    box_rows_q4: list[list[str]] = []
    for lo, hi, mech, decl in q4_segs:
        cnt = hi - lo + 1
        for k in range(lo, hi + 1):
            assert k not in q4_covered
            q4_covered.add(k)
        box_rows_q4.append(['$q = 4$', f'${lo} \\le k \\le {hi}$', f'${cnt}$', mech, decl])
    assert q4_covered == set(range(5, box_k4_max + 1))

    qp_covered = set()
    box_rows_qp: list[list[str]] = []
    for qlo, qhi, qcnt, klo, khi, mech, decl in qp_segs:
        qs = [p for p in primes_5_109 if qlo <= p <= qhi]
        assert len(qs) == qcnt
        cnt = qcnt * (khi - klo + 1)
        for q in qs:
            for k in range(klo, khi + 1):
                assert (q, k) not in qp_covered
                qp_covered.add((q, k))
        box_rows_qp.append([
            f'${qlo} \\le q \\le {qhi}$',
            f'${klo} \\le k \\le {khi}$',
            f'${cnt}$',
            mech,
            decl,
        ])
    assert len(qp_covered) == n_prime_pairs
    em.emit_table('box_table_q4', '\n'.join(' & '.join(r) + r' \\' for r in box_rows_q4))
    em.emit_table('box_table_qp', '\n'.join(' & '.join(r) + r' \\' for r in box_rows_qp))
    em.check('box_exact_tiling', len(q4_covered) + len(qp_covered) == n_box_total)

    # 5. Corollary P1 worked example: q=4, k=124, j=5
    k_ex, j_ex = 124, 5
    h_ex = k_ex // 2
    primes_lt_k = [p for p in primes_small if p < k_ex]
    outer_ex = primes_lt_k[j_ex:]
    lhs_ex = h_ex - sum((h_ex + p - 1) // p for p in outer_ex)
    em.emit('corp1_k_ex', k_ex, note='input_param:worked example span')
    em.emit('corp1_h_ex', h_ex, note='even elements in span 124')
    em.emit('corp1_lhs_ex', lhs_ex, note='even-element Corollary P1 LHS at k=124, j=5')
    em.check('corp1_example', lhs_ex == 15 and lhs_ex > nu_4_5)

    # 6. B_3 sharpness witness in (Z/4Z)^3 and Bajnok counterexample in Z/13Z
    z4_set = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    sums_z4: set[tuple[int, int, int]] = set()
    multisets_z4 = 0
    for i in range(len(z4_set)):
        for j in range(i, len(z4_set)):
            for m in range(j, len(z4_set)):
                multisets_z4 += 1
                sums_z4.add((
                    (z4_set[i][0] + z4_set[j][0] + z4_set[m][0]) % 4,
                    (z4_set[i][1] + z4_set[j][1] + z4_set[m][1]) % 4,
                    (z4_set[i][2] + z4_set[j][2] + z4_set[m][2]) % 4,
                ))
    em.check('z4_cube_b3_witness', len(sums_z4) == multisets_z4)

    bajnok_a = [0, 1, 4]
    sums_b3 = {
        (bajnok_a[i] + bajnok_a[j] + bajnok_a[m]) % 13
        for i in range(3) for j in range(i, 3) for m in range(j, 3)
    }
    two_a_minus_a = {(x + y - z) % 13 for x in bajnok_a for y in bajnok_a for z in bajnok_a}
    a_minus_a = {(x - y) % 13 for x in bajnok_a for y in bajnok_a}
    em.check(
        'bajnok_counterexample',
        len(sums_b3) == math.comb(3 + 3 - 1, 3)
        and len(two_a_minus_a) + len(a_minus_a) > 13
        and len(bajnok_a) ** 3 > 2 * 13 - 2,
    )

    # 7. (H1) Step 2 (prime in (b/3, b/2] up to 11.4M), Step 4 (prime gaps < 3.8M), Step 5, Step 6
    sieve_57m = prime_sieve(5_700_000)
    primes_57m = primes_from_sieve(sieve_57m)

    # Check exceptions for 6 <= b <= 21 and zero gaps for 22 <= b < 11,400,000
    step2_exceptions = []
    for b in range(6, 22):
        if not sieve_57m[b]:
            has_p = any(sieve_57m[p] for p in range(b // 3 + 1, b // 2 + 1))
            if not has_p:
                step2_exceptions.append(b)
    # Using consecutive primes p_i < p_{i+1}: interval (b/3, b/2] misses all primes iff b/3 >= p_i and b/2 < p_{i+1}
    # i.e. 3*p_i <= b <= 2*p_{i+1} - 1, which is non-empty iff 3*p_i <= 2*p_{i+1} - 1!
    step2_ok_large = True
    for i in range(len(primes_57m) - 1):
        p_lo, p_hi = primes_57m[i], primes_57m[i + 1]
        if 3 * p_lo >= 11_400_000:
            break
        if 3 * p_lo <= 2 * p_hi - 1 and 2 * p_hi - 1 >= 22:
            # Check if any b >= 22 lies in [3*p_lo, 2*p_hi - 1]
            if max(22, 3 * p_lo) <= min(11_399_999, 2 * p_hi - 1):
                step2_ok_large = False
                break
    em.check('h1_step2_doubled_prime_trap', step2_exceptions == [9, 21] and step2_ok_large)

    # Step 4: consecutive primes with p^- < 3,800,000 and gap g >= 101
    step4_limit = 3_800_000
    step4_min_p = None
    step4_max_g = 0
    for i in range(len(primes_57m) - 1):
        p_lo = primes_57m[i]
        if p_lo >= step4_limit:
            break
        g = primes_57m[i + 1] - p_lo
        if g >= 101:
            if step4_min_p is None:
                step4_min_p = p_lo
            if g > step4_max_g:
                step4_max_g = g
    assert step4_min_p is not None
    step4_e_bound = ceil_exp(500, 99)
    step4_two_e = 2 * step4_e_bound
    step4_slope_half = (step4_e_bound + 1) // 2
    step4_slope_g = 2 * step4_slope_half
    log_floor_step4 = floor_log(step4_limit)
    step4_dusart_denom = 25 * (log_floor_step4 ** 2)
    step2_upper_val = 3 * step4_limit
    em.emit('step2_upper', step2_upper_val, note='input_param:3 * Dusart Prop 6.8 cutoff 3,800,000')
    em.emit('step4_p_limit', step4_limit, note='input_param:Dusart cutoff')
    em.emit('step4_e_bound', step4_e_bound, note='ceil(exp(500/99))')
    em.emit('step4_two_e', step4_two_e, note='2 * 157')
    em.emit('step4_slope_half', step4_slope_half, note='79')
    em.emit('step4_slope_g', step4_slope_g, note='158')
    em.emit('step4_dusart_denom', step4_dusart_denom, note='25 * 15^2')
    em.emit('step4_min_p', step4_min_p, note='min p^- with gap >= 101 below 3.8M')
    em.emit('step4_max_g', step4_max_g, note='max gap g below 3.8M')
    em.check('h1_step4_gap_contradiction', step4_min_p >= step4_slope_g * step4_max_g)
    # log 200 > 21/4, used for pi(k) <= k/4 when k >= 200
    em.check('h1_step4_log_200', e_bounds()[1] ** 21 < 200 ** 4)

    # Step 5: exact bound a <= 1904 (attained at k = 11), b <= 2102 for 6 <= k <= 199
    step5_ks = list(range(6, 200))
    best_a = 0
    best_k = 0
    for k in step5_ks:
        pi_k = sum(1 for p in primes_small if p <= k)
        dmax = d_max_30030(k)
        cands: list[int] = []
        n_prime = k - dmax - pi_k
        if n_prime >= 1:
            fact_km1 = math.factorial(k - 1)
            # largest integer a with a^n_prime <= (k-1)!
            lo, hi = 1, max(2, k)
            while hi ** n_prime <= fact_km1:
                hi *= 2
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if mid ** n_prime <= fact_km1:
                    lo = mid
                else:
                    hi = mid - 1
            cands.append(lo)
        # Even-element bound: both parities of h
        h_lo = k // 2
        n_even = h_lo - pi_k
        if n_even >= 1:
            fact_hm1 = math.factorial((k + 1) // 2 - 1)
            lo, hi = 1, max(2, k)
            while hi ** n_even <= fact_hm1:
                hi *= 2
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if mid ** n_even <= fact_hm1:
                    lo = mid
                else:
                    hi = mid - 1
            cands.append(2 * lo)
        assert cands, f'no bound at k={k}'
        ak = min(cands)
        if ak > best_a:
            best_a = ak
            best_k = k
    step5_max_b = best_a + max(step5_ks) - 1
    em.emit('step5_max_a', best_a, note='max start a in Step 5')
    em.emit('step5_argmax_k', best_k, note='span attaining max a in Step 5')
    em.emit('step5_max_b', step5_max_b, note='best_a + 198')
    em.check('h1_step5_bounds', best_a == 1904 and best_k == 11 and step5_max_b == 2102)

    # Step 6: exact unpruned enumeration of all composite blocks with b <= 2102
    comps_500 = [n for n in range(4, 501) if not sieve_small[n]]
    comps_2102 = [n for n in range(4, step5_max_b + 1) if not sieve_small[n]]
    blocks_500 = len(comps_500) * (len(comps_500) - 1) // 2
    blocks_2102 = len(comps_2102) * (len(comps_2102) - 1) // 2

    # Fast exact valuation-prefix exhaustion over all 1,590,436 blocks with b <= 2102!
    # Every block (a, b) with b <= 2102 only has prime factors <= 1051 (since a,b composite!).
    # Store the parity of each prime exponent in one XOR mask per prefix.
    # Use exact valuation prefixes to screen for odd powers.
    primes_half = [p for p in primes_small if p <= step5_max_b // 2]
    p_index = {p: idx for idx, p in enumerate(primes_half)}
    # Factor each composite in comps_2102
    n_c = len(comps_2102)
    pref_mod2 = [0] * (n_c + 1)
    # Use exact valuation prefixes for 2, 3, 5 and 7. The twelve-column array pref_v is unused.
    first_12 = primes_half[:12]
    pref_v = [[0] * 12 for _ in range(n_c + 1)]
    # And track a random-free exact prime-exponent hash: sum of v_p(n) * p for checking gcd > 1?
    # Even simpler and 100% EXACT: a perfect power has ALL prime exponents sharing a common prime factor q >= 2.
    # For q = 2: pref_mod2[j] == pref_mod2[i] (exact XOR match over ALL primes!).
    # For odd powers, start with gcd(v_2, v_3), then include v_5 and v_7 in turn.
    # Require an odd common factor greater than 1 before computing the full exponent gcd.
    # For (8, 12), the valuations at 2, 3 and 5 are 6, 3 and 1, so the block fails at 5.
    # Wait: even simpler! Every composite block of length >= 2 has an even composite, so v_2 > 0!
    # And if the product is a q-th power (q >= 3), then q divides v_2(P) AND v_3(P) (wait, v_3 could be 0 if length 2 like 4*6 has v_3=1, 8*9 has v_3=2).
    # Keep each composite's factorization, one parity mask per prefix and four valuation prefixes.
    # The search uses no largest-prime-factor prefix.
    # Screen pairs separately for even powers using the parity mask and for odd powers
    # using the valuations at 2, 3, 5 and 7. Check surviving pairs in full.
    # Pass A computes the full exponent gcd for every parity match spanning at least two composites.
    # Pass B computes it only if gcd(v_2, v_3, v_5, v_7) has an odd factor greater than 1.
    # Wait: could v_2(block) == 0? No! Two consecutive composites always contain an even number (two odd composites differ by >= 6? No, 9 and 15 have 10,12,14 between them!).
    # Verify every pair of consecutive composites contains an even number:
    for idx in range(n_c - 1):
        assert comps_2102[idx] % 2 == 0 or comps_2102[idx + 1] % 2 == 0

    # Precompute bitmask mod 2, plus exact v_2, v_3, v_5, v_7 prefixes
    v2_pref = [0] * (n_c + 1)
    v3_pref = [0] * (n_c + 1)
    v5_pref = [0] * (n_c + 1)
    v7_pref = [0] * (n_c + 1)
    max_pf = [0] * n_c
    facs: list[list[tuple[int, int]]] = []
    for idx, val in enumerate(comps_2102):
        rem = val
        mask = pref_mod2[idx]
        fl: list[tuple[int, int]] = []
        for p in primes_half:
            if p * p > rem:
                break
            if rem % p == 0:
                c = 0
                while rem % p == 0:
                    rem //= p
                    c += 1
                fl.append((p, c))
                if c & 1:
                    mask ^= (1 << p_index[p])
        if rem > 1:
            fl.append((rem, 1))
            mask ^= (1 << p_index[rem])
        facs.append(fl)
        pref_mod2[idx + 1] = mask
        v2_pref[idx + 1] = v2_pref[idx] + v_p(val, 2)
        v3_pref[idx + 1] = v3_pref[idx] + v_p(val, 3)
        v5_pref[idx + 1] = v5_pref[idx] + v_p(val, 5)
        v7_pref[idx + 1] = v7_pref[idx] + v_p(val, 7)

    # Check exact power blocks in two complementary exact passes:
    # Pass A (even exponents): exact XOR mask collision (O(n_c) via hash bucket!)
    buckets: dict[int, list[int]] = {}
    power_hits: list[tuple[int, int, int]] = []
    for idx, mask in enumerate(pref_mod2):
        if mask in buckets:
            for prev in buckets[mask]:
                if idx - prev >= 2:
                    # Verify exact exponent gcd over full prime factorization
                    exps: dict[int, int] = {}
                    for k_i in range(prev, idx):
                        for p, c in facs[k_i]:
                            exps[p] = exps.get(p, 0) + c
                    g = math.gcd(*exps.values())
                    if g >= 2:
                        power_hits.append((comps_2102[prev], comps_2102[idx - 1], g))
        buckets.setdefault(mask, []).append(idx)

    # Pass B (odd exponents q >= 3): for every pair (i, j) with gcd(v2, v3, v5, v7) having an odd factor >= 3,
    # verify exact full prime factorization!
    # Wait: gcd(v2, v3, v5, v7) > 1 with odd factor is already tiny! Let's check using integer gcd on prefixes!
    # Actually, compute exact gcd(v2, v3, v5, v7) for all 1.59M pairs? In Python a tight loop of 1.59M takes ~0.35s!
    # Even faster: filter by v_2 >= 3 and (v_2 % 2 != 0 or v_2 >= 6) and gcd(v2, v3) >= 3 (Wait: v3 can be 0 for a=4? No, 4,6 -> v3=1).
    # Note: gcd(a, 0) = a, so the true exponent gcd g ALWAYS divides gcd(dv2, dv3, dv5, dv7)!
    odd_hits: set[tuple[int, int, int]] = set()
    gcd_fn = math.gcd
    for i in range(n_c - 1):
        v2i, v3i, v5i, v7i = v2_pref[i], v3_pref[i], v5_pref[i], v7_pref[i]
        for j in range(i + 2, n_c + 1):
            g4 = gcd_fn(v2_pref[j] - v2i, v3_pref[j] - v3i)
            if g4 < 3:
                continue
            g4 = gcd_fn(g4, v5_pref[j] - v5i)
            if g4 < 3:
                continue
            g4 = gcd_fn(g4, v7_pref[j] - v7i)
            if g4 < 3:
                continue
            # Remove factors of 2 (already covered by Pass A)
            rem_g = g4
            while (rem_g & 1) == 0:
                rem_g >>= 1
            if rem_g >= 3:
                exps = {}
                for k_i in range(i, j):
                    for p, c in facs[k_i]:
                        exps[p] = exps.get(p, 0) + c
                g_full = math.gcd(*exps.values())
                if g_full >= 3:
                    odd_hits.add((comps_2102[i], comps_2102[j - 1], g_full))

    all_power_hits = sorted(set(power_hits) | odd_hits)
    em.emit('comps_le_500', len(comps_500), note='composites <= 500')
    em.emit('blocks_le_500', blocks_500, note='composite blocks b <= 500')
    em.emit('comps_le_2102', len(comps_2102), note='composites <= 2102')
    em.emit('blocks_le_2102', blocks_2102, note='composite blocks b <= 2102')
    em.check('h1_step6_exhaustion_2102', all_power_hits == [(4, 9, 3), (14, 21, 2)])

    # 8. Archived brute.c total composite pairs up to 10,000,000
    sieve_10m = prime_sieve(10_000_000)
    pi_10m = sum(sieve_10m)
    comps_10m = 10_000_000 - 1 - pi_10m  # exclude 1 and primes
    pairs_10m = comps_10m * (comps_10m - 1) // 2
    em.emit('brute_limit', 10_000_000, note='input_param:archived brute.c limit')
    em.emit('brute_total_pairs', pairs_10m, note='C(composites <= 10^7, 2)')
    em.check('brute_pairs_exact', pairs_10m == 43_575_028_620_490)

    # 9. (H4) Exponent bound L(k) for 7 <= k <= 2184
    def n_kj(k: int, j: int) -> int:
        ps = [p for p in primes_small if p < k]
        outer = ps[j:]
        return k - d_max_30030(k) - sum(((k - 1) // p) + 1 for p in outer)

    n_8_0 = n_kj(8, 0)
    n_30_1 = n_kj(30, 1)
    max_lk = 0
    argmax_lk: list[int] = []
    lk_vals: dict[int, int] = {}
    for k in range(7, box_k4_max + 1):
        ps = [p for p in primes_small if p < k]
        dmax_k = d_max_30030(k)
        # Suffix sums of ((k - 1) // p + 1) so outer_sum(j) is O(1)
        m_p = len(ps)
        suf = [0] * (m_p + 1)
        for idx_p in range(m_p - 1, -1, -1):
            suf[idx_p] = suf[idx_p + 1] + ((k - 1) // ps[idx_p]) + 1
        best_l = None
        for j in range(1, m_p + 1):
            if best_l is not None and j >= best_l - 1:
                break
            n_val = k - dmax_k - suf[j]
            if n_val - 1 <= j:
                continue
            num = j * (n_val - 1)
            den = n_val - 1 - j
            l_start = max(2, (num + den - 1) // den)
            if best_l is not None:
                if l_start >= best_l:
                    continue
                hi_test = best_l - 1
                if math.comb(n_val + hi_test - 2, hi_test - 1) <= hi_test ** j:
                    continue
                lo_l, hi_l = l_start, hi_test
            else:
                lo_l, hi_l = l_start, l_start
                while math.comb(n_val + hi_l - 2, hi_l - 1) <= hi_l ** j:
                    lo_l = hi_l + 1
                    hi_l = max(hi_l * 2, lo_l)
            while lo_l < hi_l:
                mid = (lo_l + hi_l) // 2
                if math.comb(n_val + mid - 2, mid - 1) > mid ** j:
                    hi_l = mid
                else:
                    lo_l = mid + 1
            if best_l is None or lo_l < best_l:
                best_l = lo_l
        assert best_l is not None, f'no admissible j at k={k}'
        lk_vals[k] = best_l
        if best_l > max_lk:
            max_lk = best_l
            argmax_lk = [k]
        elif best_l == max_lk:
            argmax_lk.append(k)

    em.emit('n_8_0', n_8_0, note='N(8, 0)')
    em.emit('n_30_1', n_30_1, note='N(30, 1)')
    em.emit('max_lk', max_lk, note='max L(k) over 7 <= k <= 2184')
    em.emit('lk_7', lk_vals[7], note='L(7)')
    em.emit('lk_12', lk_vals[12], note='L(12)')
    em.emit('lk_14', lk_vals[14], note='L(14)')
    em.check('h4_exponent_bound', max_lk == 110 and argmax_lk == [8, 9])

    # 10. Span-24 residue example & mirror vector
    k24 = 24
    p24 = [p for p in primes_small if p < k24]
    r24 = (0, 0, 0, 2, 3, 5, 4, 3, 0)
    mirror24 = tuple((k24 - 1 - r) % p for r, p in zip(r24, p24))
    assert mirror24 == (1, 2, 3, 0, 9, 5, 2, 1, 0)

    def eval_span24(res: tuple[int, ...], j: int) -> dict[str, int]:
        s_set = set(p24[:j])
        o_list = p24[j:]
        u_inner = 0
        eps_end = 0
        nu_cnt = 0
        rho1 = 0
        for pos in range(k24):
            divs = [p for p, r in zip(p24, res) if pos % p == r]
            if not divs:
                if pos in (0, k24 - 1):
                    eps_end += 1
                else:
                    u_inner += 1
            elif all(p in s_set for p in divs):
                nu_cnt += 1
            elif sum(p in o_list for p in divs) == 1:
                rho1 += 1
        h_sum = 0
        n_plus = 0
        for p, r in zip(p24, res):
            if p not in o_list:
                continue
            np_cnt = sum(1 for pos in range(k24) if pos % p == r)
            np_eff = (np_cnt - 1) if (p * p >= k24 and np_cnt % 3 == 1) else np_cnt
            h_sum += np_eff
            if np_eff >= 1:
                n_plus += 1
        b_val = (3 ** (j + 1) - 1) // 2
        rho0 = nu_cnt + eps_end
        f_signed = 1 if rho0 <= 1 else (2 * rho0 - rho0 * rho0)
        rhs_signed = 2 * u_inner + h_sum + n_plus + b_val + f_signed
        rhs_trunc = 2 * u_inner + h_sum + n_plus + b_val + max(0, f_signed)
        return {
            'u_inner': u_inner,
            'eps_end': eps_end,
            'rho0': rho0,
            'rho1': rho1,
            'H': h_sum,
            'n_plus': n_plus,
            'B': b_val,
            'f_signed': f_signed,
            'two_k': 2 * k24,
            'rhs_signed': rhs_signed,
            'rhs_trunc': rhs_trunc,
        }

    ex24 = eval_span24(r24, 2)
    mir24 = eval_span24(mirror24, 2)
    em.emit('span24_u', ex24['u_inner'], note='inner uncovered positions at span 24')
    em.emit('span24_H', ex24['H'], note='H at span 24, j=2')
    em.emit('span24_nplus', ex24['n_plus'], note='n+ at span 24, j=2')
    em.emit('span24_B', ex24['B'], note='(3^3 - 1)/2')
    em.emit('span24_two_k', ex24['two_k'], note='2*24')
    em.emit('span24_rhs_signed', ex24['rhs_signed'], note='signed RHS at span 24')
    em.emit('span24_rhs_trunc', ex24['rhs_trunc'], note='truncated RHS at span 24')
    em.check(
        'span24_example',
        all(
            ex['rhs_signed'] == 47 and ex['rhs_trunc'] == 50 and ex['f_signed'] == -3
            and ex['rho1'] + ex['rho0'] ** 2 <= ex['n_plus'] + ex['B']
            and ex['rho0'] * (ex['rho0'] + 1) // 2 <= 3 ** 2
            for ex in (ex24, mir24)
        ),
    )

    # 11. Tail constants (j = 6) and Shorey constant (ell = 3)
    tail_primes = [p for p in primes_small if p <= 13]
    delta_f = Fraction(1, 1)
    for p in tail_primes:
        delta_f *= Fraction(p - 1, p)
    j_tail = len(tail_primes)
    e_tail = 2 ** (j_tail - 1)  # 32
    r_tail = (4 ** j_tail - 2) // 2  # 2047
    ell3 = 3
    shorey_theta = Fraction(1, 2) * (
        1 + Fraction(4 * ell3 * ell3 - 8 * ell3 + 7, 2 * (ell3 - 1) * (2 * ell3 * ell3 - 5 * ell3 + 4))
    )
    em.emit('tail_delta_num', delta_f.numerator, note='numerator of prod_{p<=13}(1-1/p)')
    em.emit('tail_delta_den', delta_f.denominator, note='denominator of prod_{p<=13}(1-1/p)')
    em.emit('tail_E', e_tail, note='2^5 = 32')
    em.emit('tail_R', r_tail, note='(4^6 - 2)/2 = 2047')
    em.emit('shorey_num', shorey_theta.numerator, note='numerator of Shorey theta at ell=3')
    em.emit('shorey_den', shorey_theta.denominator, note='denominator of Shorey theta at ell=3')
    em.check(
        'tail_and_shorey_constants',
        delta_f == Fraction(192, 1001) and r_tail == 2047 and shorey_theta == Fraction(47, 56),
    )

    # 12. Lean library counts derived from declared data_inputs (trust-boundary.json + data/axioms-draft2.out)
    tb_data = json.loads(Path('trust-boundary.json').read_text(encoding='utf-8'))
    lean_info = tb_data.get('lean') or {}
    closure_files = len(lean_info.get('closure_hashes') or {})
    claims_list = tb_data.get('claims') or []
    main_claims = [c for c in claims_list if c.get('in_main')]
    # A Lean theorem that assumes a published result is counted apart.
    main_kernel = [c for c in main_claims if c.get('tier') == 'lean_kernel']
    main_lean = [c for c in main_kernel if not c.get('external_hypothesis')]
    main_cond = [c for c in main_kernel if c.get('external_hypothesis')]
    ext_artifacts = len(tb_data.get('external_artifacts') or [])
    examples = [s for s in tb_data['theorem_signatures'] if s.get('witness_decl')]
    domain_examples = [s for s in examples if s.get('witness_kind') == 'domain_example']
    assumed = {c['lean_decl'] for c in claims_list if c.get('external_hypothesis')}

    ax_lines = [
        ln.strip()
        for ln in Path('data/axioms-draft2.out').read_text(encoding='utf-8').splitlines()
        if ln.strip()
    ]
    n_decls = 0
    n_no_ax = 0
    n_std_ax = 0
    for ln in ax_lines:
        if 'does not depend on any axioms' in ln:
            n_decls += 1
            n_no_ax += 1
        elif 'depends on axioms:' in ln:
            n_decls += 1
            n_std_ax += 1

    em.emit_ratio('lean_main_ratio', len(main_lean), len(main_claims), note='main results proved in Lean with no assumed result')
    em.emit('lean_main_proved', len(main_lean), note='count of main results proved in Lean with no assumed result')
    em.emit('lean_main_conditional', len(main_cond), note='count of main results proved in Lean given published results')
    em.emit('lean_main_total', len(main_claims), note='total main results in trust-boundary.json')
    em.emit('lean_binder_examples', len(examples) - len(domain_examples), note='Lean example inputs that satisfy every hypothesis')
    em.emit('lean_domain_examples', len(domain_examples), note='Lean example inputs that leave out the assumed results')
    em.check('lean_example_inputs', len(examples) == 11 and {s['decl'] for s in domain_examples} == {s['decl'] for s in examples} & assumed)
    em.emit('lean_public_theorems', n_decls, note='declarations in axioms-draft2.out')
    em.emit('lean_std_axiom_theorems', n_std_ax, note='standard-axiom declarations')
    em.emit('lean_zero_axiom_theorems', n_no_ax, note='zero-axiom declarations')
    em.emit('lean_source_files', closure_files, note='source files in VerifyDraft2 closure')
    em.emit('lean_external_artifacts', ext_artifacts, note='external compute certificates in trust-boundary.json')
    em.check(
        'lean_artifact_counts',
        len(main_lean) == 4 and len(main_cond) == 3 and len(main_claims) == 7 and n_decls == 385
        and n_std_ax == 377 and n_no_ax == 8 and closure_files == 30 and ext_artifacts == 0,
    )

    em.save()


if __name__ == '__main__':
    main()
