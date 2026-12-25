/* Checker's search for Lemma G (report section 3.7).
 *
 * Written from the statement of Lemma G, not from cert_geom.c.
 * Positions 0..k-1 are bits of a 64-bit word (k <= 63).
 *
 * A residue vector (r_p), p prime < k, PASSES when there is e in {0, 1}
 * with e <= |U| and e + Eu <= 1 such that for every split m1 = 0..mmax
 * (z = m1-th prime < k), with q0 = nu + Eu + e:
 *   (i)   2k <= 2(|U| - e) + H + nplus + B + f(q0)
 *   (ii)  q1 + q0^2 <= nplus + B
 *   (iii) q0 (q0 + 1) / 2 <= 3^m1
 * where B = (3^(m1+1) - 1)/2, f(q) = 1 for q <= 1 and 2q - q^2 otherwise.
 *
 * Pruning (derived in check.md, section "Lemma G search"):
 *   A (from (i), every split):  an upper bound of the right side of (i)
 *     over all completions is  2|U_now| + G_assigned + G_max_rest + B + 1.
 *   B (from (ii), every split whose small primes are all assigned):
 *     a lower bound of q1 + nu^2 over all completions is
 *     q1_now - rho + (nu_now >= 1 ? 2 nu_now - 1 : 0),  rho = the largest
 *     total size of the classes still to come; the right side is at most
 *     nplus_assigned + (number of primes of O still to come) + B.
 * Option -a 1 switches all pruning off (every residue vector is a leaf).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#define MAXP 20
#define MAXM 6

static int k, np, mmax = 4, noprune = 0, verbose = 0, pruneB = 1;
static int pr[MAXP];
static uint64_t cls[MAXP][64];      /* class mask of prime index j, residue r */
static int nprime_[MAXP][64];       /* N'_p for that residue */
static int gain[MAXP][64];          /* N'_p + [N'_p >= 1] */
static int sufG[MAXP + 1];          /* sum of max gain over prime index >= j */
static int sufN[MAXP + 1];          /* sum of max class size, index >= j */
static int sufPlus[MAXP + 1];       /* number of primes, index >= j, max N' >= 1 */
static int Bm[MAXM], pow3[MAXM];
static uint64_t inner, ends;
static long long nodes, leaves, passing;
static int res[MAXP];
static FILE *vout;

static inline int pc(uint64_t x) { return __builtin_popcountll(x); }

static int f_of(int q) { return q <= 1 ? 1 : 2 * q - q * q; }

/* the leaf test, from the statement of the lemma */
static int leaf_test(void) {
    uint64_t any = 0;
    for (int j = 0; j < np; j++) any |= cls[j][res[j]];
    int U = pc(inner & ~any), Eu = pc(ends & ~any);
    for (int e = 0; e <= 1; e++) {
        if (e > U || e + Eu > 1) continue;
        int ok = 1;
        for (int m1 = 0; m1 <= mmax && m1 <= np && ok; m1++) {
            uint64_t smask = 0, ge1 = 0, ge2 = 0;
            int H = 0, nplus = 0;
            for (int j = 0; j < m1; j++) smask |= cls[j][res[j]];
            for (int j = m1; j < np; j++) {
                uint64_t c = cls[j][res[j]];
                ge2 |= ge1 & c;
                ge1 |= c;
                H += nprime_[j][res[j]];
                nplus += nprime_[j][res[j]] >= 1;
            }
            int nu = pc(smask & ~ge1), q1 = pc(ge1 & ~ge2);
            int q0 = nu + Eu + e;
            if (2 * k > 2 * (U - e) + H + nplus + Bm[m1] + f_of(q0)) ok = 0;
            else if (q1 + q0 * q0 > nplus + Bm[m1]) ok = 0;
            else if (q0 * (q0 + 1) / 2 > pow3[m1]) ok = 0;
        }
        if (ok) return 1;
    }
    return 0;
}

typedef struct {
    uint64_t any;
    uint64_t smask[MAXM], ge1[MAXM], ge2[MAXM];
    int G[MAXM], nplus[MAXM];
} state;

static void dfs(int d, const state *s) {
    nodes++;
    if (d == np) {
        leaves++;
        if (leaf_test()) {
            passing++;
            if (vout) {
                for (int j = 0; j < np; j++)
                    fprintf(vout, "%d%c", res[j], j + 1 < np ? ' ' : '\n');
            }
        }
        return;
    }
    for (int r = 0; r < pr[d]; r++) {
        state t = *s;
        uint64_t c = cls[d][r];
        t.any |= c;
        int dead = 0;
        int Unow = pc(inner & ~t.any);
        for (int m1 = 0; m1 <= mmax && m1 <= np; m1++) {
            if (d < m1) {
                t.smask[m1] |= c;      /* prime index d belongs to S */
            } else {
                t.ge2[m1] |= t.ge1[m1] & c;
                t.ge1[m1] |= c;
                t.G[m1] += gain[d][r];
                t.nplus[m1] += nprime_[d][r] >= 1;
            }
            if (noprune) continue;
            /* unassigned primes of O: index > max(d, m1 - 1) */
            int first = (d + 1 > m1) ? d + 1 : m1;
            if (2 * k > 2 * Unow + t.G[m1] + sufG[first] + Bm[m1] + 1) {
                dead = 1;
                break;
            }
            if (pruneB && d + 1 >= m1) {
                int q1 = pc(t.ge1[m1] & ~t.ge2[m1]);
                int nu = pc(t.smask[m1] & ~t.ge1[m1]);
                int lb = q1 - sufN[d + 1] + (nu >= 1 ? 2 * nu - 1 : 0);
                if (lb > t.nplus[m1] + sufPlus[d + 1] + Bm[m1]) {
                    dead = 1;
                    break;
                }
            }
        }
        if (dead) continue;
        res[d] = r;
        dfs(d + 1, &t);
    }
}

int main(int argc, char **argv) {
    int opt;
    const char *vfile = NULL;
    while ((opt = getopt(argc, argv, "k:a:m:v:b:h")) != -1) {
        switch (opt) {
        case 'k': k = atoi(optarg); break;        /* -k span */
        case 'a': noprune = atoi(optarg); break;  /* -a 1: no pruning */
        case 'm': mmax = atoi(optarg); break;     /* -m largest split */
        case 'v': vfile = optarg; break;          /* -v file for passing vectors */
        case 'b': pruneB = atoi(optarg); break;   /* -b 0: rule B off */
        default:
            fprintf(stderr, "usage: geom -k span [-a 1] [-m mmax] [-v file] [-b 0]\n");
            return 2;
        }
    }
    (void)verbose;
    if (k < 4 || k > 63 || mmax >= MAXM) { fprintf(stderr, "bad arguments\n"); return 2; }
    np = 0;
    for (int n = 2; n < k; n++) {
        int isp = 1;
        for (int d = 2; d * d <= n; d++) if (n % d == 0) isp = 0;
        if (isp) pr[np++] = n;
    }
    if (mmax > np) mmax = np;
    inner = 0;
    for (int i = 1; i <= k - 2; i++) inner |= 1ULL << i;
    ends = 1ULL | (1ULL << (k - 1));
    for (int j = 0; j < np; j++) {
        int p = pr[j];
        for (int r = 0; r < p; r++) {
            uint64_t m = 0;
            for (int i = r; i < k; i += p) m |= 1ULL << i;
            cls[j][r] = m;
            int N = pc(m), Np = N;
            if (p * p >= k && N % 3 == 1) Np = N - 1;
            nprime_[j][r] = Np;
            gain[j][r] = Np + (Np >= 1);
        }
    }
    for (int j = np; j >= 0; j--) {
        if (j == np) { sufG[j] = sufN[j] = sufPlus[j] = 0; continue; }
        int mg = 0, mn = 0, mp = 0;
        for (int r = 0; r < pr[j]; r++) {
            if (gain[j][r] > mg) mg = gain[j][r];
            if (pc(cls[j][r]) > mn) mn = pc(cls[j][r]);
            if (nprime_[j][r] >= 1) mp = 1;
        }
        sufG[j] = sufG[j + 1] + mg;
        sufN[j] = sufN[j + 1] + mn;
        sufPlus[j] = sufPlus[j + 1] + mp;
    }
    int p3 = 1;
    for (int m1 = 0; m1 < MAXM; m1++) { pow3[m1] = p3; Bm[m1] = (3 * p3 - 1) / 2; p3 *= 3; }
    if (vfile) vout = fopen(vfile, "w");
    state s0;
    memset(&s0, 0, sizeof s0);
    dfs(0, &s0);
    if (vout) fclose(vout);
    printf("k %d primes %d splits 0..%d %s nodes %lld leaves %lld passing %lld %s\n",
           k, np, mmax, noprune ? "noprune" : (pruneB ? "pruneAB" : "pruneA"),
           nodes, leaves, passing, passing ? "FEASIBLE" : "INFEASIBLE");
    return 0;
}
