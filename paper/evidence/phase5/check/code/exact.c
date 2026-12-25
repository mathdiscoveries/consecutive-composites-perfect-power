/* Checker's search for Lemma E (report section 3.8).
 *
 * Written from the statement of Lemma E, not from cert_exact.c.
 *
 * For a span k (4 <= k <= 31) and a residue vector (r_p), p prime < k, the
 * class patterns of p are computed from every residue a mod p^T (p^T >= k,
 * a = r_p mod p):  w(i) = max{t <= T : i = a mod p^t},  the deep position
 * (w = T) takes the value that makes the sum over the class vanish mod 3,
 * a residue with no deep position and a non-zero sum is dropped, equal
 * patterns are merged.
 *
 * (E1) the two ends are not both in no class.
 * (E2) the vectors c(i), over the positions in some class, with the zero
 *      vector for an end in no class, are pairwise different and their
 *      differences over ordered pairs are pairwise different.
 * (E3) for every prime q = 1 mod 3, k <= q <= qmax, some M mod q has, for
 *      every position of (E2): M + i = 0 or (M + i)/A_i a non-zero cube.
 *
 * Residue vectors come from a file (-v, one vector per line: the list
 * written by geom -v), or from a full enumeration (-a 1), or from an
 * enumeration pruned only by the trivial consequence of (E2) stated in
 * check.md (-a 2): the positions lying in classes of the first m1 primes
 * only number at most Q(m1), Q = 1, 2, 3, 6, 12 for m1 = 0..4.
 * With -s N -t R only the residue vectors with (r of the largest prime)
 * mod N == R are searched (shards).
 *
 * Within one residue vector the primes are taken in increasing order and a
 * position enters the Sidon test when its last class has been chosen.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#define MAXP 11
#define MAXK 32
#define MAXPAT 64
#define NQ 64

static int k, np, qmax = 400;
static int pr[MAXP], pw3[MAXP + 1];
static int npat[MAXP][32];                 /* number of patterns of (prime index, residue) */
static unsigned char pat[MAXP][32][MAXPAT][MAXK];
static uint32_t cmask[MAXP][32];
static int Nmax[MAXP], sufN[MAXP + 1];
static int nq, qs[NQ];
static unsigned char iscube[NQ][512];
static int inv[NQ][512];
static long long n_vec, n_e1, n_e12, n_e123, n_leaf_nodes, n_nodes;
static long long disc[NQ];
static int res[MAXP];
static int shardN = 1, shardR = 0;
static int Qcap[5] = {1, 2, 3, 6, 12};

/* Sidon bookkeeping: vectors are base-3 codes below 3^np <= 3^11 */
static int *vecCount, *diffCount;
static int lo_n, hi_n;                     /* split of the coordinates */
static unsigned short *subLo, *subHi;      /* componentwise subtraction mod 3 */
static int loSize, hiSize;
static int fin[MAXK + 2], nfin;
static int bad;                            /* number of counts above 1 */

static inline int sub3(int a, int b) {
    return subHi[(a / loSize) * hiSize + (b / loSize)] * loSize
         + subLo[(a % loSize) * loSize + (b % loSize)];
}

static void add_final(int v) {
    if (++vecCount[v] > 1) bad++;
    for (int t = 0; t < nfin; t++) {
        int y = fin[t];
        if (y == v) continue;              /* a duplicate is already counted in bad */
        if (++diffCount[sub3(v, y)] > 1) bad++;
        if (++diffCount[sub3(y, v)] > 1) bad++;
    }
    fin[nfin++] = v;
}

static void remove_final(void) {
    int v = fin[--nfin];
    for (int t = 0; t < nfin; t++) {
        int y = fin[t];
        if (y == v) continue;
        if (--diffCount[sub3(v, y)] >= 1) bad--;
        if (--diffCount[sub3(y, v)] >= 1) bad--;
    }
    if (--vecCount[v] >= 1) bad--;
}

static int lastp[MAXK];                    /* last prime index covering a position, -1 if none */
static int code[MAXP + 1][MAXK];
static int digit[MAXP][MAXK];
static uint32_t covered;
static int zero_end;                       /* position of an end in no class, or -1 */

static void sieve_leaf(void) {
    /* (E3): the first sieve prime that has no admissible M discards the pattern */
    int pos[MAXK + 1], A[MAXK + 1], npos = 0;
    for (int qi = 0; qi < nq; qi++) {
        int q = qs[qi];
        npos = 0;
        for (int i = 0; i < k; i++) {
            if (covered >> i & 1) {
                int a = 1;
                for (int j = 0; j < np; j++)
                    for (int e = 0; e < digit[j][i]; e++) a = a * pr[j] % q;
                pos[npos] = i; A[npos++] = a;
            } else if (i == zero_end) {
                pos[npos] = i; A[npos++] = 1;
            }
        }
        int found = 0;
        for (int M = 0; M < q && !found; M++) {
            int ok = 1;
            for (int t = 0; t < npos && ok; t++) {
                int v = (M + pos[t]) % q;
                if (v == 0) continue;
                if (!iscube[qi][v * inv[qi][A[t]] % q]) ok = 0;
            }
            found = ok;
        }
        if (!found) { disc[qi]++; return; }
    }
    n_e123++;
    printf("SURVIVOR k %d residues", k);
    for (int j = 0; j < np; j++) printf(" %d:%d", pr[j], res[j]);
    printf(" classes");
    for (int i = 0; i < k; i++) {
        printf(" [");
        for (int j = 0; j < np; j++) printf("%d", digit[j][i]);
        printf("]");
    }
    printf("\n");
}

static void deep_dfs(int j) {
    n_nodes++;
    if (j == np) { n_leaf_nodes++; n_e12++; sieve_leaf(); return; }
    int r = res[j];
    for (int t = 0; t < npat[j][r]; t++) {
        const unsigned char *c = pat[j][r][t];
        int added = 0;
        for (int i = 0; i < k; i++) {
            digit[j][i] = c[i];
            code[j + 1][i] = code[j][i] + c[i] * pw3[j];
        }
        for (int i = 0; i < k; i++)
            if (lastp[i] == j) { add_final(code[j + 1][i]); added++; }
        if (!bad) deep_dfs(j + 1);
        while (added--) remove_final();
    }
}

static void do_vector(void) {
    n_vec++;
    covered = 0;
    for (int i = 0; i < k; i++) lastp[i] = -1;
    for (int j = 0; j < np; j++) {
        covered |= cmask[j][res[j]];
        for (int i = 0; i < k; i++) if (cmask[j][res[j]] >> i & 1) lastp[i] = j;
    }
    int e0 = !(covered & 1), e1 = !(covered >> (k - 1) & 1);
    if (e0 && e1) return;                  /* (E1) fails */
    n_e1++;
    zero_end = e0 ? 0 : (e1 ? k - 1 : -1);
    for (int i = 0; i < k; i++) code[0][i] = 0;
    nfin = 0; bad = 0;
    if (zero_end >= 0) add_final(0);
    deep_dfs(0);
    while (nfin) remove_final();
}

static int prune_mode;                     /* 1: none, 2: the trivial rule */

static void geom_dfs(int d, uint32_t only[5], uint32_t any) {
    /* only[m1]: positions in classes of the first m1 primes and in no later class so far */
    if (d == np) { do_vector(); return; }
    for (int r = 0; r < pr[d]; r++) {
        if (d == np - 1 && shardN > 1 && r % shardN != shardR) continue;
        uint32_t c = cmask[d][r], o2[5];
        int dead = 0;
        for (int m1 = 0; m1 <= 4; m1++) {
            if (d < m1) o2[m1] = only[m1] | c;
            else o2[m1] = only[m1] & ~c;
            if (prune_mode == 2 && m1 >= 1 && m1 <= np && d + 1 >= m1) {
                int nu = __builtin_popcount(o2[m1]);
                if (nu - sufN[d + 1] > Qcap[m1]) { dead = 1; break; }
            }
        }
        if (dead) continue;
        res[d] = r;
        geom_dfs(d + 1, o2, any | c);
    }
}

int main(int argc, char **argv) {
    int opt;
    const char *vfile = NULL;
    while ((opt = getopt(argc, argv, "k:a:v:q:s:t:h")) != -1) {
        switch (opt) {
        case 'k': k = atoi(optarg); break;           /* -k span */
        case 'a': prune_mode = atoi(optarg); break;  /* -a 1 every vector, 2 trivial rule */
        case 'v': vfile = optarg; break;             /* -v file of residue vectors */
        case 'q': qmax = atoi(optarg); break;        /* -q largest sieve prime */
        case 's': shardN = atoi(optarg); break;      /* -s number of shards */
        case 't': shardR = atoi(optarg); break;      /* -t this shard */
        default:
            fprintf(stderr, "usage: exact -k span (-v file | -a 1 | -a 2) [-q qmax] [-s N -t R]\n");
            return 2;
        }
    }
    if (k < 4 || k >= MAXK || (!vfile && !prune_mode)) { fprintf(stderr, "bad arguments\n"); return 2; }
    np = 0;
    for (int n = 2; n < k; n++) {
        int isp = 1;
        for (int d = 2; d * d <= n; d++) if (n % d == 0) isp = 0;
        if (isp) pr[np++] = n;
    }
    pw3[0] = 1;
    for (int j = 0; j < MAXP; j++) pw3[j + 1] = pw3[j] * 3;
    /* patterns */
    for (int j = 0; j < np; j++) {
        int p = pr[j], T = 1, P = p;
        while (P < k) { P *= p; T++; }
        Nmax[j] = 0;
        for (int r = 0; r < p; r++) {
            uint32_t m = 0;
            for (int i = r; i < k; i += p) m |= 1u << i;
            cmask[j][r] = m;
            if (__builtin_popcount(m) > Nmax[j]) Nmax[j] = __builtin_popcount(m);
            npat[j][r] = 0;
            for (int a = r; a < P; a += p) {
                unsigned char c[MAXK];
                int deep = -1, sum = 0;
                for (int i = 0; i < k; i++) {
                    int w = 0, pt = p;
                    for (int t = 1; t <= T; t++) {
                        if (((i - a) % pt + pt) % pt == 0) w = t; else break;
                        pt *= p;
                    }
                    c[i] = w % 3;
                    if (w == T) deep = i; else sum += w;
                }
                if (deep >= 0) c[deep] = (3 - sum % 3) % 3;
                else if (sum % 3 != 0) continue;
                int dup = 0;
                for (int t = 0; t < npat[j][r] && !dup; t++)
                    if (!memcmp(pat[j][r][t], c, k)) dup = 1;
                if (dup) continue;
                if (npat[j][r] >= MAXPAT) { fprintf(stderr, "MAXPAT\n"); return 3; }
                memcpy(pat[j][r][npat[j][r]++], c, k);
            }
        }
    }
    sufN[np] = 0;
    for (int j = np - 1; j >= 0; j--) sufN[j] = sufN[j + 1] + Nmax[j];
    /* sieve primes */
    nq = 0;
    for (int q = k; q <= qmax; q++) {
        int isp = q >= 2;
        for (int d = 2; d * d <= q; d++) if (q % d == 0) isp = 0;
        if (!isp || q % 3 != 1) continue;
        qs[nq] = q;
        for (int x = 1; x < q; x++) iscube[nq][(int)((long long)x * x % q * x % q)] = 1;
        for (int x = 1; x < q; x++)
            for (int y = 1; y < q; y++) if (x * y % q == 1) inv[nq][x] = y;
        nq++;
    }
    /* subtraction tables */
    lo_n = np / 2; hi_n = np - lo_n;
    loSize = pw3[lo_n]; hiSize = pw3[hi_n];
    subLo = malloc(sizeof(unsigned short) * loSize * loSize);
    subHi = malloc(sizeof(unsigned short) * hiSize * hiSize);
    for (int half = 0; half < 2; half++) {
        int n = half ? hi_n : lo_n, size = half ? hiSize : loSize;
        unsigned short *tab = half ? subHi : subLo;
        for (int a = 0; a < size; a++)
            for (int b = 0; b < size; b++) {
                int out = 0, x = a, y = b;
                for (int t = 0; t < n; t++) {
                    out += ((x % 3 - y % 3 + 3) % 3) * pw3[t];
                    x /= 3; y /= 3;
                }
                tab[a * size + b] = (unsigned short)out;
            }
    }
    vecCount = calloc(pw3[np], sizeof(int));
    diffCount = calloc(pw3[np], sizeof(int));
    if (vfile) {
        FILE *fh = fopen(vfile, "r");
        char line[512];
        if (!fh) { fprintf(stderr, "cannot open %s\n", vfile); return 2; }
        while (fgets(line, sizeof line, fh)) {
            if (line[0] == '#' || line[0] == '\n') continue;
            char *s = line;
            int ok = 1;
            for (int j = 0; j < np; j++) {
                char *end;
                long v = strtol(s, &end, 10);
                if (end == s || v < 0 || v >= pr[j]) { ok = 0; break; }
                res[j] = (int)v; s = end;
            }
            if (!ok) { fprintf(stderr, "bad line: %s", line); return 2; }
            do_vector();
        }
        fclose(fh);
    } else {
        uint32_t only[5] = {0, 0, 0, 0, 0};
        geom_dfs(0, only, 0);
    }
    printf("k %d primes %d source %s", k, np, vfile ? "list" : (prune_mode == 1 ? "all" : "trivial-rule"));
    if (shardN > 1) printf(" shard %d/%d", shardR, shardN);
    printf(" vectors %lld passE1 %lld nodes %lld patterns_E1E2 %lld patterns_E3 %lld %s",
           n_vec, n_e1, n_nodes, n_e12, n_e123, n_e123 ? "FEASIBLE" : "INFEASIBLE");
    printf(" discards");
    for (int qi = 0; qi < nq; qi++) if (disc[qi]) printf(" %d:%lld", qs[qi], disc[qi]);
    printf("\n");
    return 0;
}
