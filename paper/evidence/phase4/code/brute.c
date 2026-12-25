// Every block of consecutive composites [m, n] with n <= N whose product is
// a perfect power, by exact exponent bookkeeping.
//   m <= 2000: every n <= min(N, 4m + 100) is tried, with no theory.
//   m >  2000: n runs while n < 1.5 m and stops before the first n = 2p,
//              p prime (Lemma 1 of report.md: no power block with n >= 22
//              reaches 1.5 m or contains a number 2p).
// usage: brute N
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
static unsigned *spf;
static unsigned short *cnt;
static unsigned touched[1 << 16];
static int ntouched, singles;

static void add(unsigned x) {
  while (x > 1) {
    unsigned p = spf[x];
    int e = 0;
    while (x % p == 0) { x /= p; e++; }
    int old = cnt[p];
    if (old == 0) touched[ntouched++] = p;
    if (old == 1) singles--;
    if (old + e == 1) singles++;
    cnt[p] = old + e;
  }
}
static int gcd(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }

int main(int argc, char **argv) {
  unsigned N = (unsigned)strtoul(argv[1], NULL, 10);
  spf = calloc(N + 1, sizeof(unsigned));
  cnt = calloc(N + 1, sizeof(unsigned short));
  for (unsigned i = 2; i <= N; i++) {
    if (spf[i]) continue;
    for (unsigned j = i; j <= N; j += i) if (!spf[j]) spf[j] = i;
  }
  u64 pairs = 0, hits = 0, zero_singles = 0;
  for (unsigned m = 4; m <= N; m++) {
    if (spf[m] == m) continue;                      // m must be composite
    ntouched = 0; singles = 0;
    int members = 0;
    u64 cap = m <= 2000 ? 4ULL * m + 100 : (3ULL * m - 1) / 2;   // n < 1.5 m
    if (cap > N) cap = N;
    for (unsigned n = m; n <= cap; n++) {
      if (spf[n] == n) continue;                    // primes are skipped
      if (m > 2000 && !(n & 1) && spf[n / 2] == n / 2 && n / 2 > 2) break;
      add(n);
      members++;
      pairs++;
      if (singles == 0 && members >= 2) {
        zero_singles++;
        int g = 0;
        for (int i = 0; i < ntouched; i++) g = gcd(g, cnt[touched[i]]);
        if (g >= 2) {
          printf("HIT m=%u n=%u members=%d expgcd=%d\n", m, n, members, g);
          hits++;
        }
      }
    }
    for (int i = 0; i < ntouched; i++) cnt[touched[i]] = 0;
  }
  printf("DONE brute N=%u pairs=%llu no_single_exponent=%llu hits=%llu\n", N, pairs, zero_singles, hits);
  return 0;
}
