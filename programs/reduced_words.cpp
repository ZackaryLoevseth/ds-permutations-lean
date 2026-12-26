// Counts the reduced words of Section 2 by length: words over r letters that use every letter, have no two
// equal letters next to each other, contain no i j i j with i < j, and have some i+1 before some i for each
// i. Usage: reduced_words r 0   (r <= 7). Prints L and A_{r,L}. With 1 instead of 0 it forbids j i j i, the
// case 24-13. Method: transfer over states (last letter, progress of each forbidden subsequence, letters
// used, boundary condition).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 W;
typedef unsigned long long U;
struct K {
  U a, b;
  bool operator==(const K &o) const { return a == o.a && b == o.b; }
};
struct Hh {
  size_t operator()(const K &k) const {
    return k.a * 0x9E3779B97F4A7C15ULL ^ (k.b + 0x7F4A7C15) * 0xC2B2AE3D27D4EB4FULL;
  }
};
int main(int c, char **v) {
  int r = atoi(v[1]), k = atoi(v[2]);
  int id[9][9], m = 0;
  for (int i = 0; i < r; i++)
    for (int j = i + 1; j < r; j++)
      id[i][j] = m++;
  // a: 2 bits per pair; b: last letter (4 bits), used mask r bits, witness mask r bits
  unordered_map<K, U, Hh> cur, nx;
  cur[{0, 15}] = 1;
  for (int L = 1; L <= 60 && !cur.empty(); L++) {
    nx.clear();
    for (auto &e : cur) {
      U a = e.first.a, b = e.first.b;
      int last = b & 15;
      U used = (b >> 4) & 255, wit = (b >> 12) & 255;
      for (int x = 0; x < r; x++)
        if (x != last) {
          U A = a;
          bool ok = true;
          for (int y = 0; y < r && ok; y++)
            if (y != x) {
              int i = min(x, y), j = max(x, y), t = 2 * id[i][j];
              int s = (A >> t) & 3;
              int first = k == 0 ? i : j, second = k == 0 ? j : i;
              int want = (s % 2 == 0) ? first : second;
              if (x == want) {
                if (s == 3)
                  ok = false;
                else
                  A += 1ULL << t;
              }
            }
          if (!ok)
            continue;
          U us = used | 1u << x, wt = wit;
          if (x + 1 < r && (used >> (x + 1) & 1))
            wt |= 1u << x;
          nx[{A, (U)x | us << 4 | wt << 12}] += e.second;
        }
    }
    swap(cur, nx);
    U tot = 0;
    for (auto &e : cur) {
      U b = e.first.b;
      if (((b >> 4) & 255) == (1u << r) - 1 && ((b >> 12) & 255) == (1u << (r - 1)) - 1)
        tot += e.second;
    }
    if (tot)
      printf("%d %llu\n", L, tot);
    fprintf(stderr, "L%d states %zu\n", L, cur.size());
  }
}
