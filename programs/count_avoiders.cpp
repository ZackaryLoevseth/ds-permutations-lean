// Counts the permutations of 1..N that avoid the vincular pattern 13-24, by number of descents.
// Usage: count_avoiders N   (N >= 5). Prints N and the counts for 0, 1, ..., N-1 descents, then the total.
// A permutation is built from left to right by inserting the relative rank of the next entry.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long U;
int N;
// state: permutation of size n by relative order; new last value v (0..n). forbidden: some i<=n-3 with
// a<c<b<d, c=last, d=new. for fixed c, d>c is forbidden iff exists earlier pair (a,b), a<c<b, with b<d ->
// threshold = min b over earlier pairs straddling c. so allowed new ranks are an interval
void go(int *p, int n, int des, U *H) {
  if (n == N - 1) { // last step counted in closed form
    int c = p[n - 1], lim = n;
    for (int i = 0; i + 2 < n; i++)
      if (p[i] < c && p[i + 1] > c && p[i + 1] < lim)
        lim = p[i + 1];
    // new rank v<=c : descent (c+1 choices); v>c allowed iff no b with b<d i.e. v<=lim (v is rank inserted:
    // values>=v shift)
    H[des + 1] += c + 1;
    H[des] += lim - c;
    return;
  }
  int c = p[n - 1], lim = n;
  for (int i = 0; i + 2 < n; i++)
    if (p[i] < c && p[i + 1] > c && p[i + 1] < lim)
      lim = p[i + 1];
  int q[20];
  for (int v = 0; v <= lim; v++) {
    for (int i = 0; i < n; i++)
      q[i] = p[i] + (p[i] >= v);
    q[n] = v;
    go(q, n + 1, des + (v <= c), H);
  }
}
int main(int a, char **b) {
  N = atoi(b[1]);
  // all size-4 starts
  vector<vector<int>> S;
  vector<int> z = {0, 1, 2, 3};
  do {
    if (!(z[0] < z[2] && z[2] < z[1] && z[1] < z[3]))
      S.push_back(z);
  } while (next_permutation(z.begin(), z.end()));
  vector<array<U, 20>> R(S.size());
  atomic<int> k{0};
  vector<thread> T;
  for (int t = 0; t < 4; t++)
    T.emplace_back([&] {
      int i;
      while ((i = k++) < (int)S.size()) {
        R[i].fill(0);
        int q[20];
        int d = 0;
        for (int j = 0; j < 4; j++) {
          q[j] = S[i][j];
          if (j && q[j - 1] > q[j])
            d++;
        }
        go(q, 4, d, R[i].data());
      }
    });
  for (auto &t : T)
    t.join();
  U tot = 0;
  printf("%d", N);
  for (int d = 0; d < N; d++) {
    U s = 0;
    for (auto &r : R)
      s += r[d];
    tot += s;
    printf(" %llu", s);
  }
  printf("\n# total %llu\n", tot);
}
