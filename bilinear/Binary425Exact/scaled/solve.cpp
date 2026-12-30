#include "lifts.hpp"
int main() {
    startup();
    g.resize(4);
    int total = 0, idx = 0;
    int hist[21] = {};
    map<pair<int, int>, int> good;
    while (cin >> g[0] >> g[1] >> g[2] >> g[3]) {
        ++idx;
        U Y[1024];
        for (U b = 1; b < 1024; b++)
            Y[b] = G(b & 31) ^ G(b >> 5) * 2;
        for (U c = 1; c < 32; c++)
            for (U d = 1; d < 32; d++)
                if (c != d) {
                    Space S;
                    int n = 0, n0 = 0, full = 0;
                    for (U b = 1; b < 1024; b++) {
                        U l = alpha[c][d][b];
                        if (!l) {
                            if (!Y[b]) {
                                n += 255;
                                n0++;
                                for (int j = 0; j < 8; j++)
                                    S.add(lift(1 << j, b));
                            }
                        } else if (U a = sol[l][Y[b]]) {
                            n++;
                            S.add(lift(a, b));
                            full += bool((a & 15) && (a >> 4) && ((a & 15) ^ (a >> 4)));
                        }
                    }
                    ++total;
                    ++hist[S.out];
                    if (S.out == 20) {
                        cout << idx << " ";
                        for (auto a : g)
                            cout << a << " ";
                        cout << c << " " << d << " " << n << " " << n0 << " " << full << " " << S.dim
                             << "\n";
                        ++good[{n0, S.dim}];
                    }
                }
    }
    cerr << "total " << total << "\n";
    for (int i = 0; i <= 20; i++)
        if (hist[i])
            cerr << i << " " << hist[i] << "\n";
    for (auto [p, n] : good)
        cerr << "pass n0=" << p.first << " rank=" << p.second << " " << n << "\n";
    return 0;
}
