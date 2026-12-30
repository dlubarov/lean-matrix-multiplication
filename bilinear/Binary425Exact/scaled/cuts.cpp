#include "lifts.hpp"
#include <array>
using L = uint64_t;
struct Catalog {
    int id, c, d, n0;
    vector<U> a, b;
    vector<X> v;

    U count = 0;
    bool init() {
        g.resize(4);
        int n, h, r;
        if (!(cin >> id >> g[0] >> g[1] >> g[2] >> g[3] >> c >> d >> n >> n0 >> h >> r))
            return false;
        for (U j = 1; j < 1024; j++) {
            U l = alpha[c][d][j];
            U Y = G(j & 31) ^ G(j >> 5) * 2;
            if (!l) {
                if (!Y) {
                    count += 255;
                    for (int k = 1; k < 256; k++)
                        add(k, j);
                }
            } else if (U i = sol[l][Y]) {
                ++count;
                add(i, j);
            }
        }
        assert(count == n);
        return true;
    }
    void add(U i, U j) {
        a.push_back(i);
        b.push_back(j);
        v.push_back(lift(i, j));
    }
};
struct Words {
    X piv[80]{};
    U label[80]{};
    int dim = 0;
    U add(X z) {
        z >>= 20;
        U w = 0;
        while (z) {
            int j = 63 - __builtin_clzll(z);
            if (piv[j]) {
                z ^= piv[j];
                w ^= label[j];
            } else {
                piv[j] = z;
                assert(dim < 23);
                U x = 1 << dim++;
                label[j] = w ^ x;
                return x;
            }
        }
        return w;
    }
};
inline int weight(X z) { return __builtin_popcountll(z) + __builtin_popcountll(z >> 64); }
inline int lowx(X z) { return L(z) ? __builtin_ctzll(z) : 64 + __builtin_ctzll(z >> 64); }
using Masks = vector<X>;
#include "action.hpp"
struct Search : Aut {
    L nodes[12]{}, flats[12]{}, cuts[12]{};
    X removed[12]{}, parent[12]{}, full[12]{};
    Masks codes[12], plane[12];
    X gen[24];
    int top = 0;
    int setup(X include) {
        fill_n(gen, 24, 0);
        Words d;
        for (X m = include; m; m &= m - 1) {
            U l = d.add(v[lowx(m)]);
            while (l) {
                gen[__builtin_ctz(l)] |= m & -m;
                l &= l - 1;
            }
        }
        return d.dim;
    }
    void fillCode(X inc, int t, int lim) {
        auto &list = codes[t];
        list.clear();
        int r = 0;
        X P[128]{};
        X basis[24];
        for (int j = 0; j < top + 12; j++) {
            X m = gen[j];
            while (m & inc) {
                int k = lowx(m & inc);
                if (!P[k]) {
                    basis[r++] = m;
                    P[k] = m;
                    break;
                }
                m ^= P[k];
            }
        }
        assert(r == t + 12);
        X f = 0;
        for (int i = 1; i < 1 << r; i++) {
            f ^= basis[__builtin_ctz(i)];
            if (weight(f & inc) <= lim)
                list.push_back(f);
        }
    }
    void check(X inc, int t, int E) {
        int Lft = weight(inc) - 32;
        if (!t) {
            cerr << "CANDIDATE " << weight(inc) << "\n";
            for (X m = inc; m; m &= m - 1)
                cerr << a[lowx(m)] << " " << b[lowx(m)] << "\n";
            exit(3);
        }
        ++nodes[t];
        int lim = (Lft * (1 << (t - 1))) / ((1 << t) - 1);
        int need = 2 * lim - Lft;
        int z = min(Lft, 2);
        if (E < need) {
            E = max(z, need);
            fillCode(inc, t, (Lft + E) / 2);
        }
        // greedy minimum weight. Each equation must be at least as heavy
        // as its ancestor before projection. Check both members of each coset.
        for (X F : codes[t]) {
            X f = F & inc;
            int w = weight(f);
            if (w > lim)
                continue;
            if (t < top && 2 * w < weight(removed[t + 1]))
                continue;
            bool okay = true;
            // test every lift of F under the preceding cuts
            plane[t].clear();
            plane[t].push_back(F);
            for (int j = t + 1; j <= top && okay; j++) {
                int k = plane[t].size();
                int best = weight(removed[j]);
                for (int i = 0; i < k; i++) {
                    X p = plane[t][i] & parent[j], q = p ^ removed[j];
                    if (weight(p) < best || (weight(p) == best && p < removed[j]) ||
                        weight(q) < best || (weight(q) == best && q < removed[j])) {
                        okay = false;
                        break;
                    }
                    plane[t].push_back(plane[t][i] ^ full[j]);
                }
            }
            if (!okay || !least(f, t))
                continue;
            ++cuts[t];
            X child = inc ^ f;
            Space S;
            for (X m = child; m; m &= m - 1)
                S.add(v[lowx(m)]);
            if (S.out != 20 || S.dim != 31 + t)
                continue;
            ++flats[t];
            removed[t] = f;
            parent[t] = inc;
            full[t] = F;
            if (t > 1) {
                auto &n = codes[t - 1];
                n.clear();
                int maxChild = (Lft - w + E) / 2;
                for (X x : codes[t]) {
                    X r = x & child;
                    if (!r || weight(r) > maxChild)
                        continue;
                    int lost = weight(x & f);
                    if (2 * lost > w || (2 * lost == w && (x & inc) > ((x & inc) ^ f)))
                        continue;
                    n.push_back(x);
                }
            }
            check(child, t - 1, E);
        }
    }
    void print() {
        for (int i = top; i; i--)
            cerr << " " << i << " nodes " << nodes[i] << " cuts " << cuts[i] << " flats " << flats[i]
                 << "\n";
    }
    void run() {
        if (n0) {
            assert(n0 == 3 && count == 925 && g == vector<U>({0, 0, 0, 6}) && c == 1 && d == 2);
            cerr << "exceptional case delegated to fifth.cpp\n";
            return;
        }
        assert(count <= 127);
#ifdef REVERSED
        reverse(a.begin(), a.end());
        reverse(b.begin(), b.end());
        reverse(v.begin(), v.end());
#endif
        X inc = (X(1) << count) - 1;
        top = setup(inc) - 12;
        cerr << "n=" << count << " t=" << top << "\n";
        assert(0 < top && top < 12);
        aut(top);
        check(inc, top, -2);
        print();
    }
};
// The Lean reduction supplies complete product lists after deleting
// one fixed set of twenty products from each system. Leave the
// stabilizers empty so no symmetry assumption enters this replay.
static int restricted() {
    startup();
    for (int expected : {90, 92}) {
        Search s;
        int n;
        if (!(cin >> n) || n != expected) return 2;
        Space span;
        for (int j = 0; j < n; ++j) {
            U a, b;
            if (!(cin >> a >> b) || !a || a >= 256 || !b || b >= 1024) return 2;
            s.add(a, b);
            ++s.count;
            span.add(s.v.back());
        }
        X inc = (X(1) << n) - 1;
        s.top = s.setup(inc) - 12;
        if (span.out != 20 || s.top != (n == 90 ? 7 : 8)) return 2;
        cerr << "n=" << n << " t=" << s.top << " without symmetry pruning\n";
        s.check(inc, s.top, -2);
        s.print();
    }
    cin >> ws;
    if (!cin.eof()) return 2;
    cerr << "Both reduced lists excluded.\n";
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && string(argv[1]) == "--restricted") return restricted();
    const bool emit = argc == 2 && string(argv[1]) == "--emit-products";
    if (argc != 1 && !emit) return 2;
    gl(0);
    startup();
    while (true) {
        Search S;
        if (!S.init())
            break;
        if (emit) {
            const U k = g[0] | (g[1] << 8) | (g[2] << 16) | (g[3] << 24);
            for (U i = 0; i < S.count; ++i)
                cout << k << " " << S.c << " " << S.d << " " << S.a[i] << " " << S.b[i] << "\n";
        }
        S.run();
    }
}
