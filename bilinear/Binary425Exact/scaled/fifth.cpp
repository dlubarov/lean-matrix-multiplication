#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <map>
#include <vector>
using namespace std;
using U = unsigned;
using L = uint64_t;
int low(L x) { return __builtin_ctzll(x); }
int wt(L x) { return __builtin_popcountll(x); }
template <class T, int n> struct Basis {
    T piv[n]{};
    int rank = 0;
    T reduce(T v) const {
        while (v && piv[low(v)])
            v ^= piv[low(v)];
        return v;
    }
    void add(T x) {
        T v = reduce(x);
        if (v)
            piv[low(v)] = v, ++rank;
    }
};
struct P {
    U a, b;
    L w, m;
}; // first 4 columns, 8+8 input bits
U outer(U x, U v) {
    U r = 0;
    for (int i = 0; i < 4; i++)
        if (x >> i & 1)
            r |= v << (4 * i);
    return r;
}
vector<P> pts;
const L all = (L(1) << 40) - 1;
struct Map {
    L p[40];
    L image(L x) const {
        L r = 0;
        for (; x; x &= x - 1)
            r |= p[low(x)];
        return r;
    }
};
vector<Map> group;
void gl(int k, array<U, 16> T, const int (&where)[256][256]) {
    if (k < 4) {
        for (int u = 1; u < 16; u++) {
            if (find(T.begin(), T.begin() + (1 << k), u) != T.begin() + (1 << k))
                continue;
            for (int j = 0; j < (1 << k); j++)
                T[j + (1 << k)] = T[j] ^ u;
            gl(k + 1, T, where);
        }
        return;
    }
    for (int h = 1; h <= 3; h++)
        for (int l = 1; l <= 3; l++)
            if (h != l) {
                auto send = [&](int a) {
                    U x = a % 16, y = a / 16;
                    auto r = [&](int c) { return T[((c & 1) * x) ^ ((c >> 1) * y)]; };
                    return r(h) + 16 * r(l);
                };
                Map m;
                bool ok = true;
                for (int i = 0; i < 40; i++) {
                    int j = where[send(pts[i].a)][send(pts[i].b)] - 1;
                    if (j < 0) {
                        ok = false;
                        break;
                    }
                    m.p[i] = L(1) << j;
                }
                if (ok)
                    group.push_back(m);
            }
}
U extra(U a, U z) {
    U x = a & 15, y = a >> 4, u = z & 1, v = z >> 1;
    return (x * v) | (x * u << 4) | (y * v << 8) | ((x ^ y) * (u ^ v) << 12);
}
struct Kernel {
    U k, l;
    Basis<U, 16> raw;
    // quotient coordinates of new defects reduced in all pivot positions
    U reduce(U z) const {
        if (k && (z >> low(k) & 1))
            z ^= k;
        if (l && (z >> low(l) & 1))
            z ^= l;
        return z;
    }
};
vector<Kernel> K[3][5];
void addK(int d, U k, U l) {
    if (l && low(k) == low(l))
        l ^= k;
    if (l && low(k) > low(l))
        swap(k, l);
    Kernel t{k, l, {}};
    for (int a = 1; a < 256; a++)
        for (int z = 1; z <= 3; z++) {
            U v = extra(a, z);
            if (!t.reduce(v >> 4))
                t.raw.add(v);
        }
    int s = t.raw.rank;
    assert(s <= 2 * d);
    if ((d == 0) || (d == 1) || (s >= 3))
        K[d][s].push_back(t);
}
void init() {
    int where[256][256]{};
    for (U a = 1; a < 256; a++)
        for (U b = 1; b < 256; b++) {
            U x = a % 16, y = a / 16, u = b % 16, v = b / 16;
            U l = (u & 3) + 4 * (v & 3);
            auto mul = [](U z, U m) { return (m & 1 ? z : 0) ^ (m & 2 ? z * 2 : 0); };
            bool ok = true;
            for (int i = 0; i < 4; i++)
                if (mul(l, (x >> i & 1) + 2 * (y >> i & 1)) !=
                    mul(6, (u >> i & 1) + 2 * (v >> i & 1))) {
                    ok = false;
                    break;
                }
            if (ok) {
                L p = outer(x, u), q = outer(y, v), r = outer(x ^ y, u ^ v);
                L w = p | (q << 16) | (r << 32);
                L m = outer(x, v) | (w << 16);
                pts.push_back({a, b, w, m});
                where[a][b] = pts.size();
            }
        }
    assert(pts.size() == 40);
#ifdef REVERSED
    reverse(pts.begin(), pts.end());
    for (int j = 0; j < 40; j++)
        where[pts[j].a][pts[j].b] = j + 1;
#endif
    gl(0, {}, where);
    cerr << "group " << group.size() << "\n";
    addK(0, 0, 0);
    for (int k = 1; k < 4096; k++)
        addK(1, k, 0);
    bool used[4096]{};
    int multiplicity[4096]{};
    for (int a = 1; a < 256; a++)
        for (int z = 1; z <= 3; z++) {
            U d = extra(a, z) >> 4;
            used[d] = true;
            ++multiplicity[d];
            assert(d && multiplicity[d] <= 2);
        }
    // If a two-space gives at least three lifts, at least two of its
    // nonzero words occur. Enumerate the three least-ordered labels once.
    for (int i = 1; i < 4096; i++)
        for (int j = i + 1; j < 4096; j++)
            if ((i ^ j) > j && used[i] + used[j] + used[i ^ j] >= 2)
                addK(2, i, j);
    for (int d = 0; d < 3; d++)
        for (int k = 0; k <= 4; k++)
            if (!K[d][k].empty())
                cerr << d << " " << k << " " << K[d][k].size() << "\n";
}
struct Deps {
    L p[64]{}, coeff[64]{};
    vector<U> rel;
    int rank = 0;
    void add(L x, U i) {
        L y = 1u << i;
        while (x) {
            int j = low(x);
            if (!p[j]) {
                p[j] = x;
                coeff[j] = y;
                ++rank;
                return;
            }
            x ^= p[j];
            y ^= coeff[j];
        }
        rel.push_back(U(y));
    }
};
L projections[3]{}, trials[3]{}, possible[3]{}, subsets[3]{}, ns[3]{};
int n, dim, lifts;
U idx[32];
void complete(const Kernel &k, const Deps &D, const Deps &A) {
    ++trials[dim];
    // Columns of the equations indexed by fifth components of each term.
    Basis<L, 64> system;
    U ex[64];
    for (int i = 0; i < n; i++)
        for (int j = 0; j < 2; j++)
            ex[2 * i + j] = extra(pts[idx[i]].a, 1 << j);
    L polys[12]{};
    for (int i = 0; i < 2 * n; i++)
        for (U z = k.reduce(ex[i] >> 4); z; z &= z - 1)
            polys[low(z)] |= L(1) << i;
    for (U dep : D.rel) {
        L active = 0;
        for (U d = dep; d; d &= d - 1)
            active |= L(3) << (2 * low(d));
        for (L m : polys)
            system.add(m & active);
    }
    Basis<U, 16> B = k.raw;
    vector<L> solutions;
    for (int j = 2 * n - 1; j >= 0; j--)
        if (!system.piv[j]) {
            L w = L(1) << j;
            for (int i = j - 1; i >= 0; i--)
                if (__builtin_parityll(system.piv[i] & w))
                    w |= L(1) << i;
            solutions.push_back(w);
            for (U rel : A.rel) {
                U z = 0;
                for (U m = rel; m; m &= m - 1) {
                    int r = low(m) * 2;
                    if (w >> r & 1)
                        z ^= ex[r];
                    if (w >> (r + 1) & 1)
                        z ^= ex[r + 1];
                }
                B.add(z);
            }
        }
    assert(B.rank <= 4 + dim);
    if (B.rank == 4 + dim) {
        ++possible[dim];
        assert(A.rel.size() <= 6);
        // enumerate distinct contributions to projected product dependencies
        struct Values {
            U a[6]{};
            L word = 0;
        };
        vector<Values> vals(1);
        Basis<L, 64> image;
        for (L w : solutions) {
            Values z;
            int t = 0;
            L compressed = 0;
            z.word = w;
            for (U rel : A.rel) {
                U e = 0;
                for (U m = rel; m; m &= m - 1) {
                    int r = low(m) * 2;
                    if (w >> r & 1)
                        e ^= ex[r];
                    if (w >> (r + 1) & 1)
                        e ^= ex[r + 1];
                }
                z.a[t++] = e;
                U label = e & 15;
                if (k.k && ((e >> 4) >> low(k.k) & 1)) {
                    label |= 16;
                    e ^= k.k << 4;
                }
                if (k.l && ((e >> 4) >> low(k.l) & 1)) {
                    label |= 32;
                    e ^= k.l << 4;
                }
                assert(!(e >> 4));
                compressed = compressed * 64 + label;
            }
            int old = image.rank;
            image.add(compressed);
            if (image.rank == old)
                continue;
            int size = vals.size();
            for (int i = 0; i < size; i++) {
                Values y = vals[i];
                y.word ^= z.word;
                Basis<U, 16> all = k.raw;
                for (int j = 0; j < t; j++) {
                    y.a[j] ^= z.a[j];
                    all.add(y.a[j]);
                }
                if (all.rank == 4 + dim) {
                    cerr << "SUCCESS " << dim << " " << lifts << " " << system.rank << " K " << k.k
                         << " " << k.l << "\n";
                    for (int h = 0; h < n; h++)
                        cerr << pts[idx[h]].a << " " << pts[idx[h]].b << " "
                             << (y.word >> (2 * h) & 3) << "\n";
                    exit(2);
                }
                vals.push_back(y);
            }
        }
    }
}
void test(L subset) {
    ++subsets[dim];
    Deps D, A;
    int i = 0;
    for (L m = subset; m; m &= m - 1) {
        auto p = pts[idx[i] = low(m)];
        D.add(p.w, i);
        A.add(p.m, i);
        ++i;
    }
    if (D.rank != 12 - dim || A.rank != 28 - dim)
        return;
    ++projections[dim];
    for (auto &k : K[dim][lifts])
        complete(k, D, A);
}
bool least(L z, const vector<int> &stab) {
    for (int j : stab) {
        L y = group[j].image(z);
        if ((y ^ z) && ((y ^ z) & -(y ^ z) & y))
            return false;
    }
    return true;
}
void omit(int m, L inc, L excl, L choices, const vector<int> &stab) {
    if (!m) {
        test(inc ^ excl);
        return;
    }
    while (wt(choices) >= m) {
        L k = choices & -choices;
        choices ^= k;
        if (least(excl | k, stab))
            omit(m - 1, inc, excl | k, choices, stab);
    }
}
void process(L inc, int d) {
    vector<int> stab;
    for (int j = 0; j < int(group.size()); j++) {
        L y = group[j].image(inc);
        if (y < inc)
            return;
        if (y == inc)
            stab.push_back(j);
    }
    ++ns[d];
    cerr << "start " << d << " count " << wt(inc) << " stabilizer " << stab.size() << "\n";
    dim = d;
    for (lifts = 0; lifts <= 2 * d; lifts++)
        if (!K[d][lifts].empty()) {
            n = 32 - lifts;
            if (wt(inc) >= n)
                omit(wt(inc) - n, inc, 0, inc, stab);
        }
}
// Expand the projected products and the pure fifth-column products
// to the same pair of masks as the general search.
void emitProducts() {
    for (auto p : pts)
        for (U extra = 0; extra < 4; ++extra) {
            U u = (p.b & 15) | ((extra & 1) << 4);
            U v = (p.b >> 4) | ((extra >> 1) << 4);
            cout << p.a << " " << (u | (v << 5)) << "\n";
        }
    for (U a = 1; a < 256; ++a)
        for (U b : {16u, 512u, 528u})
            cout << a << " " << b << "\n";
}

int main(int argc, char **argv) {
    const bool emit = argc == 2 && string(argv[1]) == "--emit-products";
    if (argc != 1 && !emit) return 2;
    init();
    if (emit) emitProducts();
    // All possible projected spaces of dimension >=10 respecting Delta.
    Basis<L, 64> A;
    L f[12]{};
    for (int i = 0; i < 40; i++) {
        L u = pts[i].w;
        while (u) {
            int k = low(u);
            if (!A.piv[k]) {
                A.add(u);
                break;
            }
            u ^= A.piv[k];
        }
    }
    assert(A.rank == 12);
    int r = 0;
    for (int j = 0; j < 64; j++)
        if (A.piv[j]) {
            for (int i = 0; i < 40; i++)
                if (pts[i].w >> j & 1)
                    f[r] |= L(1) << i;
            ++r;
        }
    vector<L> eq;
    for (int i = 1; i < 4096; i++) {
        L z = all;
        for (U w = i; w; w &= w - 1)
            z ^= f[low(w)];
        Basis<L, 64> x, y;
        for (L m = z; m; m &= m - 1)
            x.add(pts[low(m)].w), y.add(pts[low(m)].m);
        if (y.rank - x.rank == 16) {
            assert(x.rank >= 10);
            eq.push_back(z);
        }
    }
    cerr << "eq " << eq.size() << "\n";
    int planes = 0;
    for (auto i : eq)
        for (auto j : eq)
            if (i < j && j < (all ^ i ^ j)) {
                L z = i & j;
                Basis<L, 64> x, y;
                for (L m = z; m; m &= m - 1)
                    x.add(pts[low(m)].w), y.add(pts[low(m)].m);
                if (y.rank - x.rank == 16) {
                    assert(x.rank == 10);
                    ++planes;
                    // Any smaller successful projection would survive three
                    // independent equations, each individually on the above list.
                    for (auto k : eq)
                        if (k != i && k != j && k != (all ^ i ^ j)) {
                            Basis<L, 64> a, b;
                            for (L m = z & k; m; m &= m - 1)
                                a.add(pts[low(m)].w), b.add(pts[low(m)].m);
                            assert(b.rank - a.rank < 16);
                        }
                    process(z, 2);
                }
            }
    cerr << "planes " << planes << " triples 0\n";
    for (auto i : eq)
        process(i, 1);
    process(all, 0);
    for (int i = 0; i <= 2; i++)
        cerr << i << " reps " << ns[i] << " tests " << subsets[i] << " pass " << projections[i]
             << " extensions " << trials[i] << " nontrivial " << possible[i] << "\n";
}
