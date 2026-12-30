#pragma once
#include "linear.hpp"
using Perm = array<unsigned char, 128>;
X send(X f, const Perm &p) {
    X image = 0;
    for (X m = f; m; m &= m - 1)
        image |= X(1) << p[lowx(m)];
    return image;
}
struct Aut : Catalog {
    vector<Perm> autom;
    vector<int> stab[12];
    void aut(int top) {
        int index[1 << 18];
        fill_n(index, 1 << 18, -1);
        int pos[1024];
        fill_n(pos, 1024, -1);
        for (int j = 0; j < count; j++) {
            assert(pos[b[j]] == -1);
            pos[b[j]] = j;
        }
        Base basis{};
        for (int i = 0; i < 5; i++) {
            U z = 1 << i;
            U col = G(z);
            for (int l = 0; l < 4; l++)
                for (int t = 0; t < 4; t++)
                    if (col >> (5 * l + t) & 1)
                        basis[i] |= 1 << (4 * t + l);
            basis[i] |= (dot(c, z) + 2 * dot(d, z)) << 16;
        }
        for (U z = 0; z < 32; z++) {
            U q = 0;
            for (int j = 0; j < 5; j++)
                if (z >> j & 1)
                    q ^= basis[j];
            assert(index[q] == -1);
            index[q] = z;
        }
        for (U h = 1; h <= 3; h++)
            for (U k = 1; k <= 3; k++)
                if (h != k) {
                    U H[] = {mult(h, mult(h, h)), mult(k, mult(h, h)), mult(h, mult(k, k)),
                             mult(k, mult(k, k))};
                    Base w{};
                    for (int j = 0; j < 5; j++) {
                        int col = basis[j];
                        for (int t = 0; t < 4; t++)
                            for (int e = 0; e < 4; e++)
                                if (H[t] >> e & 1)
                                    w[j] ^= (col >> (4 * t) & 15) << (4 * e);
                        w[j] ^= (h * (col >> 16 & 1) ^ k * (col >> 17 & 1)) << 16;
                    }
                    for (auto const &t : maps) {
                        U R[32]{};
                        bool ok = true;
                        for (int j = 0; j < 5; j++) {
                            int u = index[trans(w[j], t)];
                            if (u < 0) {
                                ok = false;
                                break;
                            }
                            for (int s = 0; s < (1 << j); s++)
                                R[s + (1 << j)] = R[s] ^ u;
                        }
                        if (!ok)
                            continue;
                        Perm p{};
                        X im = 0;
                        for (int i = 0; i < count; i++) {
                            U x = a[i] & 15, y = a[i] >> 4, u = b[i] & 31, v = b[i] >> 5;
                            auto mix = [&](U x, U y, int bit) {
                                return ((h >> bit & 1) * x) ^ ((k >> bit & 1) * y);
                            };
                            int j = pos[R[mix(u, v, 0)] | (R[mix(u, v, 1)] << 5)];
                            assert(j >= 0 && a[j] == (t[mix(x, y, 0)] | (t[mix(x, y, 1)] << 4)));
                            p[i] = j;
                            im |= X(1) << j;
                        }
                        assert(weight(im) == count);
                        stab[top].push_back(autom.size());
                        autom.push_back(p);
                    }
                }
        cerr << "aut " << autom.size() << "\n";
    }
    bool least(X f, int t) {
        if (stab[t].size() < 2) {
            stab[t - 1].clear();
            return true;
        }
        auto &s = stab[t - 1];
        s.clear();
        for (int j : stab[t]) {
            X v = send(f, autom[j]);
            if (v < f)
                return false;
            if (v == f)
                s.push_back(j);
        }
        return true;
    }
};
