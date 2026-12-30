#pragma once
#include <cassert>
// Product coordinates, low to high: xv, xu, yv, (x+y)(u+v).
// The two input masks store x then y, u then v. Each entry of
// G(u+tv) uses five consecutive bits for a polynomial of degree <= 4.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U = uint32_t;
using X = unsigned __int128;
struct Space {
    X piv[80] = {};
    int dim = 0, out = 0;
    void add(X z) {
        while (z) {
            int j = (z >> 64) ? 127 - __builtin_clzll(z >> 64) : 63 - __builtin_clzll(z);
            if (piv[j])
                z ^= piv[j];
            else {
                piv[j] = z;
                ++dim;
                out += j < 20;
                return;
            }
        }
    }
};
U simple[16][32];
X lift(U a, U b) {
    int x = a & 15, y = a >> 4, u = b & 31, v = b >> 5;
    return simple[x][v] | (X(simple[x][u]) << 20) | (X(simple[y][v]) << 40) |
           (X(simple[x ^ y][u ^ v]) << 60);
}
U dot(U a, U b) { return __builtin_parity(a & b); }
U alpha[32][32][1024], sol[16][1 << 20];
vector<U> g;
U G(U x) {
    U v = 0;
    for (int i = 0; i < 4; i++) {
        U f = (i < 3 && ((x >> i) & 1)) ? 6 : 0;
        if (x & 8)
            f ^= g[i] & 15;
        if (x & 16)
            f ^= g[i] >> 4;
        v |= f << (5 * i);
    }
    return v;
}
void startup() {
    for (U i = 0; i < 16; i++)
        for (U j = 0; j < 32; j++)
            for (int k = 0; k < 4; k++)
                if (i >> k & 1)
                    simple[i][j] |= j << (k * 5);
    for (U a = 1; a < 256; a++)
        for (U z = 1; z < 16; z++) {
            U h = 0;
            for (int i = 0; i < 4; i++) {
                U v = 0;
                if (a >> i & 1)
                    v ^= z;
                if (a >> (i + 4) & 1)
                    v ^= z * 2;
                h |= v << (5 * i);
            }
            assert(!sol[z][h]);
            sol[z][h] = a;
        }
    for (U c = 1; c < 32; c++)
        for (U d = 1; d < 32; d++)
            if (c != d)
                for (U b = 1; b < 1024; b++)
                    alpha[c][d][b] =
                        dot(b, c) + 2 * dot(b, d) + 4 * dot(b, c << 5) + 8 * dot(b, d << 5);
}
