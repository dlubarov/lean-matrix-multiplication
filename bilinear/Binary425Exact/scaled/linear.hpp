#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using U = unsigned;
using Base = array<U, 5>;
using Transform = array<U, 16>;
struct Row {
    Base b;
    string input;
    int n;
};
vector<Transform> maps;
void gl(int k, Transform t = {}) {
    if (k == 4) {
        maps.push_back(t);
        return;
    }
    for (U v = 1; v < 16; v++) {
        if (find(t.begin(), t.begin() + (1 << k), v) != t.begin() + (1 << k))
            continue;
        for (int i = 0; i < 1 << k; i++)
            t[i + (1 << k)] = t[i] ^ v;
        gl(k + 1, t);
    }
}
U mult(U x, U y) { return y ? (x * (y & 1)) ^ mult(x << 1, y >> 1) : 0; }
Base norm(Base b) {
    int n = 0;
    Base g{};
    for (U a : b) {
        for (int i = 0; i < n; i++)
            a = min(a, a ^ g[i]);
        if (!a)
            continue;
        int j = n++;
        for (int i = 0; i < j; i++)
            g[i] = min(g[i], g[i] ^ a);
        while (j && g[j - 1] < a) {
            g[j] = g[j - 1];
            --j;
        }
        g[j] = a;
    }
    assert(n == 4 || n == 5);
    return g;
}
U trans(U x, const Transform &t) {
    return (x & 0x30000) | t[x & 15] | (t[x >> 4 & 15] << 4) | (t[x >> 8 & 15] << 8) |
           (t[x >> 12 & 15] << 12);
}
