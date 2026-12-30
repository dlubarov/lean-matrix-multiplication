#include "linear.hpp"
// Compare the image of the combined map B -> X^4 + F_2^2.
// Four coefficient vectors describe G, the last two bits give c,d.
int main() {
    unsigned reps = 0;
    gl(0);
    assert(maps.size() == 20160);
    map<Base, int> index;
    vector<Row> rows;
    string line;
    while (getline(cin, line)) {
        istringstream h(line);
        int k;
        U r[4], c, d;
        int n;
        h >> k >> r[0] >> r[1] >> r[2] >> r[3] >> c >> d >> n;
        assert(h);
        Base b{};
        for (int j = 0; j < 5; j++) {
            for (int i = 0; i < 4; i++) {
                int f = j < 3 ? (i == j ? 6 : 0) : (r[i] >> (4 * (j - 3))) & 15;
                for (int w = 0; w < 4; w++)
                    b[j] |= ((f >> w) & 1) << (4 * w + i);
            }
            b[j] |= ((c >> j & 1) + 2 * (d >> j & 1)) << 16;
        }
        if (index.emplace(norm(b), rows.size()).second)
            rows.push_back({b, line, n});
    }
    cerr << "distinct " << rows.size() << "\n";
    vector<int> seen(rows.size());
    for (int i = 0; i < int(rows.size()); i++)
        if (!seen[i]) {
            vector<int> family;
            int aut = 0;
            for (U a = 1; a <= 3; ++a)
                for (U b = 1; b <= 3; ++b)
                    if (a != b) {
                        U H[] = {mult(a, mult(a, a)), mult(b, mult(a, a)), mult(a, mult(b, b)),
                                 mult(b, mult(b, b))};
                        Base w{};
                        for (int j = 0; j < 5; j++) {
                            int col = rows[i].b[j];
                            for (int t = 0; t < 4; t++)
                                for (int e = 0; e < 4; e++)
                                    if (H[t] >> e & 1)
                                        w[j] ^= (col >> (4 * t) & 15) << (4 * e);
                            w[j] ^= (a * (col >> 16 & 1) ^ b * (col >> 17 & 1)) << 16;
                        }
                        for (auto const &t : maps) {
                            Base dst;
                            for (int j = 0; j < 5; j++)
                                dst[j] = trans(w[j], t);
                            auto it = index.find(norm(dst));
                            if (it == index.end())
                                continue;
                            int j = it->second;
                            assert(rows[j].n == rows[i].n);
                            if (i == j)
                                ++aut;
                            if (!seen[j]) {
                                seen[j] = i + 1;
                                family.push_back(j);
                            } else
                                assert(seen[j] == i + 1);
                        }
                    }
            assert(aut && seen[i]);
            ++reps;
            cout << rows[i].input << "\n";
        }
    cerr << "representatives " << reps << "\n";
}
