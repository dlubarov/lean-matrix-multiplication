// Enumerate uncolored triangles for binary <4,2,5>. C++17.
// No input or external data. Writes seven-triangle representatives on stdout.
// The two searches share a prefix of four triangles. For eight, a single
// solution is a counterexample. For seven, output every orbit, even when a
// partial solution already spans all required matching products.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <string>
#include <map>
#include <vector>
using namespace std;
using U = uint32_t;

struct Space {
    U v[20]{};
    int rank = 0;
    // A linear residue map to the complement spanned by non-pivot columns.
    U mod(U x) const {
        U left = 0;
        while (x) {
            U p = v[__builtin_ctz(x)];
            if (p) x ^= p;
            else { left |= x & -x; x &= x-1; }
        }
        return left;
    }
    bool add(U x) {
        while (x) {
            auto &p = v[__builtin_ctz(x)];
            if (!p) { p = x; ++rank; return true; }
            x ^= p;
        }
        return false;
    }
};

// A vertex packs its two nonzero factors as 32*x+u.
U matrix[512];
struct Triangle {
    U vertex[3], match[3], cross;
    Triangle(U a, U b) : vertex{a,b,a^b},
        match{matrix[a],matrix[b],matrix[a^b]},
        cross(matrix[(a&480)|(b&31)]) {}
    Triangle() = default;
    void include(Space &s) const { for (auto z : match) s.add(z); }
};
vector<Triangle> catalog;
Triangle chosen[8];

void initialize() {
    for (U a=1; a<16; ++a) for (U b=1; b<32; ++b)
        for (int j=0; j<4; ++j) if ((a>>j)&1) matrix[a*32+b] |= b<<(5*j);
    for (U a=33; a<512; ++a) if (matrix[a])
        for (U b=a+1; b<512; ++b)
            if (matrix[b] && matrix[a^b] && (a^b)>b) catalog.emplace_back(a,b);
    assert(catalog.size()==32550);
}

// Send the first independent entries to successive standard basis vectors.
// A translation table stores the entire span of those seen so far.
struct Naming {
    uint8_t val[32]{};
    int dim = 0;
    U name(U x) {
        assert(x);
        if (!val[x]) {
            int k = 1<<dim++;
            for (int i=1; i<32; ++i)
                if (val[i] && val[i]<k) val[x^i] = k^val[i];
            val[x] = k;
        }
        return val[x];
    }
};
struct Frame {
    Naming left, right;
    U name(U z) { return 32*left.name(z>>5) + right.name(z&31); }
};
using Key = array<U,7>;
// Each triangle is recorded by two vertices. At each level only the
// lexicographically smallest next pair can start a minimal sequence.
void minimize(int depth, int available, Frame const &frame, Key &cur, Key &best) {
    if (!available) { best = min(cur,best); return; }
    U least = 1u<<19;
    for (int mask=available; mask; mask&=mask-1) {
        auto &t = chosen[__builtin_ctz(mask)];
        for (int i=0; i<3; ++i) {
            Frame f=frame;
            U a=f.name(t.vertex[i]);
            if ((a<<9)>least) continue;
            for (int j=0; j<3; ++j) if (j!=i) {
                Frame g=f;
                least=min(least,(a<<9)|g.name(t.vertex[j]));
            }
        }
    }
    cur[depth]=least;
    if (lexicographical_compare(best.begin(),best.begin()+depth+1,
                                cur.begin(),cur.begin()+depth+1)) return;
    for (int mask=available; mask; mask&=mask-1) {
        int k=__builtin_ctz(mask);
        auto &t=chosen[k];
        for (int i=0; i<3; ++i) {
            Frame f=frame;
            if (f.name(t.vertex[i])!=(least>>9)) continue;
            for (int j=0; j<3; ++j) if (j!=i) {
                Frame g=f;
                if (g.name(t.vertex[j])==(least&511))
                    minimize(depth+1,available^(1<<k),g,cur,best);
            }
        }
    }
}
Key canonical(int n) {
    Key cur{},best{};
    // For arbitrarily ordered tuples, best must start at infinity, since
    // their current coordinates need not be normalized.
    best.fill(1u<<19);
    minimize(0,(1<<n)-1,Frame{},cur,best);
    return best;
}
bool independent(Space s, int count) {
    for (int i=0; i<count; ++i) if (!s.add(chosen[i].cross)) return false;
    return true;
}
using Seed = array<Triangle,4>;
vector<Seed> seeds;
int prefixCount[5]{}, histogram[14]{};
void prefixes(int n, Space const& e, Frame const& frame) {
    if (n==4) {
        seeds.push_back({chosen[0],chosen[1],chosen[2],chosen[3]});
        ++histogram[e.rank];
        return;
    }
    for (auto &t:catalog) {
        Frame f=frame;
        if (f.name(t.vertex[0])!=t.vertex[0] || f.name(t.vertex[1])!=t.vertex[1]) continue;
        Space h=e;
        t.include(h);
        chosen[n]=t;
        if (!independent(h,n+1)) continue;
        Key k{};
        for (int i=0;i<=n;++i) k[i]=(chosen[i].vertex[0]<<9)|chosen[i].vertex[1];
        if (canonical(n+1)!=k) continue;
        ++prefixCount[n+1];
        prefixes(n+1,h,f);
    }
}

map<Key,int> representatives;
uint64_t visits[9]{};
Space omit[4];
int ceiling;
#include "six.inc"
template<int N> void extend(int n, Space const& e, vector<int> const* allowed) {
    ++visits[n];
    if (n==N) {
        if constexpr (N==6) { pilotLeaf(e.rank); return; }
        if (N==8) { cerr<<"Unexpected eight-triangle witness\n"; exit(2); }
        representatives[canonical(7)]=e.rank;
        return;
    }
    constexpr int maxRank=20-N;
    const int budget=maxRank-e.rank;
    U value[512];
    if (!allowed && budget<3)
        for (int k=0;k<512;++k) value[k]=e.mod(matrix[k]);
    vector<int> next;
    auto consider=[&](int id) {
        auto &t=catalog[id];
        // On the first extension the same residue lookup is used 32,550 times.
        if (!allowed && budget<3) {
            U a=value[t.vertex[0]], b=value[t.vertex[1]], c=value[t.vertex[2]];
            if (budget==0 && (a|b|c)) return;
            if (budget==1 && ((a&&a!=(a|b|c))||(b&&b!=(a|b|c))||(c&&c!=(a|b|c)))) return;
            if (budget==2 && a && b && c && a!=b && a!=c && b!=c && (a^b^c)) return;
        }
        Space h=e;
        t.include(h);
        if (h.rank>maxRank) return;
        if (!allowed && h.rank>ceiling) {
            // A seed was chosen with maximal rank among all four-subsets.
            for (Space b:omit) { t.include(b); if (b.rank>ceiling) return; }
        }
        chosen[n]=t;
        if (independent(h,n+1)) next.push_back(id);
    };
    if (!allowed) for (int id=0; id<int(catalog.size()); ++id) consider(id);
    else for (int id:*allowed) consider(id);
    while (n+int(next.size())>=N) {
        chosen[n]=catalog[next.back()];
        next.pop_back();
        Space h=e;
        chosen[n].include(h);
        extend<N>(n+1,h,&next);
    }
}
template<int N> void search(int start=0,int stride=1) {
    fill(begin(visits),end(visits),0);
    for (int idx=start;idx<int(seeds.size());idx+=stride) {
        auto &seed=seeds[idx];
        Space e;
        for (int i=0;i<4;i++) {
            chosen[i]=seed[i];
            seed[i].include(e);
            omit[i]=Space{};
            for (int j=0;j<4;j++) if (j!=i) seed[j].include(omit[i]);
        }
        ceiling=e.rank;
        extend<N>(4,e,nullptr);
    }
    cerr<<N<<" triangles, visits from depth 4:";
    for (int j=4;j<=N;j++) cerr<<" "<<visits[j];
    cerr<<"\n";
}
int main(int argc,char **argv) {
    initialize();
    prefixes(0,Space{},Frame{});
    cerr<<"Prefix counts:";
    for (int i=1;i<=4;i++) cerr<<" "<<prefixCount[i];
    cerr<<"\nFour-subsets by rank:";
    for (int i=0;i<=12;i++) if (histogram[i]) cerr<<" "<<i<<"="<<histogram[i];
    cerr<<"\n";
    assert(seeds.size()==78893);
    if (argc!=1) {
        if (argc!=4 || string(argv[1])!="--six") return 1;
        int start=atoi(argv[2]), stride=atoi(argv[3]);
        if (start<0 || start>=int(seeds.size()) || stride<=0 || stride>int(seeds.size())) return 1;
        search<6>(start,stride);
        for (int r=0;r<=14;r++) if (leaves[r])
            cout<<"rank="<<r<<" visits="<<leaves[r]<<" direct="<<direct[r]
                <<" colorings="<<colorings[r]<<"\n";
        return 0;
    }
    search<8>();
    search<7>();
    int counts[14]={};
    for (auto const& [key,r]:representatives) {
        cout<<r;
        for (U a:key) cout<<" "<<(a>>9)<<" "<<(a&511);
        cout<<"\n";
        ++counts[r];
    }
    cerr<<"Seven-subsets by rank:";
    for (int i=0;i<=13;i++) if (counts[i]) cerr<<" "<<i<<"="<<counts[i];
    cerr<<"\n";
    assert(representatives.size()==15045 && cout.good());
    return 0;
}
