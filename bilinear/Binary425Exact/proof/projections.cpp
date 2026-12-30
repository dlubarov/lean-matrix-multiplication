// Test the cases h=13 and d=13 or d=14. See README.md.
// Input from triangles.cpp. Every sum, projection and rank is over F2.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;
using L=uint64_t;
template<typename T,int D> struct Basis {
    T piv[D]{};
    int rank=0;
    bool contains(T x) const {
        while (x) {
            T b=piv[__builtin_ctzll(x)];
            if (!b) return false;
            x^=b;
        }
        return true;
    }
    bool add(T x) {
        while (x) {
            auto &b=piv[__builtin_ctzll(x)];
            if (!b) { b=x; ++rank; return true; }
            x^=b;
        }
        return false;
    }
};
using Space=Basis<U,20>;
using Lift=Basis<L,34>;
using Equations=Basis<U,14>;
U matrix[512];
vector<U> points;
U cross(U a,U b) { return matrix[(a&480)|(b&31)]; }

// If z is a nonzero rank-one matrix return its unique packed factors.
U factor(U z) {
    if (!z) return 0;
    U y=(z>>(5*(__builtin_ctz(z)/5)))&31;
    U x=0;
    for (int i=0;i<4;i++) {
        U row=(z>>(5*i))&31;
        if (row && row!=y) return 0;
        if (row) x|=32u<<i;
    }
    return x|y;
}
void initialize() {
    for (U a=1;a<16;a++) for (U b=1;b<32;b++) {
        U k=32*a+b;
        for (int i=0;i<4;i++) if ((a>>i)&1) matrix[k]|=b<<(5*i);
        assert(factor(matrix[k])==k);
        points.push_back(k);
    }
}

struct Color {
    Space space;
    U generator[14]{};
    void add(U z) {
        if (space.add(z)) generator[space.rank-1]=z;
    }
};
using Colors=array<Color,3>;
using Tri=array<U,3>;
array<Tri,7> core;
struct Simple { U vertex,word; };
struct Product { U m,word; };
array<vector<Simple>,3> simple;
vector<Product> mixed;
int target;
L inputs,orientations,extensions,completions,eligible,formsTested,planesTested,finalTests;
int maxFinalRank;

// Enumerate all products whose three projections lie in the given spaces.
// One nonzero projection is stored in simple, two or three in mixed.
void products(Colors const& colors, U (&mask)[3], Equations& eq) {
    U coreWord[7]={};
    int shift=0;
    for (int i=0;i<3;i++) {
        auto &a=colors[i];
        int r=a.space.rank;
        // For each color, 7+s <= 4s, since seven cross classes are
        // independent, so s >= 3. The largest color is at most 8.
        assert(r>=3 && r<=8);
        U values[256]={};
        mask[i]=((1u<<r)-1)<<shift;
        simple[i].clear();
        for (U j=1;j<(1u<<r);j++) {
            values[j]=values[j&(j-1)]^a.generator[__builtin_ctz(j)];
            U v=factor(values[j]);
            if (!v) continue;
            U w=j<<shift;
            simple[i].push_back({v,w});
            for (int k=0;k<7;k++) if (v==core[k][i]) coreWord[k]|=w;
        }
        shift+=r;
    }
    assert(shift==target);
    for (U w:coreWord) {
        for (U m:mask) assert(m&w);
        eq.add(w);
    }
    mixed.clear();
    for (int i=0;i<3;i++)
        for (auto a:simple[(i+1)%3]) for (auto b:simple[(i+2)%3]) {
            U w=a.word|b.word;
            // Missing component i, remaining labels in cyclic order.
            // Same left factor gives x=0, y=0 or x=y respectively.
            if ((a.vertex>>5)==(b.vertex>>5)) {
                U first[]={0,matrix[a.vertex]^matrix[b.vertex],matrix[b.vertex]};
                mixed.push_back({first[i],w});
            }
            // Same right factor gives u=0, v=0 or u=v.
            if ((a.vertex&31)==(b.vertex&31)) {
                U first[]={matrix[a.vertex]^matrix[b.vertex],0,matrix[a.vertex]};
                mixed.push_back({first[i],w});
            }
        }
    for (auto a:simple[0]) for (auto b:simple[1]) for (auto c:simple[2])
        if ((a.vertex^b.vertex)==c.vertex)
            mixed.push_back({cross(a.vertex,b.vertex),a.word|b.word|c.word});
    assert(mixed.size()>=7);
}

// Test the rank of the products left by one or two equations.
// In a single projection the two lifts span (z,0) and (0,word).
int rankOfLifts(U f,U g,int count) {
    auto allowed=[=](U w) {return !__builtin_parity(w&f) && !__builtin_parity(w&g);};
    Lift span;
    for (auto &color:simple) for (auto a:color) if (allowed(a.word)) {
        span.add(matrix[a.vertex]);
        span.add(L(a.word)<<20);
    }
    if (span.rank+count<32) return -1;
    for (auto a:mixed) if (allowed(a.word)) span.add((L(a.word)<<20)|a.m);
    return span.rank;
}
void check(int rank,U f,U g,Colors const& colors) {
    if (rank<0) return;
    ++finalTests;
    maxFinalRank=max(maxFinalRank,rank);
    if (rank>=32) {
        cerr<<"Candidate "<<f<<" "<<g<<"\n";
        for (auto &a:colors) {
            for (int j=0;j<a.space.rank;j++) cerr<<a.generator[j]<<" ";
            cerr<<"\n";
        }
        exit(2);
    }
}

void test(Colors const& colors) {
    ++completions;
    U masks[3];
    Equations eq;
    products(colors,masks,eq);
    // In total the kernels on pure colors have dimension <= 11.
    if (mixed.size()<10) return;
    ++eligible;

    // Enumerate the annihilator of the seven oriented core words.
    U forms[1<<14];
    forms[0]=0;
    int size=1;
    for (int i=0;i<target;i++) if (!eq.piv[i]) {
        U f=1u<<i;
        for (int j=target-1;j>=0;j--)
            if (__builtin_parity(eq.piv[j]&f)) f|=1u<<j;
        for (int k=0;k<size;k++) forms[k+size]=forms[k]^f;
        size*=2;
    }
    int pass[1<<14],npass=0;
    bool good[1<<14];
    good[0]=false;
    for (int k=1;k<size;k++) {
        U f=forms[k];
        good[k]=false;
        int active=0;
        for (U m:masks) active+=bool(m&f);
        if (active<2) continue; // projection onto each color is surjective
        ++formsTested;
        int count=0;
        for (auto a:mixed) count+=!__builtin_parity(f&a.word);
        if (count<10 || count+2*(target-active)<32) continue;
        int rank=rankOfLifts(f,0,count);
        if (target==13) check(rank,f,0,colors);
        else if (rank>=32) { good[k]=true; pass[npass++]=k; }
    }
    if (target==13 || npass<3) return;
    // Any annihilator plane has three distinct nonzero elements. Each
    // one must pass, and we test the plane using its two smallest indices.
    for (int a=0;a<npass;a++) for (int b=a+1;b<npass;b++) {
        int i=pass[a],j=pass[b];
        if ((i^j)<j || !good[i^j]) continue;
        ++planesTested;
        U f=forms[i],g=forms[j];
        int count=0;
        for (auto t:mixed) count+=!__builtin_parity(f&t.word)&&!__builtin_parity(g&t.word);
        if (count>=10) check(rankOfLifts(f,g,count),f,g,colors);
    }
}

// Grow the combined span to dimension 13 by simple products in any color.
// The seven cross classes have to remain independent modulo it.
void complete(Colors const& colors,Space const& joint,Space const& withCross,int start,int d) {
    if (withCross.rank==20) {
        ++extensions;
        assert(joint.rank==13);
        if (d==target) { test(colors); return; }
        // One additional label dependent in the combined space, but
        // independent in its color, covers the only other possibility.
        assert(target==14 && d==13);
        for (U v:points) if (joint.contains(matrix[v]))
            for (int i=0;i<3;i++) if (!colors[i].space.contains(matrix[v])) {
                Colors c=colors;
                c[i].add(matrix[v]);
                test(c);
            }
        return;
    }
    for (int k=start;k<int(points.size());k++) {
        U z=matrix[points[k]];
        Space h=withCross;
        if (!h.add(z)) continue;
        Space e=joint;
        e.add(z);
        for (int i=0;i<3;i++) {
            Colors c=colors;
            c[i].add(z);
            complete(c,e,h,k+1,d+1);
        }
    }
}

Space initial,extended;
void orient(int j,Colors const& colors,int d) {
    if (j==7) { ++orientations; complete(colors,initial,extended,0,d); return; }
    Tri t=core[j];
    sort(t.begin(),t.end());
    do {
        core[j]=t;
        Colors c=colors;
        int next=0;
        for (int i=0;i<3;i++) {
            c[i].add(matrix[t[i]]);
            next+=c[i].space.rank;
        }
        if (next+(13-initial.rank)<=target) orient(j+1,c,next);
        if (j==0) break; // simultaneous GL2 action realizes all permutations
    } while (next_permutation(t.begin(),t.end()));
}
int main(int argc,char**argv) {
    initialize();
    assert(argc==2);
    target=atoi(argv[1]);
    assert(target==13 || target==14);
    int r;
    while (cin>>r) {
        initial=Space{}; extended=Space{};
        for (Tri &t:core) {
            cin>>t[0]>>t[1]; t[2]=t[0]^t[1];
            for (U v:t) {
                assert(v<512 && matrix[v]);
                initial.add(matrix[v]); extended.add(matrix[v]);
            }
            extended.add(cross(t[0],t[1]));
        }
        assert(cin && initial.rank==r && extended.rank==r+7);
        ++inputs;
        orient(0,Colors{},0);
    }
    cout<<"d="<<target<<" inputs="<<inputs<<" orientations="<<orientations
        <<" extensions="<<extensions<<" completions="<<completions
        <<" eligible="<<eligible<<" single_forms="<<formsTested
        <<" planes="<<planesTested<<" final_rank_tests="<<finalTests
        <<" maximum_tested="<<maxFinalRank<<"\n";
    assert(inputs==15045);
}
