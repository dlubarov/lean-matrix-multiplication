// Optional pilot for h=d=14. Included by triangles.cpp after defining chosen.
// Count every direct coloring of the six triangles modulo a simultaneous
// permutation of all three colors. Distinct visits can be isomorphic.
struct Coloring {
    U rows[20]{}, owner[20]{};
    int first[18]{};
    int group[18]{};
    int labels[18]{};
    int root(int i) {
        return group[i]==i ? i : group[i]=root(group[i]);
    }
    int count(int i) {
        if (i==18) return 1;
        int v=first[i];
        int allowed=7;
        if (i%3>=1) allowed &= ~labels[first[i-1]];
        if (i%3==2) allowed &= ~labels[first[i-2]];
        if (labels[v]) return (labels[v]&allowed) ? count(i+1) : 0;
        if (i<3) allowed &= 1<<i;
        int ways=0;
        while (allowed) {
            labels[v]=allowed&-allowed;
            ways+=count(i+1);
            allowed&=allowed-1;
        }
        labels[v]=0;
        return ways;
    }
    int run(int rank) {
        int r=0;
        for (int i=0;i<18;i++) {
            group[i]=i;
            U x=chosen[i/3].match[i%3], mask=1u<<i;
            while (x) {
                int p=__builtin_ctz(x);
                if (!rows[p]) { rows[p]=x; owner[p]=mask; ++r; break; }
                x^=rows[p]; mask^=owner[p];
            }
            // A dependent label and every earlier basis label in its
            // expansion must have one color in a direct sum.
            if (!x) for (U m=mask;m;m&=m-1) group[root(__builtin_ctz(m))]=root(i);
        }
        assert(r==rank);
        for (int i=0;i<18;i++) first[i]=root(i);
        for (int i=0;i<18;i+=3)
            if (first[i]==first[i+1] || first[i]==first[i+2] || first[i+1]==first[i+2])
                return 0;
        return count(0);
    }
};
uint64_t leaves[15]{}, direct[15]{}, colorings[15]{};
void pilotLeaf(int rank) {
    int ways=Coloring{}.run(rank);
    ++leaves[rank];
    direct[rank]+=ways>0;
    colorings[rank]+=ways;
}
