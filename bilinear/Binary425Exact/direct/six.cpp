// Exhaust the six-triangle sets with directly colorable matches.
// Reuse the verified prefix generation and extension filters.
#include <unordered_map>
#include <fstream>
#define main original_main
#include "../proof/triangles.cpp"
#undef main

namespace six {
using L = uint64_t;
struct NamingFast {
    U basis[5]{}, code[5]{};
    int n=0;
    U name(U x) {
        U result=0;
        while (x) {
            int b=__builtin_ctz(x);
            if (!basis[b]) {
                basis[b]=x;
                code[b]=result^(1u<<n);
                return 1u<<n++;
            }
            x^=basis[b]; result^=code[b];
        }
        return result;
    }
};
struct FrameFast {
    NamingFast left,right;
    U name(U v) {return 32*left.name(v>>5)+right.name(v&31);}
};
using K=array<U,6>;
struct Hash {
    size_t operator()(const K& a)const{
        L h=7;
        for(U v:a)h=(h^v)*0x9e3779b97f4a7c15ULL;
        return h^(h>>29);
    }
};
unordered_map<K,int,Hash> reps;
L key[6],weight[6][3];
void canon(int n,int avail,FrameFast frame,K& cur,K& best) {
    if (!avail) {best=min(cur,best);return;}
    L top=0;
    for(int m=avail;m;m&=m-1)top=max(top,key[__builtin_ctz(m)]);
    U lo=1<<19;
    struct Pick {int i;FrameFast frame;};
    Pick options[36];
    int count=0;
    for(int m=avail;m;m&=m-1){
        int i=__builtin_ctz(m);
        if(key[i]!=top)continue;
        auto w=weight[i];auto v=chosen[i].vertex;
        for(int a=0;a<3;a++){
            if(w[a]<w[(a+1)%3]||w[a]<w[(a+2)%3])continue;
            auto f=frame; U p=f.name(v[a]);
            if((p<<9)>lo)continue;
            for(int b=0;b<3;b++)if(a!=b&&w[b]>=w[3-a-b]){
                auto g=f;U z=(p<<9)|g.name(v[b]);
                if(z>lo)continue;
                if(z<lo){lo=z;count=0;}
                options[count++]={i,g};
            }
        }
    }
    cur[n]=lo;
    if(lexicographical_compare(best.begin(),best.begin()+n+1,cur.begin(),cur.begin()+n+1))return;
    for(int j=0;j<count;j++)canon(n+1,avail^(1<<options[j].i),options[j].frame,cur,best);
}
K canonicalSix(){
    int nl[16]{},nr[32]{},pair[512]{};
    for(int i=0;i<6;i++)for(auto v:chosen[i].vertex){++nl[v>>5];++nr[v&31];++pair[v];}
    for(int i=0;i<6;i++){
        auto w=weight[i];
        for(int a=0;a<3;a++){
            U v=chosen[i].vertex[a];
            w[a]=64*pair[v]+8*nl[v>>5]+nr[v&31];
        }
        L a=w[0],b=w[1],c=w[2];
        if(a<b)swap(a,b);if(b<c)swap(b,c);if(a<b)swap(a,b);
        key[i]=(a<<20)|(b<<10)|c;
    }
    K best{},cur{};best.fill(1u<<19);
    canon(0,63,FrameFast{},cur,best);return best;
}
L nodes[15]{},colorable[15]{},colorCount[15]{},uniqueCount[15]{};
void accept(int r){
    ++nodes[r];
    int ways=Coloring{}.run(r);
    if(!ways)return;
    ++colorable[r];colorCount[r]+=ways;
    K k=canonicalSix();
    if(reps.emplace(k,r).second) {
        ++uniqueCount[r];
        cout<<r;
        for(U z:k)cout<<" "<<(z>>9)<<" "<<(z&511);
        cout<<"\n";
    }
}
void run(Seed const& seed){
    Space e;
    for(int i=0;i<4;i++){
        chosen[i]=seed[i];
        seed[i].include(e);
        omit[i]=Space{};
        for(int j=0;j<4;j++)if(i!=j)seed[j].include(omit[i]);
    }
    U val[512];
    for(int i=0;i<512;i++)val[i]=e.mod(matrix[i]);
    struct Candidate {int id; U a,b,c;};
    vector<Candidate> possible;
    for(int id=0;id<int(catalog.size());id++){
        auto&t=catalog[id];
        U a=val[t.vertex[0]],b=val[t.vertex[1]],c=val[t.vertex[2]];
        if(e.rank==12&&a&&b&&c&&a!=b&&b!=c&&c!=a&&(a^b^c))continue;
        Space h=e;t.include(h);
        if(h.rank>14)continue;
        if(h.rank>e.rank&&e.rank<12) {
            bool good=true;
            for(Space s:omit){t.include(s);if(s.rank>e.rank){good=false;break;}}
            if(!good)continue;
        }
        chosen[4]=t;
        if(independent(h,5))possible.push_back({id,a,b,c});
    }
    while(possible.size()>1){
        Candidate t=possible.back();possible.pop_back();
        chosen[4]=catalog[t.id];
        Space h=e;chosen[4].include(h);
        if(h.rank==14){
            // In the quotient by the seed, test membership in the span
            // of the fifth triangle's three matching residues.
            U span[8]={0,t.a,t.b,t.a^t.b,t.c,t.a^t.c,t.b^t.c,t.a^t.b^t.c};
            auto in=[&](U z){for(auto m:span)if(z==m)return true;return false;};
            for(auto q:possible)if(in(q.a)&&in(q.b)&&in(q.c)){
                chosen[5]=catalog[q.id];
                if(independent(h,6))accept(14);
            }
        }else{
            for(auto q:possible){
                auto&t6=catalog[q.id];Space b=h;t6.include(b);
                if(b.rank>14)continue;
                chosen[5]=t6;
                if(independent(b,6))accept(b.rank);
            }
        }
    }
}
}
int main(int argc,char**argv){
    using namespace six;
    ios::sync_with_stdio(false);
    initialize();
    if(argc>3){
        ifstream f(argv[3]);Seed s;U a,b,r;
        while(f>>a>>b){
            s[0]=Triangle(a,b);
            for(int i=1;i<4;i++){f>>a>>b;s[i]=Triangle(a,b);}
            f>>r;assert(f);seeds.push_back(s);
        }
    }else prefixes(0,Space{},Frame{});
    assert(seeds.size()==78893);
    int first=argc>1?atoi(argv[1]):0,step=argc>2?atoi(argv[2]):1;
    assert(first>=0&&step>0);
    int done=0;
    for(int j=first;j<int(seeds.size());j+=step){
        run(seeds[j]);
        if(++done%2000==0){cout.flush();cerr<<done<<" seeds, "<<reps.size()<<" distinct, "<<nodes[14]<<" rank14 visits\n";}
    }
    cerr<<"total seeds "<<done<<" representatives "<<reps.size()<<"\n";
    for(int r=0;r<=14;r++)if(nodes[r])
        cerr<<r<<" visits "<<nodes[r]<<" direct "<<colorable[r]<<" ways "<<colorCount[r]<<" distinct "<<uniqueCount[r]<<"\n";
    assert(cout.good());
}
