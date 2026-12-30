// Complete a seven-triangle core to joint dimension 13 and total
// projection dimension 15. The 15 coordinates, concatenated in order of
// insertion, need not have the same images in E at distinct positions.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <cstdint>
#include <cassert>
#include "../direct/space.hpp"
#include "../direct/tail.hpp"
namespace overlap {
using namespace std;
using test14::U;
using test14::L;
using test14::Full;
using test14::product;
using test14::cross;
using test14::low;
using test14::bit;
struct Point{
    U v,w;
};
struct Color{
    U mask=0;
    vector<Point> pts;
};
struct Core{
    int r;
    U vertex[7][3],coord[512]{};
    Full joint;
    bool read(){
        if(!(cin>>r))return false;
        joint=Full{};assert(r>=11&&r<=13);
        for(auto &a:vertex){
            cin>>a[0]>>a[1];a[2]=a[0]^a[1];
            for(U v:a){
                assert(v<512&&product[v]);
                joint.encode(product[v],true);
            }
        }
        assert(cin&&joint.rank==r);
        for(auto &a:vertex)joint.encode(cross(a[0],a[1]),true);
        assert(joint.rank==r+7);
        for(int v=33;v<512;v++)if(product[v])coord[v]=joint.encode(product[v],true);
        assert(joint.rank==20);
        return true;
    }
};
struct Group{
    U center=0;
    vector<Point> pts;
};
struct Target{
    Color C[3];
    U gen[15]{};
    U words[7]{};
};
struct State{
    Full C[3];
    U mask[3]{};
    U gen[15]{};
    U words[7]{};
    int n=0;
    U add(int i,U v){
        int r=C[i].rank;
        U w=C[i].encode(product[v],true);
        if(C[i].rank!=r){
            if(n>=15){++n;return 0;}
            gen[n]=product[v];mask[i]|=1u<<n;
            ++n;
        }
        return w;
    }
    U embed(int i,U w)const{
        U m=mask[i],res=0;
        while(w){
            if(w&1)res|=m&-m;
            w>>=1;m&=m-1;
        }
        return res;
    }
};
template<class Visitor> struct Enumeration{
    Visitor visitor;
    Core core;
    vector<State> orientations;
    struct ESpace{
        vector<U> points;
        U tag[512]{};
    };
    vector<ESpace> spaces;
    // Uncolored E extensions. Greedy bases modulo the core collapse
    // choices in the same coset and third choices in a two-space.
    void extend(){
        spaces.clear();
        vector<U> inside;
        vector<U> cls[4]; // nonzero quotient vectors have indices 1..3
        vector<U> by[512];
        U first[512]{};
        int r=core.r;
        for(U v=33;v<512;v++)if(product[v]){
            U z=core.coord[v]>>r;
            if(!z){inside.push_back(v);continue;}
            if(z<128)continue;
            if(!first[z]){first[z]=v;cls[z>>7].push_back(z);}
            by[z].push_back(v);
        }
        auto add=[&](U a,U b){
            ESpace e;e.points=inside;
            for(U u:{a,b,b ? a^b : 0u})if(u){
                for(U v:by[u]){
                    e.points.push_back(v);
                    e.tag[v]=u>>7;
                }
            }
            spaces.push_back(std::move(e));
        };
        if(r==13)add(0,0);
        if(r==12)for(U a:cls[1])add(a,0);
        if(r==11)for(int i=1;i<=2;i++)for(int j=i+1;j<=3;j++)
            for(U a:cls[i])for(U b:cls[j])if(!(first[a^b]&&(i^j)<j))add(a,b);
    }
    void orient(int depth,State s){
        if(depth==7){orientations.push_back(s);return;}
        array<int,3> order{0,1,2};
        do{
            State t=s;
            for(int i=0;i<3;i++)t.add(i,core.vertex[depth][order[i]]);
            if(t.n+13-core.r<=15){
                for(int i=0;i<3;i++){
                    int before=t.C[i].rank;
                    U x=t.C[i].encode(product[core.vertex[depth][order[i]]]);
                    assert(x&&t.C[i].rank==before);
                    t.words[depth]|=t.embed(i,x);
                }
                orient(depth+1,t);
            }
            if(depth==0)break;
        }while(next_permutation(order.begin(),order.end()));
    }
    // Quotient coordinates for the three colors permit constant-time
    // recognition of every additional simple point in an extended color.
    U sig[3][512]{},offset[3][512]{};

    Group groups[3][466];
    int count[3]{};
    int active[3][466]{};
    struct Option{int c;U sig,tag;Group *g;};
    Option options[3*465];
    int nopt;
    Target T;
    struct Piece{Group *g;U offset;};
    Piece saved[3][16];
    U keys[3][16]{},labels[3][16]{};
    int size[3]{};
    int remaining;
    L calls=0,spacesTotal=0,orients=0,processed=0,byGap[5]{};
    void prepare(State st){
        for(int i=0;i<3;i++){
            int d=st.C[i].rank;
            assert(d>=3);
            for(auto &a:core.vertex)for(U v:a)st.C[i].encode(product[v],true);
            assert(st.C[i].rank==core.r);
            auto encode=[&](U v){
                U w=st.C[i].encode(product[v],true);
                // The quotient may have up to 17 coordinates when ranging
                // across all E. Use a dense local map of signatures below.
                sig[i][v]=w>>d;offset[i][v]=st.embed(i,w&((1u<<d)-1));
            };
            if(core.r==13){for(auto v:spaces[0].points)encode(v);}
            else for(U v=33;v<512;v++)if(product[v])encode(v);
            T.C[i].mask=st.mask[i];
        }
        copy(st.gen,st.gen+st.n,T.gen);copy(st.words,st.words+7,T.words);
        remaining=15-st.n;
        visitor.prepare(T);
    }
    int ids[3][1<<17]{};
    void build(const ESpace&e){
        ++calls;nopt=0;
        for(int i=0;i<3;i++){
            auto &c=T.C[i];c.pts.clear();
            for(int j=1;j<=count[i];j++)ids[i][active[i][j]]=0;
            count[i]=0;size[i]=1;
            for(U v:e.points){
                U k=sig[i][v];
                if(!k){c.pts.push_back({v,offset[i][v]});continue;}
                if(!remaining)continue;
                int &j=ids[i][k];
                if(!j){
                    j=++count[i];active[i][j]=k;
                    auto &a=groups[i][j];a.pts.clear();a.center=offset[i][v];
                    options[nopt++]={i,k,e.tag[v],&a};
                }
                auto &a=groups[i][j];
                a.pts.push_back({v,offset[i][v]^a.center});
            }
        }
    }
    void choose(int from,int n,U used){
        if(n==0){
            if(used!=((1u<<(1<<(13-core.r)))-1))return;
            ++byGap[remaining];
            visitor.visit(T);
            return;
        }
        for(int i=from;i<=nopt-n;i++){
            auto [c,k,tag,g]=options[i];
            bool grows=!(used&(1u<<tag));
            if(!grows&&__builtin_popcount(used)*(1<<(n-1))<(1<<(13-core.r)))continue;
            int len=size[c];
            U newbit=1u<<(15-n);
            bool ok=true;
            for(int j=0;j<len;j++){
                U a=keys[c][j]^k;
                if(!a){ok=false;break;}
                int ind=ids[c][a];
                auto *h=ind ? &groups[c][ind] : nullptr;
                if(h&&ind<ids[c][k]){ok=false;break;}
                keys[c][len+j]=a;
                labels[c][len+j]=labels[c][j]^g->center^newbit;
                saved[c][j]={h,h?(labels[c][len+j]^h->center):0};
            }
            if(!ok)continue;
            U nx=used;
            if(grows)for(U m=used;m;m&=m-1)nx|=1u<<(tag^low(m));
            auto &a=T.C[c];
            size_t old=a.pts.size();a.mask|=newbit;
            T.gen[15-n]=product[g->pts.front().v];
            for(int j=0;j<len;j++){
                auto [h,delta]=saved[c][j];
                if(h)for(auto p:h->pts)a.pts.push_back({p.v,p.w^delta});
            }
            size[c]*=2;
            choose(i+1,n-1,nx);
            size[c]=len;
            a.pts.resize(old);a.mask^=newbit;
        }
    }
    void run(){
        while(core.read()){
            ++processed;
            orientations.clear();
            orient(0,State{});
            extend();
            spacesTotal+=spaces.size();
            orients+=orientations.size();
            for(auto &o:orientations){
                prepare(o);
                for(auto &e:spaces){
                    build(e);
                    choose(0,remaining,1);
                }
            }
            if(processed%100==0)cerr<<processed<<" cores "<<calls<<" combinations\n";
        }
        cout<<"cores="<<processed<<" orientations="<<orients<<" spaces="<<spacesTotal
            <<" pairs="<<calls<<" completions_by_added";
        for(auto n:byGap)cout<<" "<<n;
        cout<<"\n";visitor.report();
    }
};
}
