// A direct decomposition E = P + Q + R, dimension 14.
// White space in the notation: an allowed product is packed as (M,word)
// where M is the ordinary 20-bit first block and word has 14 coordinates
// on the chosen basis of E.  See the accompanying notes for the filters.
#pragma once
#include <unordered_map>
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <cstdint>
namespace test14 {
using namespace std;
using U=uint32_t;
using L=uint64_t;
inline int low(U x) {return __builtin_ctz(x);}
inline bool bit(U a,U b){return __builtin_parity(a&b);}
inline U product[512];
inline U cross(U a,U b){return product[(a&480)|(b&31)];}
inline U factor(U z){
    if(!z)return 0;
    U b=z>>(5*(low(z)/5))&31, a=0;
    for(int i=0;i<4;i++){
        U x=(z>>(i*5))&31;
        if(!x)continue;
        if(x!=b)return 0;
        a|=32<<i;
    }
    return a|b;
}
inline void initialize(){
    for(U a=1;a<16;a++)for(U b=1;b<32;b++){
        U &z=product[32*a+b];
        for(int i=0;i<4;i++)if((a>>i)&1)z|=b<<(5*i);
        assert(factor(z)==32*a+b);
    }
}
struct Space{
    U piv[20]{},coord[20]{},gen[14]{};
    int rank=0;
    // Encode z, optionally enlarging the space, or return 0 for nonmembers.
    U code(U z, bool enlarge=false){
        U x=z,w=0;
        while(x){
            int j=low(x);
            if(!piv[j]){
                if(!enlarge)return 0;
                assert(rank<14);
                gen[rank]=z;
                U b=1u<<rank++;
                piv[j]=x;coord[j]=w^b;
                return b;
            }
            x^=piv[j];w^=coord[j];
        }
        return w;
    }
};
struct Point{U v,w;};
struct Color{
    U mask=0;
    vector<Point> pts;
    void set(Space const& e,U m){
        pts.clear(); mask=m;
        // A color has rank at most 10 (each of the others has rank at least 2).
        assert(__builtin_popcount(m)<=10);
        U values[1024],words[1024];
        int n=1;
        values[0]=words[0]=0;
        for(U bits=m;bits;bits&=bits-1){
            U z=e.gen[low(bits)],w=bits&-bits;
            for(int i=0;i<n;i++){
                U t=values[n+i]=values[i]^z;
                U u=words[n+i]=words[i]|w;
                U v=factor(t);
                if(v)pts.push_back({v,u});
            }
            n*=2;
        }
    }
};
#include "forms.hpp"
struct Equations{
    FastForms table;
    U words[6]{},forms[1<<14]{};
    int n=0;
    void reset(){n=0;}
    void compute(){
        if(n)return;
        U b[14]{};
        for(U x:words){
            while(x){
                auto&v=b[low(x)];
                if(!v){v=x;break;}
                x^=v;
            }
        }
        n=1;
        for(int j=0;j<14;j++)if(!b[j]){
            U f=1<<j;
            for(int i=13;i>=0;i--)if(bit(f,b[i]))f|=1u<<i;
            for(int k=0;k<n;k++)forms[n+k]=forms[k]^f;
            n*=2;
        }
        assert(n>=256);
        table.build(forms);
    }
};
#include "ordinary.hpp"
struct Basis{
    L piv[34]{};
    int dim=0;
    void add(L x){
        while(x){
            auto&p=piv[__builtin_ctzll(x)];
            if(!p){p=x;++dim;return;}
            x^=p;
        }
    }
};
struct Lift{
    U m,w;
    L encode()const{return (L(w)<<20)|m;}
};
struct Pair{U x,y;};
struct Stats{
    L tried=0,sparse=0,screened=0,forms=0,projectionPass=0,singlePass=0,planes=0,tests=0;
    L byT[16]{},sparseT[16]{};
    int maxrank=0;
    L exact[35]{};
    void report(ostream&out)const{
        out<<"tried="<<tried<<" sparse="<<sparse<<" screened="<<screened
           <<" forms="<<forms<<" projected="<<projectionPass<<" single="<<singlePass
           <<" planes="<<planes<<" ranktests="<<tests<<" maxrank="<<maxrank<<"\n";
        for(int i=0;i<35;i++)if(exact[i])out<<"exact "<<i<<" = "<<exact[i]<<"\n";
        for(int i=6;i<16;i++)if(byT[i])out<<"T="<<i<<(i==15?"+":"")<<" trials "<<byT[i]<<" sparse "<<sparseT[i]<<"\n";
    }
};
struct Search {
    Stats stats;
    U third[512]{};
    vector<Lift> mix;
    vector<Pair> edges[6];
    int endPair=0,triples=0;
    Color const *C[3];
    bool good[1<<14];
    int indices[1<<14];
    void catalog(){
        mix.clear();
        for(int i=0;i<3;i++){
            auto &l=edges[2*i], &r=edges[2*i+1];
            l.clear();r.clear();
            for(auto a:C[(i+1)%3]->pts)for(auto b:C[(i+2)%3]->pts){
                U eq=a.v^b.v;
                if(eq<32){
                    U first[]={0,product[a.v]^product[b.v],product[b.v]};
                    mix.push_back({first[i],a.w|b.w});l.push_back({a.w,b.w});
                }
                if(!(eq&31)){
                    U first[]={product[a.v]^product[b.v],0,product[a.v]};
                    mix.push_back({first[i],a.w|b.w});r.push_back({a.w,b.w});
                }
            }
        }
        endPair=mix.size();
        for(auto c:C[2]->pts)third[c.v]=c.w;
        for(auto a:C[0]->pts)for(auto b:C[1]->pts){
            U w=third[a.v^b.v];
            if(w)mix.push_back({cross(a.v,b.v),a.w|b.w|w});
        }
        for(auto c:C[2]->pts)third[c.v]=0;
        triples=int(mix.size())-endPair;
        assert(triples>=6);
    }
    // Each nonzero form of the unknown plane sees one bit in each
    // active color. Pair types give at most one dimension per edge.
    bool possible(U f,int active)const{
        int n=triples-6;
        for(int i=endPair;i<int(mix.size());i++)n-=bit(f,mix[i].w);
        if(active==2&&n==0)return false;
        int need=2*active-1-n;
        if(need<=0)return true;
        for(int i=0;i<6;i++){
            if(6-i<need)return false;
            for(auto p:edges[i])if(bit(p.x,f)&&bit(p.y,f)){
                if(!--need)return true;
                break;
            }
        }
        return false;
    }
    int rank(U f,U g)const{
        Basis b;
        for(auto c:C)for(auto a:c->pts)if(!bit(a.w,f)&&!bit(a.w,g)){
            b.add(product[a.v]);b.add(L(a.w)<<20);
        }
        if(!g&&b.dim+int(mix.size())<32)return -1;
        int rem=mix.size();
        for(auto a:mix){
            --rem;
            if(!bit(a.w,f)&&!bit(a.w,g))b.add(a.encode());
            if(!g&&b.dim+rem<32)return -1;
        }
        return b.dim;
    }
    Bits many(Equations &eq,U offset){
        FastForms& f=eq.table;f.block=eq.forms[offset];
        Bits a=f.active(C[0]->mask),b=f.active(C[1]->mask),c=f.active(C[2]->mask);
        Bits m3=a&b&c,m2=(a&b)|(a&c)|(b&c);
        stats.forms+=m2.count();
        AtLeastFive counter;
        for(auto &edge:edges){
            Bits live{};
            for(auto p:edge)live=live|(f(p.x)&f(p.y));
            if(!edge.empty())counter.add(live);
        }
        // Skip the six fixed words (also allowing repeated word values).
        U used=0;
        for(int i=endPair;i<int(mix.size());i++){
            U w=mix[i].w;
            int j=0;while(j<6&&(((used>>j)&1)||eq.words[j]!=w))++j;
            if(j==6)counter.add(~f(w));else used|=1u<<j;
        }
        assert(used==63);
        // For two active colors we only need three, rather than five.
        counter.add(~m3);counter.add(~m3);
        return counter.result()&m2;
    }
    void solve(const Space &e,const Color &a,const Color &b,const Color &c,Equations &eq){
        ++stats.tried;
        C[0]=&a;C[1]=&b;C[2]=&c;
        catalog();
        int t=min(triples,15);
        ++stats.byT[t];
        int cap=0; for(auto const&g:edges)cap+=min<int>(2,g.size());
        if(mix.size()<10||(triples==6&&cap<10)||(triples==7&&cap<7)){
            ++stats.sparse; ++stats.sparseT[t];return;
        }
        ++stats.screened;
        eq.compute();
        int n=0;
#ifdef SCALAR
        good[0]=false;
        for(int i=1;i<eq.n;i++){
            U f=eq.forms[i];good[i]=false;
            int act=bool(f&a.mask)+bool(f&b.mask)+bool(f&c.mask);
            if(act<2)continue;
            ++stats.forms;
            if(!possible(f,act))continue;
            ++stats.projectionPass;
            if(rank(f,0)<32)continue;
            indices[n++]=i;good[i]=true;++stats.singlePass;
        }
#else
        fill_n(good,eq.n,false);
        for(int j=0;j<eq.n;j+=256){
            Bits ok=many(eq,j);
            for(int k=0;k<4;k++)for(L x=ok.w[k];x;x&=x-1){
                int i=j+64*k+__builtin_ctzll(x);++stats.projectionPass;
                if(rank(eq.forms[i],0)<32)continue;
                indices[n++]=i;good[i]=true;++stats.singlePass;
            }
        }
#endif
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
            int u=indices[i],v=indices[j];
            if((u^v)<=v||!good[u^v])continue;
            ++stats.planes;
            U f=eq.forms[u],g=eq.forms[v];
            int r=rank(f,g);
            assert(ordinaryRank(e,C,f,g)==r);
            if(r>=0){
                ++stats.exact[r];++stats.tests;
                if(r>stats.maxrank){
                    cerr<<"new high: "<<r<<" eq "<<f<<" "<<g<<" masks "<<a.mask<<" "<<b.mask<<" "<<c.mask<<" basis";
                    for(auto z:e.gen)cerr<<" "<<z;
                    cerr<<"\n";stats.maxrank=r;
                }
            }
            if(r>=32){
                cerr<<"Candidate: "<<f<<" "<<g<<" masks "<<a.mask<<" "<<b.mask<<" "<<c.mask<<"\n";
                for(auto z:e.gen)cerr<<z<<" ";
                cerr<<"\n";exit(2);
            }
        }
    }
};
}
