// h=13 and d=15.  Enumerate all annihilator 3-spaces of the six- or
// seven-dimensional span of the seven core words, testing spans of lifts.
#include "enumerate.hpp"
using namespace overlap;
using test14::Bits;
using test14::AtLeastFive;

#include "audit.hpp"

struct Elim {
    L piv[35]{};
    int rank=0,mOnly=0;
    // Word first. A pivot in the last 20 positions counts towards Delta.
    void add(L x){
        while(x){
            int j=__builtin_ctzll(x);
            auto &p=piv[j];
            if(!p){p=x;++rank;mOnly+=j>=15;return;}
            x^=p;
        }
    }
};
struct Forms{
    U f[1<<15]{};
    int n=0;
    U lo[128],hi[256];
    void prepare(const U* core){
        U piv[15]{};
        for(int j=0;j<7;j++){
            U x=core[j];
            while(x){
                auto &u=piv[low(x)];
                if(!u){u=x;break;}
                x^=u;
            }
        }
        n=1;
        for(int j=0;j<15;j++)if(!piv[j]){
            U x=1u<<j;
            for(int a=14;a>=0;a--)if(bit(piv[a],x))x|=1u<<a;
            for(int k=0;k<n;k++)f[k+n]=f[k]^x;
            n*=2;
        }
        assert(n>=256);
        for(int j=1;j<256;j++){
            if(!(j&(j-1))){
                U u=0,v=0;
                for(int k=0;k<8;k++){
                    if(f[1u<<k]&j)u|=1u<<k;
                    if(f[1u<<k]&(j<<7))v|=1u<<k;
                }
                if(j<128)lo[j]=u;
                hi[j]=v;
            }else{
                if(j<128)lo[j]=lo[j&(j-1)]^lo[j&-j];
                hi[j]=hi[j&(j-1)]^hi[j&-j];
            }
        }
    }
    Bits mask(U w,U h)const{
        auto r=test14::linearBits.masks[lo[w&127]^hi[w>>7]];
        return (h&&bit(w,h)) ? ~r : r;
    }
};
struct Solver{
    Forms forms;
    L processed=0,eligible=0,singleTest=0,singlePass=0,pairTest=0,pairPass=0,finalTest=0;
    U color3[512]{};
    vector<L> mix;
    U extra[4096];
    int nx=0,np=0;
    int passes[1<<15],pairs[1<<15];
    U good[1<<15]{},both[1<<15]{},stamp=0,stamp2=0;
    void prepare(const Target&t){forms.prepare(t.words);}
    void report(){
        cout<<"processed="<<processed<<" eligible="<<eligible<<" single_tests="<<singleTest<<" single_ok="<<singlePass
            <<" pair_tests="<<pairTest<<" pair_ok="<<pairPass<<" final="<<finalTest<<"\n";
    }
    void build(const Target&t){
        const auto &C=t.C;
        mix.clear();np=0;
        for(int i=0;i<3;i++){
            for(auto a:C[(i+1)%3].pts)for(auto b:C[(i+2)%3].pts){
                U v=a.v^b.v;
                U w=a.w|b.w;
                if(v<32){
                    U m[]={0,product[a.v]^product[b.v],product[b.v]};
                    mix.push_back((L(m[i])<<15)|w);
                }
                else if(!(v&31)){
                    U m[]={product[a.v]^product[b.v],0,product[a.v]};
                    mix.push_back((L(m[i])<<15)|w);
                }
            }
        }
        np=int(mix.size());
        for(auto p:C[2].pts)color3[p.v]=p.w;
        for(auto a:C[0].pts)for(auto b:C[1].pts)if(U w=color3[a.v^b.v])
            mix.push_back((L(cross(a.v,b.v))<<15)|(a.w|b.w|w));
        for(auto p:C[2].pts)color3[p.v]=0;
        assert(int(mix.size())>=np+7);
    }
    static bool allows(U w,U f,U g,U h){return !bit(w,f)&&!bit(w,g)&&!bit(w,h);}
    bool test(const Target&t,U f,U g=0,U h=0)const{
        Elim b;
        for(const auto &c:t.C)for(auto p:c.pts)if(allows(p.w,f,g,h)){
            b.add(p.w);b.add(L(product[p.v])<<15);
        }
        int rem=int(mix.size());
        if(b.rank+rem<32)return false;
        for(auto v:mix){
            if(allows(U(v)&32767,f,g,h))b.add(v);
            if(b.rank+(--rem)<32)return false;
        }
        return b.rank>=32&&b.mOnly==20;
    }
    void visit(const Target&t){
        ++processed;build(t);
        const int nMix=mix.size(),nTri=nMix-np;
        if(processed%1048576==1)auditLifts(t,mix);
        // Rank of the pure lifts <= 2(15-s), with s >= 5.  When
        // nTri=7 we have s>=7, and when nTri=8 or 9 we have s>=6.
        if(nMix<12||(nTri<10&&nMix<14)||(nTri==7&&nMix<16))return;
        ++eligible;
        U used=0;nx=0;
        for(int i=0;i<nMix;i++){
            U w=mix[i]&32767;
            if(i>=np&&used!=127){
                int j=0;
                while(j<7&&(((used>>j)&1)||t.words[j]!=w))++j;
                if(j<7){used|=1u<<j;continue;}
            }
            assert(nx<4096);
            extra[nx++]=w;
        }
        assert(used==127);
        if(!++stamp){fill_n(good,1<<15,0);++stamp;}
        int count=0;
        for(int z=0;z<forms.n;z+=256){
            U block=forms.f[z];
            AtLeastFive counter;
            for(int i=0;i<nx;i++)counter.add(~forms.mask(extra[i],block));
            Bits cand=counter.result();
            if(eligible%8192==1)for(int k=0;k<256;k++){
                U f=forms.f[z+k];
                for(U w:t.words)assert(!bit(w,f));
                int live=0;
                for(int i=0;i<nx;i++)live+=!bit(f,extra[i]);
                assert(bool((cand.w[k/64]>>(k%64))&1)==(live>=5));
            }
            for(int k=0;k<4;k++)for(L w=cand.w[k];w;w&=w-1){
                int j=z+64*k+__builtin_ctzll(w);
                U f=forms.f[j];
                if(bool(f&t.C[0].mask)+bool(f&t.C[1].mask)+bool(f&t.C[2].mask)<2)continue;
                ++singleTest;
                if(!test(t,f))continue;
                good[j]=stamp;passes[count++]=j;++singlePass;
            }
        }
        if(count<7)return;
        // The smallest index in a successful 3-space is u. Its three
        // remaining cosets modulo <u> must pass pair tests with u.
        for(int i=0;i<count;i++){
            U u=passes[i];
            int n=0;
            if(!++stamp2){fill_n(both,1<<15,0);++stamp2;}
            for(int j=i+1;j<count;j++){
                U v=passes[j];
                if((v^u)<v||good[v^u]!=stamp)continue;
                ++pairTest;
                if(!test(t,forms.f[u],forms.f[v]))continue;
                both[v]=both[v^u]=stamp2;
                pairs[n++]=v;++pairPass;
            }
            if(n<3)continue;
            for(int j=0;j<n;j++)for(int k=j+1;k<n;k++){
                U v=pairs[j],w=pairs[k];
                if(both[v^w]!=stamp2||min(v^w,v^w^u)<w)continue;
                ++finalTest;
                if(test(t,forms.f[u],forms.f[v],forms.f[w])){
                    cerr<<"Candidate "<<forms.f[u]<<" "<<forms.f[v]<<" "<<forms.f[w]<<" masks ";
                    for(auto &c:t.C)cerr<<c.mask<<" ";
                    for(auto y:t.gen)cerr<<y<<" ";
                    cerr<<"\n";exit(2);
                }
            }
        }
    }
};
static Enumeration<Solver> run;
int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    test14::initialize();run.run();assert(cin.eof());
}
