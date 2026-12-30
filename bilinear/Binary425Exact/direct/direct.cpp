#include "space.hpp"
#include <string>
#include "tail.hpp"
#include "small.hpp"
using namespace test14;
struct Problem{
    Space e;
    Equations eq;
    U vertex[18], label[18],masks[3]{};
    int color[18]{};
    Color cache[1<<14];
    int generation[1<<14]{};
    int gen=0;
    Search s;
    Tail tail;
    Small small;
    L inputs=0,assignments=0;
    int r;
    Color& colorData(U m){
        if(generation[m]!=gen){cache[m].set(e,m);generation[m]=gen;}
        return cache[m];
    }
    void process(){
        ++assignments;
        if(r==11||r==12)small.solve(e,masks,eq,s);
        if(r==13)tail.run(e,colorData(masks[0]),colorData(masks[1]),colorData(masks[2]),eq,s);
        if(r==14)s.solve(e,colorData(masks[0]),colorData(masks[1]),colorData(masks[2]),eq);
    }
    void orient(int j){
        if(j==18){process();return;}
        unsigned avail=7;
        if(j%3)avail^=1u<<color[j-1];
        if(j%3==2)avail^=1u<<color[j-2];
        if(j<3)avail&=1u<<j;
        U x=label[j];
        for(;avail;avail&=avail-1){
            int c=low(avail);
            if(((masks[(c+1)%3]|masks[(c+2)%3])&x))continue;
            color[j]=c;
            U old=masks[c];
            masks[c]|=x;
            orient(j+1);
            masks[c]=old;
        }
    }
    void run(){
        int rank;
        while(cin>>rank){
            r=rank;assert(r>=11&&r<=14);
            e=Space{};eq.reset();
            for(int i=0;i<6;i++){
                U *v=vertex+3*i;
                cin>>v[0]>>v[1];v[2]=v[0]^v[1];
                eq.words[i]=0;
                for(int j=0;j<3;j++){
                    assert(v[j]<512&&product[v[j]]);
                    label[3*i+j]=e.code(product[v[j]],true);
                    eq.words[i]^=label[3*i+j];
                }
            }
            assert(cin&&e.rank==r);
            // The positions of a triangle must have different colors.
            for(int j=0;j<6;j++)assert(!(label[3*j]&label[3*j+1])&&!(label[3*j]&label[3*j+2])&&!(label[3*j+1]&label[3*j+2]));
            if(r>=11&&r<=13){
                U crosses[6];for(int i=0;i<6;i++)crosses[i]=cross(vertex[3*i],vertex[3*i+1]);
                if(r==13)tail.prepare(e,crosses);else small.init(e,crosses);
            }
            ++inputs; ++gen;
            orient(0);
            if(inputs%(r==11?1:r==12?100:r==13?5000:100000)==0)cerr<<"cores="<<inputs<<" assignments="<<assignments<<" forms="<<s.stats.forms<<" planes="<<s.stats.planes<<"\n";
        }
        cout<<"cores="<<inputs<<" assignments="<<assignments<<"\n";
        cout<<"offered="<<tail.offered<<" visited="<<tail.visited<<" precut="<<tail.precut<<"\n";
        cout<<"small="<<small.considered<<" small_precut="<<small.precut<<"\n";
        s.stats.report(cout);
    }
};
static Problem checker;
int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);initialize();
    checker.run();
    assert(cin.eof());
}
