// The two least-rank square patterns of the six-triangle enumeration.
// Compile independently of direct.cpp. Standard input contains one rank
// (all rank-9 representatives or all rank-10 representatives).
#include "space.hpp"
#include "tail.hpp"
#include <set>
using namespace test14;
using Pattern=array<U,3>; // bitsets of diagonal points

struct Images {
    U map[16]{};
    U perm[3]{};
    U transform(U v)const{return 32*map[v>>5]+map[v&15];}
    Pattern send(Pattern p)const{
        Pattern q{};
        for(int c=0;c<3;c++)for(U m=p[c];m;m&=m-1)q[c]|=1u<<map[low(m)];
        return q;
    }
    bool matches(Pattern p,Pattern q){
        auto a=send(p);
        for(int i=0;i<3;i++){
            int j=0;while(j<3&&q[j]!=a[i])++j;
            if(j==3)return false;
            perm[i]=j;
        }
        return true;
    }
};
struct Input{
    int r=0,records=0,assignments=0;
    U triangle[6][3]{},startWords[6]{};
    vector<Images> group,autom;
    Pattern start{};
    void gl4(int k,Images g){
        if(k==4){group.push_back(g);return;}
        for(U u=1;u<16;u++){
            bool seen=false;
            for(int i=0;i<(1<<k);i++)if(g.map[i]==u)seen=true;
            if(seen)continue;
            for(int i=0;i<(1<<k);i++)g.map[i+(1<<k)]=g.map[i]^u;
            gl4(k+1,g);
        }
    }
    void orient(int k,Pattern p){
        if(k==6){
            ++assignments;
            if(assignments==1){
                start=p;
                for(int i=0;i<6;i++){
                    for(int j=0;j<3;j++)startWords[i]|=1u<<triangle[i][j];
                }
                for(auto g:group)if(g.matches(p,p))autom.push_back(g);
            }
            bool ok=false;
            for(auto g:group)if(g.matches(p,start)){ok=true;break;}
            assert(ok);
            return;
        }
        array<int,3> order{0,1,2};
        do{
            Pattern q=p;bool good=true;
            for(int i=0;i<3;i++){
                U bit=1u<<triangle[k][order[i]];
                if((q[(i+1)%3]|q[(i+2)%3])&bit){good=false;break;}
                q[i]|=bit;
            }
            if(good)orient(k+1,q);
            if(!k)break;
        }while(next_permutation(order.begin(),order.end()));
    }
    void read(){
        gl4(0,Images{});assert(group.size()==20160);
        int rank;
        while(cin>>rank){
            assert((rank==9||rank==10)&&(!r||r==rank));r=rank;
            U seen=0;Full lines,squares,axes;
            for(int i=0;i<6;i++){
                U a,b;cin>>a>>b;assert(cin);
                U word=0;
                for(int j=0;j<3;j++){
                    U v=j==0?a:j==1?b:a^b;
                    assert(v>0&&v<512&&(v>>5)==(v&31));
                    U x=triangle[i][j]=v>>5;
                    word|=1u<<x;
                    seen|=1u<<x;
                    axes.encode(x,true);squares.encode(product[v],true);
                }
                lines.encode(word,true);
            }
            // The six lines span every relation on the X labels.
            assert(__builtin_popcount(seen)==r&&squares.rank==r);
            assert(axes.rank==4&&lines.rank==r-4);
            ++records;orient(0,Pattern{});
        }
        assert(r==10?(records==6&&assignments==6&&autom.size()==12):
            (records==1&&assignments==2&&autom.size()==36));
        cerr<<"rank "<<r<<" inputs "<<records<<" assignments "<<assignments
            <<" automorphisms "<<autom.size()<<"\n";
    }
};

struct Grid : Input{
    Space e;
    U colors[3]{},label[16]{},code[512]{};
    U first[3][1<<20]{},next[3][512]{};
    Equations eq;
    Color C[3],old[3];
    Search test;
    void prepare(){
        Full f;
        for(int i=0;i<3;i++)for(U m=start[i];m;m&=m-1){
            U x=low(m),z=product[x*33];
            label[x]=e.code(z,true);colors[i]|=label[x];
            U w=f.encode(z,true);assert(w==label[x]);
        }
        for(int i=0;i<6;i++){
            U m=startWords[i];
            for(U h=m;h;h&=h-1)eq.words[i]^=label[low(h)];
            int a=low(m),b=low(m&(m-1));
            U w=f.encode(product[a*32+b],true);
            assert(w==(1u<<(r+i)));
        }
        // Fill the inside 4 by 4 space, then add four fifth-column bits.
        for(int i=0;i<4;i++)for(int j=0;j<4;j++)f.encode(1u<<(5*i+j),true);
        assert(f.rank==16);
        for(int i=0;i<4;i++)f.encode(1u<<(5*i+4),true);
        for(U v=511;v>=33;v--)if(product[v]){
            U w=code[v]=f.encode(product[v]);assert(w&&(w>>16)==((v&16)?v>>5:0));
            for(int i=0;i<3;i++){
                U key=w&~colors[i];
                next[i][v]=first[i][key];first[i][key]=v;
            }
        }
        for(int i=0;i<3;i++){
            old[i].set(e,colors[i]);C[i].pts.reserve(64);
            assert(int(old[i].pts.size())==__builtin_popcount(start[i]));
        }
        eq.compute();
    }
    // Each outside label consists of a left vector x and a color c.
    // An inside generator, if present, will be added last.
    using Tuple=array<U,5>;
    Tuple xs{},cs{},current{};
    int outside=0,n=0;
    L patterns=0,actual=0,checks=0,prior=0,selected=0;
    U conflict=0;
    int begin=0,stride=1;
    U affected[5]{},source[5]{},options[5][16]{},sizes[5]{};
    vector<Images> stabilizer;
    // A basis for each enlarged color splits its simple points into
    // the cosets of the initial color, addressed by subsets of new labels.
    void evaluate(){
        ++actual;
        for(int c=0;c<3;c++){
            auto &dest=C[c];dest.mask=colors[c]|(affected[c]<<r);dest.pts=old[c].pts;
            for(U s=affected[c];s;s=(s-1)&affected[c]){
                U codeSum=0;
                for(U m=s;m;m&=m-1)codeSum^=source[low(m)];
                U key=codeSum&~colors[c];
                for(U v=first[c][key];v;v=next[c][v]){
                    U offset=codeSum^code[v];
                    dest.pts.push_back({v,offset|(s<<r)});
                }
            }
        }
        ++checks;
        test.solve(e,C[0],C[1],C[2],eq);
    }
    void offsets(int j,U parity){
        if(j==outside){
            // With five outside generators the unique X relation must
            // have nonzero component in the missing inside direction.
            if(outside==5&&!(parity&(1u<<15)))return;
            evaluate();return;
        }
        for(U k=0;k<sizes[j];k++){
            U v=options[j][k];
            e.gen[r+j]=product[v];source[j]=code[v];
            offsets(j+1,parity^(((conflict>>j)&1)?code[v]:0u));
        }
    }
    void frame(U insideV=0,int insideC=0){
        if(insideV){
            e.gen[13]=product[insideV];
            source[4]=code[insideV];
            cs[4]=insideC;
        }
        for(int c=0;c<3;c++)affected[c]=0;
        for(int j=0;j<n;j++)affected[cs[j]]|=1u<<j;
        ++prior;
        if((prior-1)%stride!=L(begin))return;
        ++selected;
        offsets(0,0);
    }
    void finish(){
        ++patterns; stabilizer.clear();
        for(const auto &g:autom){
            Tuple image{};
            for(int j=0;j<outside;j++)image[j]=g.map[xs[j]]*3+g.perm[cs[j]];
            sort(image.begin(),image.begin()+outside);
            if(image<current)return;
            if(image==current)stabilizer.push_back(g);
        }
        // Translation by any element of the inside right space fixes
        // the core. Normalize the first right vector to e5.
        for(int j=0;j<outside;j++){
            sizes[j]=0;
            for(U b=0;b<(j?16u:1u);b++){
                U v=(xs[j]<<5)|16|b;
                if(j&&v!=first[cs[j]][code[v]&~colors[cs[j]]])continue;
                options[j][sizes[j]++]=v;
            }
            assert(sizes[j]);
        }
        if(outside==n)frame();
        else for(U v=33;v<512;v++)if(!(v&16)&&(code[v]&(1u<<15)))for(int i=0;i<3;i++){
            if(v!=first[i][code[v]&~colors[i]])continue;
            bool keep=true;
            for(auto &g:stabilizer)if(3*g.transform(v)+g.perm[i]<3*v+unsigned(i)){keep=false;break;}
            if(keep)frame(v,i);
        }
    }
    void generate(int j,U least,U span,U rel){
        if(j==outside){
            if(span!=65535)return;
            conflict=rel;finish();return;
        }
        for(U z=least;z<48;z++){
            U x=z/3;
            if((span>>x)&1){
                if(rel||outside==4)continue;
                // Compute the unique binary dependence on the five left factors.
                U w=0;
                for(U a=1;a<(1u<<j);a++){
                    U b=x;for(U m=a;m;m&=m-1)b^=xs[low(m)];
                    if(!b){w=a|(1u<<j);break;}
                }
                assert(w);
                current[j]=z;xs[j]=x;cs[j]=z%3;
                generate(j+1,z+1,span,w);
            }else{
                U nextSpan=span;
                for(U m=span;m;m&=m-1)nextSpan|=1u<<(low(m)^x);
                current[j]=z;xs[j]=x;cs[j]=z%3;
                generate(j+1,z+1,nextSpan,rel);
            }
        }
    }
    void run(int num){
        n=14-r;outside=num;
        assert(num==4||(num==5&&r==9));
        generate(0,3,1,0);
        cout<<"patterns "<<patterns<<" canonical "<<prior<<" selected "<<selected<<" assignments "<<actual<<" checks "<<checks<<"\n";
        test.stats.report(cout);
    }
};
static Grid grid;
int main(int argc,char**argv){
    initialize();assert(argc==2||argc==4);
    grid.read();grid.prepare();
    if(argc==4){grid.begin=atoi(argv[2]);grid.stride=atoi(argv[3]);}
    grid.run(atoi(argv[1]));
}
