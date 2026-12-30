// Complete a directly colored six-triangle core of rank 11 or 12.
// D is the quotient of Z by the initial matches and six crosses.
// A basis extension is admissible precisely when its images form a basis of D.
namespace test14 {
struct Coset{
    U key;                 // representative modulo old color
    U center;              // full coordinates of the first simple point
    vector<Point> points;  // offsets inside the old color
    U delta;               // counts for the last-color filter
};
struct Lookup{
    // One table for each color, cleared using the previous list.
    int id[1<<20]{};
    Coset pool[466];
    vector<Coset*> by[8];
    int count=0;
    void init(const vector<Point>&outside,int r,U mask){
        for(int j=1;j<=count;j++)id[pool[j].key]=0;
        count=0;
        for(auto &list:by)list.clear();
        for(auto x:outside){
            U key=x.w&~mask;
            int &i=id[key];
            if(!i){
                i=++count;
                auto &a=pool[i];a.key=key;a.center=x.w;
                a.points.clear();
                by[key>>(r+6)].push_back(&a);
            }
            pool[i].points.push_back({x.v,x.w^pool[i].center});
        }
    }
    Coset* find(U k){int i=id[k]; return i ? pool+i : nullptr;}
};
// Store the seven potential nonempty subsets of three generators.
struct Bundle {
    Coset* t[8]{};
    U d[8]{};
    int n=0;
    void fill(Space&e,Color &dest,const Color&src,int shift)const{
        dest.mask=src.mask|(((1u<<n)-1)<<shift);
        dest.pts=src.pts;
        U adjust[8]={};
        U ref[8]={};
        for(int i=1;i<(1<<n);i++){
            if(!(i&(i-1)))e.gen[shift+low(i)]=product[t[i]->points[0].v];
            ref[i]=ref[i&(i-1)]^t[i&-i]->center;
            if(!t[i])continue;
            adjust[i]=(ref[i]^t[i]->center)|(i<<shift);
            for(auto a:t[i]->points)dest.pts.push_back({a.v,a.w^adjust[i]});
        }
    }
};
struct Filter{
    int label[512]{},tri[512]{},hits[2][2][32]{};
    int pairs[6]{},t;
    U base;
    int fixed;
    // Initially A and B are fixed and C is the unextended last color.
    void build(const Color&A,const Color&B,const Color&C,Lookup &options){
        fill(begin(pairs),end(pairs),0);t=0;
        for(auto a:A.pts){++hits[0][0][a.v>>5];++hits[0][1][a.v&31];}
        for(auto b:B.pts){++hits[1][0][b.v>>5];++hits[1][1][b.v&31];}
        for(auto a:A.pts)for(auto b:B.pts){
            U x=a.v^b.v;++tri[x];pairs[4]+=x<32;pairs[5]+=!(x&31);
        }
        for(auto x:C.pts){
            t+=tri[x.v];
            for(int i=0;i<2;i++){
                pairs[i*2]+=hits[i][0][x.v>>5];
                pairs[i*2+1]+=hits[i][1][x.v&31];
            }
        }
        assert(t>=6);
        fixed=min(2,pairs[4])+min(2,pairs[5]);
        base=(t<<16)+min(2,pairs[0])+(min(2,pairs[1])<<4)+(min(2,pairs[2])<<8)+(min(2,pairs[3])<<12);
        for(int j=1;j<=options.count;j++){
            auto &z=options.pool[j];int a=0,b=0,c=0,d=0,e=0;
            for(auto x:z.points){
                a+=hits[0][0][x.v>>5];b+=hits[0][1][x.v&31];
                c+=hits[1][0][x.v>>5];d+=hits[1][1][x.v&31];e+=tri[x.v];
            }
            // Four edge counts, saturated at two, and a triangle count.
            // A 4-bit field would overflow on 8 contributions of two.
            // Clip the delta to the capacity still needed at each edge.
            z.delta=min(max(2-pairs[0],0),a)+(min(max(2-pairs[1],0),b)<<4)
                +(min(max(2-pairs[2],0),c)<<8)+(min(max(2-pairs[3],0),d)<<12)+(e<<16);
        }
        for(auto a:A.pts)for(auto b:B.pts)tri[a.v^b.v]=0;
        for(auto a:A.pts){hits[0][0][a.v>>5]=0;hits[0][1][a.v&31]=0;}
        for(auto b:B.pts){hits[1][0][b.v>>5]=0;hits[1][1][b.v&31]=0;}
    }
    bool pass(U v)const{
        int n=(v>>16);
        if(n>=10)return true;
        int cap=fixed+min(2u,v&15)+min(2u,v>>4&15)+min(2u,v>>8&15)+min(2u,v>>12&15);
        return cap>=Tail::need(n);
    }
};
struct Small {
    L considered=0,precut=0;
    int r=0,k=0;
    vector<Point> outside;
    Lookup list[3];
    Color old[3],colors[3];
    Filter filter;
    void init(const Space&e,const U*crosses){
        r=e.rank;k=14-r;
        assert(k==2||k==3);
        Full f;
        for(int i=0;i<r;i++){U b=f.encode(e.gen[i],true);assert(b==(1u<<i));}
        for(int i=0;i<6;i++){U b=f.encode(crosses[i],true);assert(b==(1u<<(r+i)));}
        outside.clear();
        for(U v=33;v<512;v++)if(product[v]){
            U w=f.encode(product[v],true);
            if(w>>(r+6))outside.push_back({v,w});
        }
        assert(f.rank==20);
    }
    // Enumerate extensions of one color in increasing quotient order.
    // If an extra simple point realizes an earlier quotient vector we
    // could have used instead, the greedy basis for this space is different.
    template<class Emit>
    void bundles(int c,int n,U used,Emit emit){
        Lookup& l=list[c];
        Bundle b;b.n=n;
        if(!n){emit(b,used);return;}
        for(int a=1;a<(1<<k);a++)if(!(used&(1u<<a))){
            U u1=used;
            for(U s=used;s;s&=s-1)u1|=1u<<(a^low(s));
            for(auto x:l.by[a]){
                b.t[1]=x;
                if(n==1){emit(b,u1);continue;}
                for(int y=a+1;y<(1<<k);y++)if(!(u1&(1u<<y))){
                    U u2=u1;
                    for(U s=u1;s;s&=s-1)u2|=1u<<(y^low(s));
                    for(auto z:l.by[y]){
                        b.t[2]=z;
                        b.t[3]=l.find(x->key^z->key);
                        if(b.t[3]&&(a^y)<y)continue;
                        if(n==2){emit(b,u2);continue;}
                        for(int j=y+1;j<8;j++)if(!(u2&(1u<<j)))for(auto w:l.by[j]){
                            b.t[4]=w;
                            b.t[5]=l.find(x->key^w->key);
                            if(b.t[5]&&(a^j)<j)continue;
                            b.t[6]=l.find(z->key^w->key);
                            if(b.t[6]&&(y^j)<j)continue;
                            b.t[7]=l.find(x->key^z->key^w->key);
                            if(b.t[7]&&(a^y^j)<j)continue;
                            emit(b,255);
                        }
                    }
                }
            }
        }
    }
    void solve(Space &e,U* masks,Equations&eq,Search&s){
        for(int i=0;i<3;i++){
            old[i].set(e,masks[i]);
            list[i].init(outside,r,masks[i]);
        }
        for(int a=0;a<=k;a++)for(int b=0;a+b<=k;b++){
            int n[]={a,b,k-a-b};int p[]={0,1,2};
            sort(p,p+3,[&](int x,int y){return n[x]<n[y];});
            int A=p[0],B=p[1],C=p[2];
            bundles(A,n[A],1,[&](const Bundle&u,U u1){
                u.fill(e,colors[A],old[A],r);
                bundles(B,n[B],u1,[&](const Bundle&v,U u2){
                    v.fill(e,colors[B],old[B],r+n[A]);
                    filter.build(colors[A],colors[B],old[C],list[C]);
                    bundles(C,n[C],u2,[&](const Bundle&w,U dest){
                        assert(dest==(1u<<(1<<k))-1);
                        ++considered;
                        U delta=filter.base;
                        for(int t=1;t<(1<<w.n);t++)if(w.t[t])delta+=w.t[t]->delta;
                        if(!filter.pass(delta)){++precut;return;}
                        w.fill(e,colors[C],old[C],r+n[A]+n[B]);
                        s.solve(e,colors[0],colors[1],colors[2],eq);
                        assert(s.triples==int(delta>>16));
                    });
                });
            });
        }
    }
};
}
