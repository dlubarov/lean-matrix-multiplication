// Complete a colored triple with one generator left. For each color,
// generators in one coset produce the same enlarged space.
namespace test14 {
struct Full {
    U piv[20]{},code[20]{};
    int rank=0;
    U encode(U x,bool add=false){
        U w=0;
        while(x){
            int j=low(x);
            if(!piv[j]){
                if(!add)return 0;
                U y=1u<<rank++;
                piv[j]=x;code[j]=w^y;
                return y;
            }
            x^=piv[j];w^=code[j];
        }
        return w;
    }
};
struct Options{
    int gen=0;
    struct Choice{U start,end;};
    vector<Choice> sets;
    vector<Point> fresh;
};
struct Tail{
    U epoch=0,owner[1<<20]{},index[1<<20]{};
    int version=0;
    Options opt[1<<13];
    vector<Point> outside;
    L offered=0,precut=0,visited=0;
    void prepare(const Space&e,const U *crosses){
        assert(e.rank==13);
        ++version;
        Full f;
        for(int i=0;i<13;i++){U b=f.encode(e.gen[i],true);assert(b==(1u<<i));}
        for(int i=0;i<6;i++){U b=f.encode(crosses[i],true);assert(b==(1u<<(13+i)));}
        assert(f.rank==19);
        outside.clear();
        for(U v=33;v<512;v++)if(product[v]){
            U w=f.encode(product[v],true);
            if(w&(1u<<19))outside.push_back({v,w});
        }
        assert(f.rank==20);
    }
    const Options& choices(U mask){
        Options &a=opt[mask];
        if(a.gen==version)return a;
        a.gen=version;
        a.sets.clear();
        ++epoch;assert(epoch);
        int idx[465];
        for(int j=0;j<int(outside.size());j++){
            U key=outside[j].w&~mask;
            if(owner[key]!=epoch){
                owner[key]=epoch;index[key]=a.sets.size();
                a.sets.push_back({0,0});
            }
            idx[j]=index[key];
            ++a.sets[idx[j]].end;
        }
        U start=0;
        for(auto &s:a.sets){
            s.start=start;start+=s.end;s.end=s.start;
        }
        a.fresh.resize(start);
        U code[465];
        for(int j=0;j<int(outside.size());j++){
            auto &s=a.sets[idx[j]];
            auto z=outside[j];
            if(s.end==s.start)code[idx[j]]=z.w;
            a.fresh[s.end++]={z.v,(1u<<13)|(z.w^code[idx[j]])};
        }
        return a;
    }
    int tri[3][512]{};
    int hits[3][2][32]{};
    int label[512]{};
    Color ext;
    static int need(int t){return t>=10 ? 0 : t==9 ? 3 : t==8 ? 4 : t==7 ? 7 : 10;}
    void run(Space &e,const Color&a,const Color&b,const Color&c,Equations&eq,Search&s,
             int first=0,U last=0) {
        const Color* C[3]={&a,&b,&c};
        int n[6]{},t=0,cap=0;
        for(int i=0;i<3;i++)for(auto x:C[i]->pts){
            label[x.v]=1<<i;
            ++hits[i][0][x.v>>5];
            ++hits[i][1][x.v&31];
        }
        for(int i=0;i<3;i++){
            for(auto x:C[(i+1)%3]->pts)for(auto y:C[(i+2)%3]->pts){
                U v=x.v^y.v;
                if(i==0&&label[v]==1)++t;
                ++tri[i][v];
                if(v<32)++n[2*i];
                if(!(v&31))++n[2*i+1];
            }
        }
        assert(t>=6);
        for(int j:n)cap+=min(2,j);
        for(int i=first;i<3;i++){
            auto &choices_i=choices(C[i]->mask);
            auto &fresh=choices_i.fresh;
            ext.mask=C[i]->mask|(1u<<13);ext.pts=C[i]->pts;
            const Color *D[3]={&a,&b,&c};D[i]=&ext;
            int j=(i+1)%3,k=(i+2)%3;
            int have[4]={min(2,n[2*j]),min(2,n[2*j+1]),min(2,n[2*k]),min(2,n[2*k+1])};
            int fixed=cap-have[0]-have[1]-have[2]-have[3];
            int left[16],right[32];
            for(int x=1;x<16;x++)left[x]=min(2,have[0]+hits[k][0][x])+min(2,have[2]+hits[j][0][x]);
            for(int x=1;x<32;x++)right[x]=min(2,have[1]+hits[k][1][x])+min(2,have[3]+hits[j][1][x]);
            offered+=choices_i.sets.size();
            for(auto q:choices_i.sets){
                U v=fresh[q.start].v;
                if(i==first&&v<=last)continue;
                ++visited;
                int nc,nt=t;
                if(q.end==q.start+1){
                    nt+=tri[i][v];
                    nc=fixed+left[v>>5]+right[v&31];
                }else{
                    int p=have[0],r=have[1],u=have[2],w=have[3];
                    for(U h=q.start;h<q.end;h++){
                        U v0=fresh[h].v;
                        nt+=tri[i][v0];
                        p+=hits[k][0][v0>>5];r+=hits[k][1][v0&31];
                        u+=hits[j][0][v0>>5];w+=hits[j][1][v0&31];
                    }
                    nc=fixed+min(2,p)+min(2,r)+min(2,u)+min(2,w);
                }
                if(nc<need(nt)){++precut;continue;}
                ext.pts.resize(C[i]->pts.size());
                ext.pts.insert(ext.pts.end(),fresh.begin()+q.start,fresh.begin()+q.end);
                e.gen[13]=product[v];
                s.solve(e,*D[0],*D[1],*D[2],eq);
                assert(s.triples==nt);
            }
        }
        for(int i=0;i<3;i++){
            for(auto x:C[(i+1)%3]->pts)for(auto y:C[(i+2)%3]->pts)tri[i][x.v^y.v]=0;
            for(auto x:C[i]->pts){
                label[x.v]=0;
                hits[i][0][x.v>>5]=0;
                hits[i][1][x.v&31]=0;
            }
        }
    }
};
}
