// Independent final rank computation. Build each allowed coordinate
// subspace by taking all subset sums. Try all nonzero pairs of input
// masks and eliminate the raw 8 x 10 coefficient arrays, highest bit first.
inline int ordinaryRank(const Space &e,const Color* const (&c)[3],U f,U g){
    std::unordered_map<U,U> index[3];
    for(int i=0;i<3;i++){
        U mask=c[i]->mask;
        for(U x=mask;;x=(x-1)&mask){
            U z=0;
            for(int j=0;j<14;j++)if((x>>j)&1)z^=e.gen[j];
            bool unique=index[i].emplace(z,x).second;
            assert(unique);
            if(!x)break;
        }
    }
    U simple[16][32]{};
    for(int i=0;i<16;i++)for(int j=0;j<32;j++)
        for(int a=0;a<4;a++)if((i>>a)&1)simple[i][j]|=j<<(5*a);
    using Raw=unsigned __int128;
    Raw pivots[80]{};
    int dim=0;
    for(U a=1;a<256;a++)for(U b=1;b<1024;b++){
        U x=a%16,y=a/16,u=b/32,v=b%32;
        auto p=index[0].find(simple[x][u]); if(p==index[0].end())continue;
        auto q=index[1].find(simple[y][v]); if(q==index[1].end())continue;
        auto r=index[2].find(simple[x][v]^simple[y][u]^p->first^q->first);
        if(r==index[2].end())continue;
        U w=p->second^q->second^r->second;
        if((__builtin_popcount(w&f)%2)||(__builtin_popcount(w&g)%2))continue;
        Raw z=0;
        for(int j=0;j<8;j++)if((a>>j)&1)z|=Raw(b)<<(10*j);
        for(int j=79;j>=0;j--)if((z>>j)&1){
            if(!pivots[j]){pivots[j]=z;++dim;break;}
            z^=pivots[j];
        }
    }
    return dim;
}
