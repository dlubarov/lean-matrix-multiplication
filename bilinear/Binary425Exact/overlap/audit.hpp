// Sample check of lift generation from the original input masks.
// No use of the XOR triangle or two-component tables in Solver::build.
void auditLifts(const Target&t, const vector<L>& mix) {
    U simple[16][32]{};
    for(U x=0;x<16;x++)for(U u=0;u<32;u++)
        for(int j=0;j<4;j++)if((x>>j)&1)simple[x][u]|=u<<(5*j);
    std::unordered_map<U,U> color[3];
    U covered=0;
    vector<L> coded=mix, raw;
    Full joint;
    for(int i=0;i<3;i++){
        U mask=t.C[i].mask;
        assert(!(mask&covered));
        covered|=mask;
        for(U w=mask;;w=(w-1)&mask){
            U z=0;
            for(int j=0;j<15;j++)if((w>>j)&1)z^=t.gen[j];
            bool unique=color[i].emplace(z,w).second;
            assert(unique);
            joint.encode(z,true);
            if(!w)break;
        }
        for(auto a:t.C[i].pts){
            coded.push_back(a.w);
            coded.push_back(a.w|(L(simple[a.v/32][a.v%32])<<15));
        }
    }
    assert(covered==32767 && joint.rank==13);
    for(U a=1;a<256;a++)for(U b=1;b<1024;b++){
        U x=a%16,y=a/16,u=b/32,v=b%32;
        auto p=color[0].find(simple[x][u]); if(p==color[0].end())continue;
        auto q=color[1].find(simple[y][v]); if(q==color[1].end())continue;
        auto r=color[2].find(simple[x^y][u^v]); if(r==color[2].end())continue;
        raw.push_back((L(simple[x][v])<<15)|p->second|q->second|r->second);
    }
    sort(raw.begin(),raw.end());
    sort(coded.begin(),coded.end());
    assert(coded==raw);
}
