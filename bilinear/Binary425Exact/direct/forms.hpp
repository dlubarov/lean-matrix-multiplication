// Parallel version of the one-equation projection test.
// Each bit is one equation. The six fixed words always survive.
struct Bits{
    L w[4];
    Bits operator~()const{Bits t; for(int i=0;i<4;i++)t.w[i]=~w[i];return t;}
    Bits operator&(const Bits&b)const{Bits t;for(int i=0;i<4;i++)t.w[i]=w[i]&b.w[i];return t;}
    Bits operator|(const Bits&b)const{Bits t;for(int i=0;i<4;i++)t.w[i]=w[i]|b.w[i];return t;}
    Bits operator^(const Bits&b)const{Bits t;for(int i=0;i<4;i++)t.w[i]=w[i]^b.w[i];return t;}
    int count()const{
        int n=0;
        for(int i=0;i<4;i++)n+=__builtin_popcountll(w[i]);
        return n;
    }
};
struct LinearBits{
    Bits masks[256]{};
    LinearBits(){
        for(U i=0;i<256;i++)for(U j=0;j<256;j++)if(bit(i,j))masks[i].w[j>>6]|=L(1)<<(j&63);
    }
};
inline LinearBits linearBits;
struct FastForms{
    U small[128]{},large[128]{};
    U block;
    void build(const U*forms){
        for(U i=1;i<128;i++){
            if(!(i&(i-1))){
                U a=0,b=0;
                for(int k=0;k<8;k++){
                    if(forms[1u<<k]&i)a|=1u<<k;
                    if(forms[1u<<k]&(i<<7))b|=1u<<k;
                }
                small[i]=a;large[i]=b;
            }else{
                small[i]=small[i&(i-1)]^small[i&-i];
                large[i]=large[i&(i-1)]^large[i&-i];
            }
        }
    }
    Bits operator()(U mask)const{
        auto r=linearBits.masks[small[mask&127]^large[mask>>7]];
        return (block&&bit(block,mask))?~r:r;
    }
    Bits active(U mask)const{
        Bits r{};
        for(U w=mask;w;w&=w-1)r=r|(*this)(w&-w);
        return r;
    }
};
struct AtLeastFive{
    Bits one{},two{},four{},high{};
    void add(Bits b){
        Bits t=one&b;one=one^b;
        Bits u=two&t;two=two^t;
        high=high|(u&four);four=four^u;
    }
    Bits result()const{return high|(four&(two|one));}
};
