// Binary flip walk. Run as ./walk <seed> <seconds> [starting file].
// Each record is a,b,c in row-major order except A has index i+4*k.
#include <cstdint>
#include <cstdlib>
#include <cassert>
#include <iostream>
#include <fstream>
#include <string>
#include <chrono>
#include <algorithm>
using namespace std;
using U=uint32_t; using L=uint64_t;
L seed;
inline U gen(){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed>>32;}
inline int pick(int n){return ((L)gen()*n)>>32;}
struct State{
 int n=0;
 U v[3][64]{};
 void add(U a,U b,U c){
  if(n>=60||!a||a>=256||!b||b>=1024||!c||c>=1048576)abort();
  v[0][n]=a;v[1][n]=b;v[2][n]=c;++n;}
 void init(){n=0;for(int i=0;i<4;i++)for(int j=0;j<5;j++)for(int k=0;k<2;k++)
  add(1u<<(i+4*k),1u<<(j+5*k),1u<<(5*i+j));}
 void check(){for(int i=0;i<8;i++)for(int j=0;j<10;j++){
  int w=0;for(int l=0;l<n;l++)if((v[0][l]>>i&1)&&(v[1][l]>>j&1))w^=v[2][l];
  if(w!=(i/4==j/5?1<<(5*(i%4)+j%5):0))abort();}}
 void save(string f){check();ofstream out(f);for(int i=0;i<n;i++)out<<v[0][i]<<" "<<v[1][i]<<" "<<v[2][i]<<"\n";}
 bool load(string f){ifstream in(f);U a,b,c;n=0;while(in>>a>>b>>c)add(a,b,c);if(n)check();return n;}
};
struct Walk: State{
 // inventory of all pairs with matching components
 L keys[3][2048]; int pair[3*64*63/2],rev[3][64][64],cnt;
 void reg(int k,int i){U x=v[k][i];L &z=keys[k][k==2? (x^(x>>11))&2047:x];
  for(L g=z;g;g&=g-1){int j=__builtin_ctzll(g);if(v[k][j]!=x)continue;
   rev[k][j][i]=rev[k][i][j]=cnt;pair[cnt++]=(k<<12)|(j<<6)|i;}
  z|=1ull<<i;}
 void unreg(int k,int i){U x=v[k][i];L &z=keys[k][k==2?(x^(x>>11))&2047:x];z^=1ull<<i;
  for(L g=z;g;g&=g-1){int j=__builtin_ctzll(g);if(v[k][j]!=x)continue;
   int h=rev[k][j][i],p=pair[--cnt],s=p>>12,a=p&63,b=(p>>6)&63;
   pair[h]=p;rev[s][a][b]=rev[s][b][a]=h;}}
 void reset(State const &s){static_cast<State&>(*this)=s;cnt=0;
  for(int k=0;k<3;k++){fill_n(keys[k],2048,0);for(int i=0;i<n;i++)reg(k,i);}}
 void del(int i){--n;for(int k=0;k<3;k++){unreg(k,i);if(i!=n){unreg(k,n);v[k][i]=v[k][n];reg(k,i);}}}
 void plus(){if(n>=63)return;for(int it=0;it<60;it++){int i=pick(n),j=pick(n),k=pick(3),b=(k+1)%3,c=(k+2)%3;
  if(i==j||v[k][i]==v[k][j]||v[b][i]==v[b][j]||v[c][i]==v[c][j])continue;
  // split i on first factor into j and (i+j), then flip j with new term
  unreg(k,i);v[k][i]^=v[k][j];reg(k,i);
  v[k][n]=v[k][j];v[b][n]=v[b][i]^v[b][j];v[c][n]=v[c][i];
  unreg(c,j);v[c][j]^=v[c][i];reg(c,j);for(int s=0;s<3;s++)reg(s,n);
  ++n;return;}}
 bool flip(){if(!cnt)return false;
  int p=pair[pick(cnt)],k=p>>12,i=p&63,j=(p>>6)&63,b=(k+1)%3,c=(k+2)%3;if(gen()&1)swap(i,j);
  unreg(b,i);v[b][i]^=v[b][j];reg(b,i);unreg(c,j);v[c][j]^=v[c][i];reg(c,j);
  bool di=!v[b][i],dj=!v[c][j];if(di||dj){if(di&&dj){if(i<j)swap(i,j);del(i);del(j);}else del(di?i:j);return true;}return false;}
};
int main(int argc,char**argv){
 if(argc<3||argc>4){cerr<<"usage: walk SEED SECONDS [INPUT]\n";return 1;}
 seed=strtoull(argv[1],nullptr,10);
 int secs=atoi(argv[2]);if(!seed||secs<=0)return 1;
 auto t=chrono::steady_clock::now();
 string tag=to_string(seed);
 State initial,best;
 if(argc==3)initial.init();
 else if(!initial.load(argv[3]))return 1;
 best=initial;
 static Walk w;w.reset(initial); L tick=0,ts=0,found=0,wait=8; double now=0;
 for(;;tick++){
  if(!(tick%100000)){now=chrono::duration<double>(chrono::steady_clock::now()-t).count();if(now>=secs)break;}
  if(tick-ts>=wait||!w.cnt){
   if(w.n<best.n+1+pick(4)&&pick(1000)>0) w.plus();else if(!pick(60))w.reset(initial);else w.reset(best);
   ts=tick; wait=3+pick(1000);}
  if(w.flip()){
   ts=tick;wait=3+pick(1300);
   if(w.n<best.n){best=w;cerr<<now<<"s "<<tick<<" rank "<<best.n<<"\n";best.save(tag+"-"+to_string(best.n)+".txt");if(best.n<=32)break;}
   else if(w.n==best.n){if(!pick(4))best=w;found++;}}
 }
 w.check();cerr<<"done "<<tick<<" steps "<<found<<" revisits, rank "<<best.n<<"\n";
}
