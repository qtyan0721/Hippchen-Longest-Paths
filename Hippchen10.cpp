#if defined(NDEBUG)
#error Assertions are part of this checker
#endif
#include <sstream>
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <map>
#include <numeric>
#include <fstream>
#include <set>
#include <cstring>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <bitset>
#include <string>
#include <utility>
#include <tuple>
using namespace std; using M=uint32_t;
const int B=10; int n; M F,E;
int s[2*B],t[2*B]; M ng[B], pairE[B][B];
vector<M> HP[B][B],HC;
int p[B],iv[B];
long long num;
inline int bit(M a){return __builtin_ctz(a);}
#define FOR(b,S) for(M b=(S); b; b&=(b-1))
// Normalize both orientations and starting points, including exchanging colours.
bool canonical(){
 for(int i=0;i<n;i++)iv[p[i]]=i;
 for(int *q:{p,iv}) for(int a=0;a<n;a++) for(int d:{1,-1}){
   int diff=(q[(a+d+n)%n]-q[a]+n)%n;
   for(int e:{1,-1}){
    int vv=e>0?diff:n-diff;
    if(vv>p[1])continue;
    if(vv<p[1])return false;
    for(int j=2;j<n;j++){
     int u=(n+e*(q[(a+d*j+n)%n]-q[a]))%n;
     if(u<p[j]) return false;
     if(u>p[j]) break;
    }
   }
 }
 return true;
}
void dfs(int a,int b,M rem,M mask){
 if(!rem){
   if(b>a)HP[a][b].push_back(mask);
   if(!a)FOR(j,pairE[b][0])HC.push_back(mask|(j&-j));
   return;
 }
 FOR(i,ng[b]){
   int e=bit(i),w=s[e]^t[e]^b;
   if(rem>>w&1)dfs(a,w,rem^(1u<<w),mask|(1u<<e));
 }
}
auto& gethp(int a,int b){return HP[min(a,b)][max(a,b)];}
bool covers(int a,int b,int c,int d,M h){
 if(a==b||c==d)return false;
 auto &X=gethp(a,b), &Y=gethp(c,d);
 for(auto x:X)if(!(x&~h)&&binary_search(Y.begin(),Y.end(),x^h))return true;
 return false;
}
vector<M> tours; M forbid[2*B];
bool cover2(int i,int j){
 M h=E^(1u<<i)^(1u<<j);
 return covers(s[i],s[j],t[i],t[j],h)||covers(s[i],t[j],t[i],s[j],h);
}
bool inTour(M comp){
 for(M v:HC)if(!(comp&~v))return true;
 return false;
}
M flood(int a,M mask){
 M u=0,m=1u<<a;
 while(m){
  u|=m;
  int b=bit(m);m^=1u<<b;
  m|=(mask&~forbid[b]&~u);
 }
 return u&mask;
}
using I=long long;
I safe(__int128 z){
  assert(z>=-10000000000000000LL && z<=10000000000000000LL);
  return (I)z;
}
using Vec=array<I,2*B>; // At most 20 summands of size at most 10^16.
Vec piv[2*B],keys[2*B];
void add(Vec x){
 for(int i=0;i<2*n;i++)if(x[i]){
   if(!piv[i][i]){piv[i]=x;return;}
   I d=piv[i][i],c=x[i],g=0;
   for(int j=i;j<2*n;j++){x[j]=safe((__int128)x[j]*d-(__int128)piv[i][j]*c);g=gcd(g,x[j]);}
   if(g>1)for(int j=i+1;j<2*n;j++)x[j]/=g;
 }
}
Vec vec(M m){Vec a{}; FOR(i,m)for(int j=0;j<2*n;j++)a[j]+=keys[bit(i)][j];return a;}
bool leanpair(int a,int b,int c,int d,M h,Vec goal){
 if(a==b||c==d)return false;
 auto &X=gethp(a,b), &Y=gethp(c,d);
 for(auto x:X)if(!(x&~h)) for(auto y:Y)if(!(y&~h)){
    Vec A=vec(x),Z=vec(y);
    bool ok=true;for(int i=0;i<2*n;i++)if(A[i]+Z[i]!=goal[i]){ok=false;break;}
    if(ok)return true;
 }
 return false;
}
bool turn(int i,int j,M W){
 M on=E^(1u<<i)^(1u<<j);Vec goal=vec(on);
 return leanpair(s[i],s[j],t[i],t[j],on&~W,goal)||leanpair(s[i],t[j],t[i],s[j],on&~W,goal);
}

using L=pair<int,int>;

// Test if a pair of disjoint links produces two spanning tours.
bool swapTestDfs(int at, M unseen, M red, M base, M need, const vector<L> &pa, const int *A, const int *Z, const M *pairs){
 if(!unseen){
    FOR(ed,pairs[0]& (base|need)){
      int i=bit(ed);
      if((A[i]^Z[i])!=at)continue;
      if(need&&!(need&(1u<<i)))continue;
      if(need&(need-1))continue;
      M used=red|(1u<<i);M other=base&~used;
      for(auto [x,y]:pa){
        if((used>>x&1)==(used>>y&1))goto skip;
        other|=1u<<((used>>x&1)?y:x);
      }
      {
      int b=0;
      for(int j=0;j<n;j++){
        if(!(pairs[b]&other))goto skip;
        int e=bit(pairs[b]&other);other^=1u<<e;b^=A[e]^Z[e];
        if(!b&&j<n-1)goto skip;
      }
      if(!other&&!b)return true;
      }
      skip:;
    }
    return false;
 }
 FOR(ed,pairs[at]&(base|need)){
    int e=bit(ed),b=at^A[e]^Z[e];
    if((unseen>>b&1)&&swapTestDfs(b,unseen^(1u<<b),red|(1u<<e),base,need&~(1u<<e),pa,A,Z,pairs))return true;
 }
 return false;
}
bool swtest(const vector<L>& pa){
 int A[2*B],Z[2*B];M pairs[B],base=E;
 for(auto [i,j]:pa)base^=(1u<<i)|(1u<<j);
 for(int mask=0;mask<(1<<(2*(int)pa.size()-1));mask++){
   copy(s,s+2*n,A); copy(t,t+2*n,Z);copy(ng,ng+n,pairs);
   M need=0;int d=mask;
   for(auto [i,j]:pa){
     pairs[A[i]]&=~(1u<<i);pairs[Z[i]]&=~(1u<<i);
     pairs[A[j]]&=~(1u<<j);pairs[Z[j]]&=~(1u<<j);
     if(d&1)swap(A[i],Z[i]);
     if(d&2)swap(A[j],Z[j]);
     d>>=2;
     swap(Z[i],A[j]);if(A[i]==Z[i]||A[j]==Z[j])goto next;
     pairs[A[i]]|=1u<<i;pairs[Z[i]]|=1u<<i;
     pairs[A[j]]|=1u<<j;pairs[Z[j]]|=1u<<j;
     need|=1u<<i;
   }
   if(swapTestDfs(0,F^1,0,base,need,pa,A,Z,pairs))return true;
   next:;
 }
 return false;
}
using Arr=vector<M>;
Arr avoidset[26][26];
bool hasconflict(int i,int j,M inside){
 for(auto u:avoidset[i][j])if(!(inside&u))return true;
 return false;
}
// Compute every pair, including pairs currently forbidden as direct links.
void pre(){
 for(int i=0;i<n*2;i++)for(int j=0;j<i;j++){
    M on=E^(1u<<i)^(1u<<j);
    Vec goal=vec(on); auto& z=avoidset[i][j];z.clear();
    auto visit=[&](int a,int b,int c,int d){
      if(a==b||c==d)return;
      auto &X=gethp(a,b),&Y=gethp(c,d);
      map<Vec,Arr> pool;
      for(auto x:X)if(!(x&~on))pool[vec(x)].push_back(x);
      for(auto y:Y)if(!(y&~on)){
        Vec v=vec(y);for(int k=0;k<n*2;k++)v[k]=goal[k]-v[k];
        if(auto it=pool.find(v);it!=pool.end())
         for(auto x:it->second){M u=x|y;
           bool add=true;
           for(auto l:z)if(!(l&~u)){add=false;break;}
           if(add){z.erase(remove_if(z.begin(),z.end(),[&](M h){return !(u&~h);}),z.end());z.push_back(u);}
         }
      }
    };
    visit(s[i],s[j],t[i],t[j]);visit(s[i],t[j],t[i],s[j]);
    avoidset[j][i]=z;
 }
}
M pathgood[25],prohibit[25]; int ls[25],lidx[25][25];

using Bits=bitset<256>;
Bits clash[256];int nl;vector<L> pl;
void conflicts(){
 nl=0;pl.clear();memset(lidx,0,sizeof lidx);
 for(int i=0;i<n*2;i++){
   prohibit[i]=0;
   for(int j=0;j<i;j++)if(!(forbid[i]&(1u<<j))){
     lidx[i][j]=lidx[j][i]=nl;
     pl.push_back({i,j});
     clash[nl].reset();
     for(int k=0;k<nl;k++){
       auto [a,b]=pl[k];bool inc=false;
       if(i!=a&&i!=b&&j!=a&&j!=b){
          if(swtest({{a,b},{i,j}}))inc=true;
       }
       if(inc)clash[nl].set(k),clash[k].set(nl);
     }
     nl++;
   }
 }
}
extern M tails[256];
// Explore all admissible simple chains, retaining the possible last labels for each first link.
void go(int depth,M vis,Bits bad){
 int a=ls[0],x=ls[depth-1];
 pathgood[a]|=1u<<x;
 if(depth>1){
   tails[lidx[ls[0]][ls[1]]]|=1u<<x;
 }
 FOR(u,E&~vis&~forbid[x]){
   int y=bit(u),l=lidx[x][y]; if(bad[l])continue;
   M ins=1u<<x;
   bool ok=true;
   for(int i=depth-2;i>=0;i--){
     if(hasconflict(ls[i],y,ins)){ok=false;break;}
     ins|=1u<<ls[i];
   }
   if(ok){ls[depth]=y;go(depth+1,vis|1u<<y,bad|clash[l]);}
 }
}

M sig[25]; // parallel classes
bool canreach(M req,M U, Bits banned){
 // If all required vertices are in the connected graph, any vertex
 // in it must be reachable from them and from its parallel mate.
 M vis=req&-req, fr=vis;
 while(fr){
    int i=bit(fr);fr&=fr-1;
    FOR(v,U&~vis&~forbid[i]){
        int j=bit(v);if(banned[lidx[i][j]])continue;
        vis|=1u<<j;fr|=1u<<j;
    }
 }
 return !(req&~vis);
}

bool prop(M R,M &U,Bits &bad){
 bool change=true;
 while(change){
    change=false;
    if((R&~U)||!canreach(R,U,bad))return false;
    FOR(u,U){
        int i=bit(u);
        if((sig[i]&~U)||!canreach(R|sig[i],U,bad)){
            U&=~sig[i];change=true;
        }
    }
    if(R&~U)return false;
    for(int l=0;l<nl;l++)if(!bad[l]){
        auto [i,j]=pl[l];
        M T=R|sig[i]|sig[j];
        if((T&~U)||!canreach(T,U,bad|clash[l])){
          bad.set(l);change=true;
        }
    }
 }
 return true;
}
// Integer nullspace coordinates for excess lengths on the possible labels U.
void rebuild(M U){
 memset(piv,0,sizeof piv);memset(keys,0,sizeof keys);
 // Equations on x_i = length minus one.
 FOR(i,E&~U){Vec x{};x[bit(i)]=1;add(x);}
 for(auto h:tours){
   Vec r{};
   for(int i=0;i<2*n;i++)r[i]=(h>>i&1)?1:-1;
   add(r);
 }
 I D=1;for(int i=0;i<2*n;i++)if(piv[i][i])D=safe((__int128)D*abs(piv[i][i]));
 for(int i=2*n-1;i>=0;i--){
   if(!piv[i][i]){keys[i][i]=D;continue;}
   for(int j=i+1;j<2*n;j++)for(int r=0;r<2*n;r++)keys[i][r]=safe((__int128)keys[i][r]-(__int128)piv[i][j]*keys[j][r]);
   for(int r=0;r<2*n;r++){assert(keys[i][r]%piv[i][i]==0);keys[i][r]/=piv[i][i];}
 }
}
M testroot(int r,M U,Bits &bad){
 M R=ng[r];
 for(int i=0;i<2*n;i++){
    sig[i]=pairE[s[i]][t[i]];
    if((sig[i]|R)&~pathgood[i])U&=~(1u<<i);
 }
 while(true){
    M old=U;
    if(!prop(R,U,bad))return 0;
    if(inTour(U))return 0;
    rebuild(U);
    bool next=false;
    for(int l=0;l<nl;l++)if(!bad[l]){
       auto [i,j]=pl[l];if(turn(i,j,0)){bad.set(l);next=true;}
    }
    for(int i=0;i<2*n;i++)if((U>>i&1)&&keys[i]==Vec{}){U&=~(1u<<i);next=true;}
    if(!next&&U==old)return U;
 }
}

string orderword;
void initOrd(){
 HC.clear(); tours.clear();
 memset(ng,0,sizeof ng);memset(pairE,0,sizeof pairE);
 for(int i=0;i<2*n;i++){
  int a=s[i]=i<n?i:p[i-n],b=t[i]=i<n?(i+1)%n:p[(i+1)%n];
  ng[a]|=1u<<i;ng[b]|=1u<<i; pairE[a][b]|=1u<<i;pairE[b][a]|=1u<<i;
  forbid[i]=0;
 }
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)HP[i][j].clear();
 for(int a=0;a<n;a++)dfs(a,a,F^(1u<<a),0);
 sort(HC.begin(),HC.end());HC.erase(unique(HC.begin(),HC.end()),HC.end());
 for(M x:HC)if(binary_search(HC.begin(),HC.end(),E^x))tours.push_back(x);
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)sort(HP[a][b].begin(),HP[a][b].end());


}
M tails[256];
void explore(M U, Bits bad){
    memset(pathgood,0,sizeof pathgood);
    memset(tails,0,sizeof tails);
    FOR(o,U){int a=bit(o);ls[0]=a;go(1,1u<<a,bad);}
}
M narrow(M req,M U,Bits &bad,int requiredLink){
  // Binary closure. anchor[0] and optionally anchor[1] are required links.
  while(true){
    if(req&~U)return 0;
    auto before=bad;
    explore(U,bad);
    FOR(x,U){
       int a=bit(x);
       if(((sig[a]|req)&~pathgood[a]) || (sig[a]&~U))U&=~sig[a];
    }
    if((req&~U)||inTour(U))return 0;
    for(int l=0;l<nl;l++)if(!bad[l]){
       auto [i,j]=pl[l];M must=sig[i]|sig[j]|req;
       if((must&~U)||(must&~tails[l]))bad[l]=true;
    }
    if(requiredLink>=0 && bad[requiredLink])return 0;
    if(before==bad)return U;
  }
}
// Assume one link at a time. The conditional copy is never used to
// discard any other link unconditionally.
M root_stage(int r,M U,Bits &bad){
  M req=ng[r];
  while(true){
    U=narrow(req,U,bad,-1);
    if(!U)return 0;
    Bits before=bad;
    for(int l=0;l<nl;l++)if(!bad[l]){
        auto [i,j]=pl[l];Bits omit=bad|clash[l];
        if(!narrow(req|sig[i]|sig[j],U,omit,l))bad.set(l);
    }
    if(before==bad)return U;
  }
}
void initLinks(M U, const vector<L> &links, bool update){
   for(int a=0;a<2*n;a++){
      sig[a]=pairE[s[a]][t[a]];forbid[a]=E;
   }
   for(auto [i,j]:links)if((U>>i & U>>j)&1){
      forbid[i]^=1u<<j;forbid[j]^=1u<<i;
   }
   if(update){
      rebuild(U);pre();
   }
   for(auto [i,j]:links)if((U>>i&U>>j&1)&&hasconflict(i,j,0)){
      forbid[i]|=1u<<j;forbid[j]|=1u<<i;
   }
   conflicts();
}
// Certificate syntax is documented in README. Positive integers only.
struct Record { int i,j; M U; string rows; };
using Table = map<pair<string,int>,vector<Record>>;
Table first, second;
int first_cnt=0,second_cnt=0,first_used=0,second_used=0;
int readFile(const string& name,Table& tab) {
 ifstream input(name); assert(input.good());string line;int count=0;
 while(getline(input,line)){
    istringstream in(line);string word;int r;Record item;
    assert(in>>word>>r>>item.U>>item.i>>item.j);assert((int)word.size()==n&&0<=r&&r<n);
    assert(0<=item.j&&item.j<item.i&&item.i<2*n);
    getline(in,item.rows);tab[{word,r}].push_back(item);++count;
 }
 return count;
}
// Check a connected labelled edge set by its degrees. A path between
// coincident endpoints must be trivial. C includes parallel 2-cycles.
void validate(M m,int a=-1,int b=-1){
 assert(!(m&~E));bool cycle=a<0;
 if(!cycle&&a==b){assert(!m);return;}
 assert(m);int deg[10]={};M sites=0;
 FOR(f,m){int i=bit(f);++deg[s[i]];++deg[t[i]];sites|=(1u<<s[i])|(1u<<t[i]);}
 if(!cycle)assert((sites>>a & sites>>b)&1);
 FOR(o,sites){int i=bit(o);assert(deg[i]==2-(i==a)-(i==b));}
 M seen=sites&-sites;
 FOR(o,sites){FOR(f,m){int i=bit(f);M endpoints=(1u<<s[i])|(1u<<t[i]);if(seen&endpoints)seen|=endpoints;}}
 assert(seen==sites);
}
void prove(int r, M U,const Record& e){
 int i=e.i,j=e.j,w=2*n+2,cuts[2]={i,j};M R=ng[r];
 assert(U==e.U && (U>>i&U>>j&1) && !(R&~U));
 I sum[23]={};istringstream rows(e.rows); string tok;int steps=0;
 while(rows>>tok){
  istringstream row(tok);char type,x,y;int f,c;M m;
  assert(row>>type>>f>>x>>m>>y>>c);
  assert(x==':'&&y==':'&&c>0&&c<=100000&&f>=0&&++steps<=23);
  if(type=='C'||type=='L'){
    for(int a=0;a<n;a++)sum[a]-=c;
    if(type=='C'){assert(!f);validate(m);}
    else{
       assert(f<4&&!(m&((1u<<i)|(1u<<j))));
       int end[2];
       for(int a=0;a<2;a++){
           int h=cuts[a];bool z=f>>a&1;
           end[a]=z?t[h]:s[h];
           sum[2*n+a]+=z?-c:c;if(z)sum[h]+=c;
       }
       validate(m,end[0],end[1]);sum[w]-=c;
    }
    FOR(o,m)sum[bit(o)]+=c;
  }else{
    assert(m==0);
    if(type=='m'){
        assert(f<w);sum[f]-=c;sum[w]-=(1+int(R>>f&1))*c;
    }else if(type=='u'){
        assert(f<2*n&&!(U>>f&1));sum[f]+=c;sum[w]+=c;
    }else if(type=='R'){
        assert(!f);for(int a=0;a<2*n;a++)sum[a]+=(a<n?c:-c);
    }else{
        assert(type=='h'&&f<2);sum[2*n+f]+=c;sum[cuts[f]]-=c;sum[w]-=c;
    }
  }
 }
 for(int a=0;a<w;a++)assert(sum[a]==0);
 assert(sum[w]<0);
}
void discard(vector<L>& links, int r,M U,bool late){
 auto &tab=late?second:first;
 auto it=tab.find({orderword,r});if(it==tab.end())return;
 for(auto &e:it->second){
    auto z=find(links.begin(),links.end(),L{e.i,e.j});assert(z!=links.end());
    prove(r,U,e);links.erase(z);
    if(late)second_used++;else first_used++;
 }
 tab.erase(it);
}
bool connected(M R,const vector<L>& links){
 M u=R&-R;
 for(int j=0;j<2*n;j++)for(auto [a,b]:links){M m=(1u<<a)|(1u<<b);if(m&u)u|=m;}
 return !(R&~u);
}
vector<L> allowed(Bits bad){
 vector<L> out;
 for(int l=0;l<nl;l++)if(!bad[l])out.push_back(pl[l]);
 return out;
}
long long count0,count1,count2,count3,count4,count5,count6,remaining;
void finish(int r,M U,vector<L> links){
 discard(links,r,U,false);
 if(!connected(ng[r],links))return;
 count4++;
 bool useSecond=false;
 while(true){
   initLinks(U,links,true);
   Bits bad;
   M V=root_stage(r,U,bad);
   if(!V)return;
   links=allowed(bad);
   if(V!=U){U=V;continue;}
   if(useSecond){cout<<"unresolved "<<orderword<<" "<<r<<" "<<U<<endl;++remaining;return;}
   count5++;useSecond=true;
   cout<<"late "<<orderword<<" root "<<r<<" mask "<<U<<" links "<<links.size()<<endl;
   discard(links,r,U,true);
   if(!connected(ng[r],links))return;
   count6++;
 }
}
void run(){
 initOrd();
 assert(binary_search(HC.begin(),HC.end(),F)&&binary_search(HC.begin(),HC.end(),E^F));
 rebuild(E);
 for(int i=0;i<2*n;i++)for(int j=i+1;j<2*n;j++)
    if(cover2(i,j)||turn(i,j,0))forbid[i]|=1u<<j,forbid[j]|=1u<<i;
 M left=E; vector<M> pool;
 while(left){
   M comp=flood(bit(left),left);assert(comp);left^=comp;
   if(!inTour(comp))pool.push_back(comp);
 }
 if(pool.empty())return;
 count0++;
 pre();conflicts();explore(E,Bits());
 vector<tuple<int,M,vector<L>>> states;
 bool eligible=false;
 for(auto comp:pool){
    M possible=comp;
    for(int a=0;a<2*n;a++)if(pairE[s[a]][t[a]]&~pathgood[a])possible&=~(1u<<a);
    M rem=possible;
    while(rem){
       M u=flood(bit(rem),rem);assert(u);rem^=u;
       if(inTour(u))continue;
       for(int r=0;r<n;r++){
          if(ng[r]&~u)continue;
          bool ok=true;FOR(i,ng[r])if(ng[r]&~pathgood[bit(i)])ok=false;
          if(!ok)continue;
          count2++;eligible=true;
          Bits bad;M U=testroot(r,possible,bad);
          if(U){++count3;states.emplace_back(r,U,allowed(bad));}
       }
    }
 }
 if(eligible)++count1;
 for(auto &[r,U,links]:states)finish(r,U,links);
}
int main(int argc,char**argv){
 assert(argc==4);
 n=atoi(argv[1]);assert(n>=3&&n<=10);F=(1u<<n)-1;E=(1u<<(2*n))-1;
 first_cnt=readFile(argv[2],first);second_cnt=readFile(argv[3],second);
 iota(p,p+n,0);
 do{
    if(!canonical())continue;
    orderword.clear();for(int i=0;i<n;i++)orderword+=char('0'+p[i]);
    if(++num%100==1)cerr<<num<<" "<<orderword<<" "<<count2<<" "<<count3<<" "<<count4<<" "<<count5<<" "<<first_used<<endl;
    run();
 }while(next_permutation(p+1,p+n));
 cout<<"sites "<<n<<" representatives "<<num<<" initial "<<count0<<" orders_after_chains "<<count1<<" roots "<<count2
     <<" after_propagation "<<count3<<" after_first "<<count4<<" late "<<count5
     <<" after_last_links "<<count6<<" proofs "<<first_used<<" + "<<second_used
     <<" remaining "<<remaining<<endl;
 const int expected[]={0,0,0,1,2,4,10,28,127,686,4975};
 assert(num==expected[n]);
 assert(first.empty()&&second.empty()&&first_used==first_cnt&&second_used==second_cnt&&remaining==0);
 cout<<"PASS"<<endl;
}
