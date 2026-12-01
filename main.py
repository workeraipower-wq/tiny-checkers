import json,os,sys,urllib.request as u
F='abcdefgh';DR=(1,1,-1,-1);DF=(-1,1,-1,1)
S=[[-1]*4 for _ in range(32)];J=[x[:] for x in S]
for q in range(32):
 r=q//4;f=2*(q%4)+(r&1)
 for d in range(4):
  a=r+DR[d];b=f+DF[d]
  if 0<=a<8 and 0<=b<8 and (a+b)%2==0:S[q][d]=a*4+b//2
  a+=DR[d];b+=DF[d]
  if 0<=a<8 and 0<=b<8 and (a+b)%2==0:J[q][d]=a*4+b//2
PM=[-1,8,4,8,0,0,0,-1,1,5,5,2,4,7,7,3,6,10,10,7,11,14,14,10,15,16,16,16,0,0,0,-1]
PK=[-6,0,3,-3,0,6,3,-3,0,6,9,3,6,12,9,3,3,9,12,6,3,9,6,0,-3,3,6,0,-3,3,0,-6]
T={};K=[[0,0] for _ in range(128)];H=[0]*2048;N=[0]
class X(Exception):pass
def jp(sq,kg,oc,th,tk,fr,ds,cr,o,pa):
 an=False
 for d in ds:
  l=J[sq][d];m=S[sq][d]
  if l<0 or oc>>l&1 or not th>>m&1:continue
  an=True;t=tk|1<<m
  if not kg and cr>>l&1:o.append((fr|l<<5|1024,t,pa+(l,)))
  else:jp(l,kg,oc&~(1<<m),th&~(1<<m),t,fr,ds,cr,o,pa+(l,))
 if not an and tk:o.append((fr|sq<<5,tk,pa))
def gn(P,sd):
 o=sd*2;e=2-o;us=P[o]|P[o+1];th=P[e]|P[e+1];kg=P[1]|P[3];oc=us|th;cr=(0xF0000000,15)[sd];ds=((0,1),(2,3))[sd];out=[]
 m=us
 while m:
  b=m&-m;q=b.bit_length()-1;m^=b;k=kg>>q&1
  jp(q,k,oc^1<<q,th,0,q,(0,1,2,3) if k else ds,cr,out,(q,))
 if out:return out,1
 m=us
 while m:
  b=m&-m;q=b.bit_length()-1;m^=b;k=kg>>q&1
  for d in ((0,1,2,3) if k else ds):
   t=S[q][d]
   if t>=0 and not oc>>t&1:out.append((q|t<<5|(1024 if not k and cr>>t&1 else 0),0,(q,t)))
 return out,0
def ev(P,sd):
 mt=ps=n=0
 for B,v,U,s in((P[0],100,PM,1),(P[1],150,PK,1),(P[2],100,PM,-1),(P[3],150,PK,-1)):
  m=B
  while m:
   b=m&-m;q=b.bit_length()-1;m^=b;mt+=s*v;ps+=s*U[q if s>0 else 31-q];n+=1
 sc=mt+ps+int(mt*(24-n)/96)
 return sc if sd==0 else -sc
def ap(P,sd,mv,cp):
 Q=P[:];o=sd*2;e=2-o;fr=mv&31;to=mv>>5&31;cr=mv>>10&1;k=Q[o+1]>>fr&1
 Q[o]&=~(1<<fr);Q[o+1]&=~(1<<fr);Q[e]&=~cp;Q[e+1]&=~cp
 Q[o+1 if k or cr else o]|=1<<to
 return Q
def sr(P,sd,qu,d,a,b,pl):
 N[0]+=1
 if N[0]>18000:raise X
 if qu>=40:return 0
 ky=P[0]|P[1]<<32|P[2]<<64|P[3]<<96|sd<<128
 te=T.get(ky)
 if te and te[0]>=d:
  _,sc,fl,_,_=te
  s=sc-pl if sc>99800 else sc+pl if sc<-99800 else sc
  if fl==1:return s
  if fl==2 and s>=b:return s
  if fl==3 and s<=a:return s
 mv,cp=gn(P,sd)
 if not mv:return -100000+pl
 if d<=0 and not cp:return ev(P,sd)
 tm=te[3] if te else 0;ek=P[1]|P[3]
 def ok(x):
  m,c,_=x
  if m==tm:return 1<<30
  if c:
   k=c&ek;return 100*c.bit_count()+50*k.bit_count()+10
  if m==K[pl][0] or m==K[pl][1]:return 50
  return H[sd*1024+(m&31)*32+(m>>5&31)]>>8
 mv.sort(key=ok,reverse=True)
 bs=-100001;bm=0;bc=0;al=a
 for i,(m,c,pa) in enumerate(mv):
  Q=ap(P,sd,m,c);nq=0 if c else qu+1
  if i==0 or al<=a:
   s=-sr(Q,sd^1,nq,d-1,-b,-al,pl+1)
  else:
   r=d-2 if not c and i>=4 and d>=3 else d-1
   s=-sr(Q,sd^1,nq,r,-al-1,-al,pl+1)
   if al<s<b:s=-sr(Q,sd^1,nq,d-1,-b,-al,pl+1)
  if s>bs:bs=s;bm=m;bc=c
  if s>al:al=s
  if al>=b:
   if not c:
    if K[pl][0]!=m:K[pl][1]=K[pl][0];K[pl][0]=m
    H[sd*1024+(m&31)*32+(m>>5&31)]+=d*d+1
   break
 fl=3 if bs<=a else 2 if bs>=b else 1
 T[ky]=(d,bs+pl if bs>99800 else bs-pl if bs<-99800 else bs,fl,bm,bc)
 return bs
def rt(P,sd,qu,mv):
 N[0]=0;od=list(mv);bs=od[0]
 for d in range(1,33):
  try:
   a=-100001;b=100001;cu={}
   for m,c,pa in od:
    Q=ap(P,sd,m,c);nq=0 if c else qu+1
    s=-sr(Q,sd^1,nq,d-1,-b,-a,1)
    cu[(m,c)]=s
    if s>a:a=s
   od.sort(key=lambda x:-cu[x[0],x[1]])
   bs=od[0]
  except X:break
 return bs
def ps(t):
 p=t.split();s=p[0];P=[0]*4
 for i,ch in enumerate(s):
  k='bBwW'.find(ch)
  if k>=0:P[k]|=1<<i
 return P,int(p[1]=='w'),int(p[2])
E=os.getenv('MAKEFUN_ENV_URL') or sys.exit()
def po(pt,bd={}):
 rq=u.Request(E+pt,data=json.dumps(bd).encode(),headers={'content-type':'application/json'})
 try:
  with u.urlopen(rq) as r:return json.load(r)
 except Exception:sys.exit('http error')
while True:
 g=po('/game');s=g.get('status')
 if s=='done':break
 if s!='your_move':continue
 lg=g['legal_moves']
 if len(lg)==1:mv=lg[0]
 else:
  P,sd,qu=ps(g['position'])
  ms,cp=gn(P,sd)
  m,c,pa=rt(P,sd,qu,ms)
  mv=''.join(F[2*(q%4)+(q//4&1)]+str(q//4+1) for q in pa)
  if mv not in lg:mv=lg[0]
 po('/move',{'game':g['game'],'move':mv})
