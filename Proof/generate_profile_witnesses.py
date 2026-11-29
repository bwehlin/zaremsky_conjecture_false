#!/usr/bin/env python3
"""Optional witness generator for ZaremskyProfileCheck.lean.

Run with Python 3 and compare stdout with the three Cert lists in Lean.
The generator itself is not part of the trusted proof. The Lean kernel
checks the witnesses using only type occupancies and exact arithmetic.
A witness is (deleted type, seed type, four sets as 16-bit masks).
No input or loop describes a sign-phase assignment.
"""
D=set(range(16))
modes=[{1,2},{1,2,3},{1,2,4}]
def opt(M,E):
 if any(e in M for e in E):return
 m={i:E.count(i)+(i!=0 and i not in M) for i in D}
 O={i for i in D if m[i]}
 if len(M)==2 and any(not 4<=sum(0<x<(x^d) and (x^d) in O for x in O if x and x!=d)+bool(m[0] and m[d]>=2)<=6 for d in O-{0}):return
 def step(Z):
  def rule(x):
   if x in Z:return True
   if x==0:return any(y and m[y]==1 and any(m[y^t]==1 and (y^t)!=0 for t in M) for y in D)
   if any(x^t in O&Z for t in M):return True
   if m[x]>=2 and 0 in Z and any(x^t in O for t in M):return True
   if any(y!=x and y in O&Z and (x^y) in Z for y in D):return True
   if m[x]==1 and any(y in O&Z and (x^y) in O&Z for y in D):return True
   for t in M:
    n=x^t
    if n in O and any(y!=x and y in O and ((x^y) in Z) for y in (n^s for s in M)):return True
   return False
  return {x for x in D if rule(x)}
 def close(seed):
  Z=(D-O)|set(seed); acc=[]
  for _ in range(4):
   Z=step(Z); acc.append(sum(1<<z for z in Z))
  return acc
 d=max(O-{0},key=lambda d:sum(0<x<(x^d) and (x^d) in O and m[x]*m[x^d]%3==1 for x in O if x!=d))
 if len(M)==2:
  for z in O:
   if m[z]==1:
    C=close({z})
    if C[-1]==65535:return(d,z,*C)
  raise ValueError(E)
 C=close(set());assert C[-1]>=65534
 return (d,0,*C)
for k,M in enumerate(modes):
 print(f'def cert{k} : List (List Cert) := [')
 for x in range(16):
  R=[]
  for y in range(16) if k else [0]:
   E=[x,x^3] if k==0 else [x,y,x^y^(0 if k==1 else 7)]
   R.append('⟨'+','.join(map(str,opt(M,E) or (0,0,0,0,0,0)))+'⟩')
  print('  ['+','.join(R)+']'+(',' if x<15 else ''))
 print(']')
