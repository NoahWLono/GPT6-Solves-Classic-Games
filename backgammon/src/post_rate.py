"""One-original-checker post-Crawford kernel. Produce a polynomial certificate.

The policy chosen at a rational center is only a candidate. Use check_post_rate.py
to prove its optimality in a neighborhood of a root, including all deviations.
"""
import json
import lzma
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import sys

from mini import Engine,M,idx,states,require

POWERS=(1,2,3,4,6)
BITS=152


def pay(power,c):
    return [power[2*c],power[3*c],Q(0),Q(0)]


def root(coeff):
    def price(x):return sum(a*x**e for a,e in zip(coeff,POWERS))
    require(price(Q(1))<1<price(Q(2)) and min(coeff)>=0,'bad endpoint')
    q=1<<BITS
    a=q
    b=2*q
    while a+1<b:
        t=(a+b)//2
        if price(Q(t,q))<1:a=t
        else:b=t
    return a,b,q


class Kernel(Engine):
    def __init__(self):
        super().__init__(length=2)
        self.keys=[0,1]
        self.turn=[]
        for p in self.keys:
            for s in states:
                self.turn.append([(w,tuple((1-p)*M+idx[t] if t[0] else 2*M+2*p-t[1]-2 for t in choices))
                                  for w,choices in self.graph[s]])

    def select(self,policy_table,options):
        return min(options,key=lambda i:(policy_table[i],i))

    def solve_at(self,v):
        paid=self.solve(self.keys,self.turn,[None]*(2*M),[-z for z in pay(v,2)])
        offers=[min(v[1],q) for q in paid[:M]]+[None]*M
        center=self.solve(self.keys,self.turn,offers,[-z for z in pay(v,1)])
        policies={}
        for c,z in [(1,center),(2,paid)]:
            table=z+[-q for q in pay(v,c)]
            fixed=[]
            for i,row in enumerate(self.turn):
                moves=[(w,self.select(table,o)) for w,o in row]
                if c==1 and i<M and 36*offers[i]>=-sum(w*table[j] for w,j in moves):
                    fixed.append(None)
                else:fixed.append(moves)
            policies[c]=fixed
        return policies,[paid[i]<=v[1] for i in range(M)],center,paid

    def basis(self,probe):
        policy,take,center,paid=self.solve_at(probe)
        initial=idx[24,24]
        sets={}
        coeff=[]
        for z in POWERS:
            v={i:Q(int(i==z)) for i in POWERS}
            doubled=self.evaluate(self.keys,policy[2],[None]*(2*M),[-q for q in pay(v,2)])
            offers=[doubled[i] if take[i] else v[1] for i in range(M)]+[None]*M
            start=self.evaluate(self.keys,policy[1],offers,[-q for q in pay(v,1)])
            sets[z]={1:start,2:doubled}
            first=Q(0)
            for p in (0,1):
                for weight,actions in self.turn[p*M+initial]:
                    if weight==1:continue
                    j=self.select(center,actions)
                    first+=(1-2*p)*(-start[j])
            coeff.append(first/30)
        for c,guess in [(1,center),(2,paid)]:
            for i,value in enumerate(guess):
                require(sum(sets[z][c][i]*probe[z] for z in POWERS)==value,'policy evaluation mismatch')
        return sets,coeff

    def certificate(self,x):
        sets,coeff=self.basis({j:x**j for j in POWERS})
        a,b,q=root(coeff)
        record=tuple(tuple((1-2*p)*sets[z][c][p*M+i] for z in POWERS)
                     for c in (1,2) for p in (0,1) for i in range(M))
        d=lcm(*(t.denominator for row in record for t in row))
        return (a,b,q),{'format':'post1-v1','bracket':[str(a),str(b),str(q)],
                'denominator':hex(d),
                'values':[[hex(int(t*d)) for t in row] for row in record]},coeff

    def find(self,target):
        x=Q(5,4)
        for i in range(12):
            (a,b,q),data,co=self.certificate(x)
            print('trial',i,'probe',float(x),'candidate',float(Q(a,q)),'denominator bits',
                  int(data['denominator'],16).bit_length(),flush=True)
            if Q(a,q)<=x<=Q(b,q):
                print('bracket',a,b,q)
                print('opening weights',[float(t) for t in co])
                with lzma.open(target,'wt',preset=3) as f:
                    json.dump(data,f,separators=(',',':'))
                return
            x=Q(a+b,2*q)
        raise ValueError('no stable probe')


if __name__=='__main__':
    Kernel().find(Path(sys.argv[1]))
