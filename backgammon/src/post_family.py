"""Construct an exact finite proof covering all one-checker matches with a player one away."""
from fractions import Fraction as Q
from hashlib import sha256
from math import lcm
from pathlib import Path
import json
import lzma
import sys

from post_rate import Kernel,M,POWERS,pay,require

# Consecutive reciprocal ratios within this rational interval stay there.
LEFT,RIGHT,UNIT=4922,4923,4096


class Family(Kernel):
    def build(self,probe):
        base,coeff=self.basis(probe)
        # Crawford, with a disabled cube. Pay the single-stake awards.
        end=[-x for x in pay(probe,1)]
        price=self.solve(self.keys,self.turn,[None]*(2*M),end)
        values=price+end
        policy=[[(w,self.select(values,s)) for w,s in row] for row in self.turn]
        for j in POWERS:
            v={i:Q(int(i==j)) for i in POWERS}
            if j in (2,3):
                base[j][0]=self.evaluate(self.keys,policy,[None]*(2*M),[-q for q in pay(v,1)])
            else:base[j][0]=[Q(0)]*(2*M)
        rows=[[(1-2*p)*base[j][c][p*M+i] for j in POWERS]
              for c in range(3) for p in range(2) for i in range(M)]
        d=lcm(*(x.denominator for row in rows for x in row))
        data=[hex(d),[[hex(int(t*d)) for t in row] for row in rows]]
        return data,coeff


def save(folder,data):
    text=json.dumps(data,separators=(',',':')).encode()
    name=sha256(text).hexdigest()[:20]+'.xz'
    if not (folder/name).exists():
        (folder/name).write_bytes(lzma.compress(text,preset=3))
    return name


def run(folder):
    folder.mkdir(exist_ok=True,parents=True)
    problem=Family()
    anchor=Q(LEFT+RIGHT,2*UNIT)
    tail_data,_=problem.build({j:anchor**(j-1) for j in POWERS})
    tail=save(folder,tail_data)
    print('tail',tail,flush=True)
    files=[]
    chain=[1]*6
    reached=0
    for n in range(1,151):
        scale=1<<128
        v={i:Q(round(Q(chain[i-1]*scale,chain[0])),scale) for i in POWERS}
        data,coeff=problem.build(v)
        files.append(save(folder,data))
        den=lcm(*(t.denominator for t in coeff))
        value=sum(int(t*den)*chain[j-1] for t,j in zip(coeff,POWERS))
        require(0<value<=chain[0]*den,'nonmonotone opening')
        chain=[value]+[t*den for t in chain[:5]]
        if LEFT*chain[0]<=UNIT*chain[1]<=RIGHT*chain[0]:reached+=1
        else:reached=0
        print('score',n,'price ratio',float(Q(chain[1],chain[0])),'in range',reached,
              'table',files[-1],flush=True)
        plan={'format':'post-family1-v1','prefix':files,'tail':tail,'window':[LEFT,RIGHT,UNIT]}
        (folder/'plan.tmp').write_text(json.dumps(plan,indent=2)+'\n')
        (folder/'plan.tmp').replace(folder/'plan')
        if reached>=6:return
    raise ArithmeticError('did not reach a stable region')


if __name__=='__main__':
    run(Path(sys.argv[1]))
