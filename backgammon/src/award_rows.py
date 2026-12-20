"""Exact conditional award distributions from a one-checker decision trace.

The linear solver only proposes the 50 bar rows. The audit reconstructs
the rest and checks the proposed rows by exact integer substitution.
All money is in match-winning probability for the first side.
"""
from math import gcd, lcm
from functools import lru_cache
from itertools import combinations_with_replacement
from check_mini import check, dest, dice, positions

STATES = tuple((p,s) for s in positions for p in (0,1))
NUM = len(STATES)
INDEX = {key:i for i,key in enumerate(STATES)}
BAR = {i:b for b,i in enumerate(i for i,(p,(x,y)) in enumerate(STATES) if x==25)}
ROLLS = tuple(combinations_with_replacement(range(1,7),2))
WIDTH = NUM*23
check(len(BAR)==50 and len(ROLLS)==21 and NUM==1202, 'domain')


def child(p,d):
    x,y=d
    if y:
        return INDEX[1-p,d]
    return NUM+2*p+(x>=19)


@lru_cache(None)
def legal():
    entries = []
    for i,(p,s) in enumerate(STATES):
        pairs = []
        for roll in ROLLS:
            outcomes = dest(*s,*roll)
            check(outcomes==dest(*s,*roll[::-1]),'dice symmetry')
            choices = tuple(child(p,t) for t in sorted(outcomes))
            check(1<=len(choices)<=2,'move count')
            check(all(j>=NUM or j<i or j in BAR for j in choices), 'renewal order')
            pairs.append(choices)
        entries.append(pairs)
    return entries


def open_moves():
    result = []
    for a,b in dice:
        if a==b: continue
        p = int(a<b)
        d, = dest(24,24,a,b)
        result.append(INDEX[1-p,d])
    check(len(result)==30,'opening mass')
    return result


def unpack(x,bits,count):
    mask = (1<<bits)-1
    return tuple((x>>(bits*j))&mask for j in range(count))


def pack(row,bits):
    return sum(x<<(bits*j) for j,x in enumerate(row))


def solve(A,m):
    """Fraction-free elimination on the integer bar matrix with m columns."""
    n=len(A)
    for j,line in enumerate(A):
        d=gcd(*line)
        if d>1: A[j]=[x//d for x in line]
    # Every principal block has positive determinant for a transient system.
    old=1
    for i,r in enumerate(A):
        a=r[i]
        check(a>0,'renewal pivot')
        tail=r[i+1:]
        for j in range(i+1,n):
            y=A[j]
            b=y[i]
            if b:
                y[i+1:]=[(a*x-b*z)//old for x,z in zip(y[i+1:],tail)]
            elif a!=old:
                y[i+1:]=[a*x//old for x in y[i+1:]]
        old=a
    D=A[-1][n-1]
    X=[None]*n
    for i in range(n-1,-1,-1):
        line=A[i]
        s=[t*D for t in line[n:]]
        for j in range(i+1,n):
            a=line[j]
            if a:
                s=[u-a*v for u,v in zip(s,X[j])]
        X[i]=tuple(t//line[i] for t in s)
    g=gcd(D,*(x for line in X for x in line))
    return D//g,[tuple(x//g for x in line) for line in X]


def bars(moves,offers,award,d,size):
    """Pack independent indicator columns in disjoint lanes during discovery.

    Without a return to the bar a nonterminal play reduces total distance
    by at least three. Twenty factors of 36 more than cover such a path.
    The output is checked by substitution, independently of these bounds.
    """
    unit=36**20
    bits=d.bit_length()+128
    unitA=[unit<<(128*i) for i in range(len(BAR))]
    A=[0]*(NUM+4)
    B=[0]*NUM + [pack(row,bits)*unit for row in award]
    for i,j in BAR.items(): A[i]=unitA[j]
    system=[]
    for i,(single,pair) in enumerate(moves):
        if offers[i] is not None:
            a,b=0,unit*pack(offers[i],bits)
        else:
            a=(sum(A[k] for k in single)+2*sum(A[k] for k in pair))//36
            b=(sum(B[k] for k in single)+2*sum(B[k] for k in pair))//36
        if i not in BAR:
            A[i],B[i]=a,b
        else:
            j=BAR[i]
            line=[-z for z in unpack(a,128,len(BAR))]
            line[j]+=unit
            system.append(line+list(unpack(b,bits,size)))
    return solve(system,size)


def rewards(stake,children,opposing):
    """Positive differences index earlier scores in this same family.
    Negative differences index already known families, e.g. -1 if the
    leader scores one point. A zero vector is a completed loss."""
    gains={2*stake,3*stake}
    gains.update(-j for j in (2*stake,3*stake) if j<opposing)
    scale=1
    for p,h in enumerate(children):
        if h is not None:
            gains.update(h.labels)
            gains.add(stake if p==0 else -stake)
            scale=lcm(scale,h.den)
    labels=tuple(sorted(gains,reverse=True))

    def unit(j):
        return tuple(scale*int(j==k) for k in labels)

    tickets=[unit(j*stake) for j in (2,3,-2,-3)]
    ask=[]
    for p,h in enumerate(children):
        if h is None:
            ask.append(None)
        else:
            mapping=[h.labels.index(j) if j in h.labels else None for j in labels]
            factor=scale//h.den
            def promote(v):
                return tuple(v[k]*factor if k is not None else 0 for k in mapping)
            ask.append((unit(stake if p==0 else -stake),
                        {i:promote(h.db[i]) for i in range(p,NUM,2)}))
    return labels,scale,tickets,ask


class Chart:
    """Given the action bits in a single context and the accepted charts,
    certify all row identities and return the remaining linear tests."""
    def __init__(self,stake,opposing,actions,children,detail=False):
        check(len(actions)==NUM,'policy width')
        self.actions=actions
        self.stake=stake
        self.children=children
        game=legal()
        labels,d,award,ask=rewards(stake,children,opposing)
        self.labels=labels
        size=len(labels)
        moves=[]
        offers=[]
        extra=[]
        for i,row in enumerate(game):
            bits=actions[i]
            check(0<=bits<1<<23,'out of bounds decision')
            p=i%2
            one,two=[],[]
            for j,choices in enumerate(row):
                q=(bits>>j)&1
                if len(choices)==1:
                    if q: raise ValueError(('illegal choice',i,j))
                else:
                    a,b=choices[q],choices[1-q]
                    extra.append((a,b) if not p else (b,a))
                (one if ROLLS[j][0]==ROLLS[j][1] else two).append(choices[q])
            moves.append((one,two))
            if ask[p] is None:
                check(bits>>21==0,('unavailable offer',stake,i))
                offers.append(None)
            else:
                drop,take=ask[p]
                reply=take[i] if (bits>>22)&1 else drop
                offers.append(reply if (bits>>21)&1 else None)

        factor,z=bars(moves,offers,award,d,size)
        # Non-bar paths and conditional rolls need their own powers.
        factor*=36**20
        den=d*factor
        check(den>0,'denominator')
        nbits=den.bit_length()+7
        def seal(t):
            check(len(t)==size and min(t)>=0 and sum(t)<=den,'invalid mass')
            return pack(t,nbits)
        def decode(t):
            v=unpack(t,nbits,size)
            check(t>=0 and t>>(size*nbits)==0 and sum(v)<=den,'lane range')
            return v

        # Every operand is nonnegative with mass <= den. Sums with
        # at most 36 terms have no cross-lane carries. Check the
        # per-lane range even for conditional, unselected rolls.
        v=[None]*NUM+[seal(tuple(factor*x for x in row)) for row in award]
        for i,j in BAR.items():
            v[i]=seal(tuple(x*36**20 for x in z[j]))
        db=[]
        self.raw=[] if detail else None
        comparisons=set()
        self.cube={} if detail else None
        for i,(one,two) in enumerate(moves):
            s=sum(v[k] for k in one)+2*sum(v[k] for k in two)
            roll,rem=divmod(s,36)
            check(not rem,'roll not integral')
            coeff=decode(roll)
            if detail:self.raw.append(coeff)
            p=i%2
            bits=actions[i]
            chosen=roll
            if ask[p] is not None:
                a,b=ask[p]
                drop,take=pack(a,nbits)*factor,pack(b[i],nbits)*factor
                reply=take if bits&(1<<22) else drop
                other=drop if bits&(1<<22) else take
                comparisons.add(other-reply if not p else reply-other)
                if bits&(1<<21):
                    chosen,alt=reply,roll
                    coeff=decode(chosen)
                else:
                    alt=reply
                comparisons.add(chosen-alt if not p else alt-chosen)
                if detail:self.cube[i]=decode(drop),decode(take)
            if i in BAR:
                check(chosen==v[i],('bar equation',stake,i))
            else:
                v[i]=chosen
            db.append(coeff)
        comparisons.update(v[a]-v[b] for a,b in extra)
        self.identical=0 in comparisons
        comparisons.discard(0)
        bias=pack((den,)*size,nbits)
        self.tests=tuple(tuple(x-den for x in unpack(t+bias,nbits,size)) for t in comparisons)
        self.den=den
        self.db=db

    def opening(self):
        v=[self.db[i] for i in open_moves()]
        return tuple(sum(a) for a in zip(*v)),30*self.den
