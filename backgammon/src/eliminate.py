"""Exact sparse policy evaluation by integer row elimination.

Rows consist of a dictionary of integer coefficients and a rational right
side. The order heuristic never changes the acceptance criterion. The
caller checks every equation and all actions after evaluation.
"""
from fractions import Fraction as Q
from heapq import heapify, heappop, heappush
from math import gcd


def solve(rows):
    """Diagonal pivots in a system known to have all principal minors nonzero."""
    n=len(rows)
    matrices=[]
    readers=[set() for _ in rows]
    for i,(coefs,b) in enumerate(rows):
        d=b.denominator
        row={j:v*d for j,v in coefs.items() if v}
        if not row.get(i):raise ArithmeticError('missing diagonal')
        for j in row:readers[j].add(i)
        matrices.append((row,b.numerator))
    def score(i):
        return ((len(readers[i])-1)*(len(matrices[i][0])-1),i)
    queue=list(map(score,range(n)))
    heapify(queue)
    order=[]
    todo=set(range(n))
    maxfill=ops=0
    while todo:
        cost,i=heappop(queue)
        if i not in todo or score(i)[0]!=cost:continue
        todo.remove(i)
        row,b=matrices[i]
        pivot=row[i]
        order.append(i)
        maxfill=max(maxfill,cost)
        affected=set()
        for j in row:
            readers[j].remove(i)
            affected.add(j)
        for k in readers[i]:
            target,goal=matrices[k]
            coeff=target[i]
            g=gcd(pivot,coeff)
            P,C=pivot//g,coeff//g
            new={j:P*v for j,v in target.items() if j!=i}
            goal=P*goal-C*b
            for j,v in row.items():
                if j==i:continue
                ops+=1
                z=new.get(j,0)-C*v
                if z:
                    new[j]=z
                    readers[j].add(k)
                else:
                    new.pop(j)
                    readers[j].remove(k)
            if not new.get(k):raise ArithmeticError('zero diagonal pivot')
            g=gcd(goal,*new.values())
            if g>1:
                new={j:v//g for j,v in new.items()}
                goal//=g
            matrices[k]=new,goal
            affected.add(k)
        readers[i].clear()
        if len(queue)>max(2*n,8*len(todo)):
            queue=list(map(score,todo))
            heapify(queue)
        else:
            for j in sorted(affected):
                if j in todo:heappush(queue,score(j))
    out=[None]*n
    for i in reversed(order):
        row,b=matrices[i]
        out[i]=(Q(b)-sum(v*out[j] for j,v in row.items() if j!=i))/row[i]
    for i,(coefs,b) in enumerate(rows):
        if sum(v*out[j] for j,v in coefs.items())!=b:raise ArithmeticError(('row',i))
    return out,dict(products=ops,maxfill=maxfill)
