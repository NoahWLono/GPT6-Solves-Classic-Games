"""Exact evaluation for one checker per player on the full contact board.
A hit cuts the dependency at a state (25, j). Use a 25-unknown renewal system.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
from query import Database, ROLLS
from rules import plays,side,multiplier
from verify import require

states=sorted(((i,j) for i in range(1,26) for j in range(1,26) if i+j!=25),
              key=lambda t:(sum(t),t))


def actions():
    graph={}
    for s in states:
        x,y=s
        adj=[]
        for d,e in ROLLS:
            choices=set()
            for trace,(a,b) in plays((side(x,n=1),side(y,n=1)),(d,e)):
                if a[0]:
                    choices.add((0,-multiplier(b)))  # opponent's payoff
                else:
                    t=(b.index(1),a.index(1))
                    require(t[0]==25 or sum(t)<sum(s),(s,t))
                    choices.add(t)
            adj.append((1 if d==e else 2,sorted(choices)))
        graph[s]=adj
    return graph


def child(v,t):
    return v[t] if t[0] else t[1]


def greedy(graph,v):
    return {s:[(w,min(opts,key=lambda t:child(v,t))) for w,opts in graph[s]]
            for s in states}


def gauss(matrix):
    for i in range(25):
        r=next(k for k in range(i,25) if matrix[k][i])
        matrix[i],matrix[r]=matrix[r],matrix[i]
        matrix[i]=[x/matrix[i][i] for x in matrix[i]]
        for k in range(25):
            if k!=i and matrix[k][i]:
                m=matrix[k][i]
                matrix[k]=[x-m*y for x,y in zip(matrix[k],matrix[i])]
    return [row[-1] for row in matrix]


def evaluate(policy):
    rows={}
    for s in states:
        coef=[Q(0)]*26
        for w,t in policy[s]:
            if t[0]==25:
                coef[t[1]-1]-=w
            elif t[0]==0:
                coef[25]-=w*t[1]
            else:
                for i,q in enumerate(rows[t]):
                    if q:
                        coef[i]-=w*q
        rows[s]=[x/36 for x in coef]
    solution=gauss([[Q(j==k)-v for k,v in enumerate(rows[25,j+1][:25])]+[rows[25,j+1][-1]]
                    for j in range(25)])
    return {s:sum(q*x for q,x in zip(row,solution+[1])) for s,row in rows.items()}


def verify(graph,v):
    require(set(v)==set(states),'domain')
    for s in states:
        value=-sum(w*min(child(v,t) for t in opts) for w,opts in graph[s])
        require(36*v[s]==value, ('Bellman',s))


def solve(raw,cert):
    db=Database(raw,'contact',1)
    graph=actions()
    v={s:db.interval((s[0],),(s[1],))[0] for s in states}
    # A failed policy guess is never accepted, regardless of the input bounds.
    v=evaluate(greedy(graph,v))
    verify(graph,v)
    Path(cert).write_text(json.dumps([[i,j,str(v[i,j])] for i,j in states],indent=1)+'\n')


def check(cert):
    rows=json.loads(Path(cert).read_text())
    require(len(rows)==len(states),'row count')
    v={(i,j):Q(q) for i,j,q in rows}
    verify(actions(),v)
    print('exact contact',len(v),'states, V(24,24) =',v[24,24])
    return v


if __name__=='__main__':
    import sys
    if len(sys.argv)==3:
        solve(sys.argv[2],sys.argv[1])
    check(sys.argv[1])
