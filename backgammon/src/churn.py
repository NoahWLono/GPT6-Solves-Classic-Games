"""Unlimited money can fail to have an expectation with only one left.

A deterministic policy uses 1-1 as an exit signal. The other 35 ordered
outcomes have enough continuing mass for both signs to have infinite mean.
"""
from rules import START,DICE,plays,Step,side,consistent
from check_mini import positions,dest

PREFIX=[
    ((6,5),[(6, 24), (5, 18)]),
    ((1,2),[(2, 8), (1, 8)]),
    ((6,6),[(6, 13), (6, 13), (6, 13), (6, 13)]),
    ((1,2),[(2, 8), (1, 7)]),
    ((6,6),[(6, 24), (6, 13), (6, 13), (6, 8)]),
    ((1,2),[(2, 13), (1, 13)]),
    ((5,5),[(5, 8), (5, 8), (5, 7), (5, 7)]),
    ((1,2),[(2, 13), (1, 13)]),
    ((5,5),[(5, 7), (5, 7), (5, 7), (5, 7)]),
    ((1,2),[(2, 13), (1, 12)]),
    ((6,6),[(6, 18), (6, 12), (6, 6), (6, 6)]),
    ((1,2),[(2, 12), (1, 11)]),
    ((6,6),[(6, 6), (6, 6), (6, 6), (6, 6)]),
    ((1,2),[(2, 11), (1, 11)]),
    ((6,6),[(6, 3), (6, 3), (6, 2), (6, 2)]),
    ((1,2),[(2, 9), (1, 7)]),
    ((6,6),[(6, 2), (6, 2), (6, 2), (6, 2)]),
    ((1,6),[(6, 24), (1, 24)]),
    ((6,6),[]),
    ((6,6),[(6, 23), (6, 18), (6, 17), (6, 12)]),
    ((6,6),[]),
    ((6,6),[(6, 11), (6, 11), (6, 10), (6, 10)]),
    ((4,4),[]),
    ((6,6),[(6, 10), (6, 6), (6, 6), (6, 6)]),
    ((4,4),[]),
    ((6,6),[(6, 6), (6, 6), (6, 6), (6, 6)]),
    ((4,4),[]),
    ((4,4),[(4, 5), (4, 4), (4, 4), (4, 4)]),
    ((6,6),[]),
    ((5,6),[(6, 6), (5, 5)]),
    ((6,6),[]),
    ((1,6),[(6, 6), (1, 1)]),
]


def seed():
    board=START
    for i,(roll,trace) in enumerate(PREFIX):
        wanted=tuple(Step(*s) for s in trace)
        available=[result for moves,result in plays(board,roll) if moves==wanted]
        if len(available)!=1 or not consistent(available[0]):
            raise ValueError((i,board,roll,trace))
        board=available[0][::-1]
    if board!=(side(25),side(6)):raise ValueError(board)
    return 25,6


def find():
    # Greatest subsolution below a tiny ceiling. The support excludes
    # any state that could finish with the reserved roll of double ones.
    graph={s:[dest(*s,*d) for d in DICE if d!=(1,1)] for s in positions}
    h={s:5*int(sum(s)>25 and s[0]>4) for s in positions}
    while True:
        new={s:min(h[s],sum(max(h.get(t,0) for t in opts) for opts in rows)//18)
             for s,rows in graph.items()}
        if new==h:return h
        h=new


def score(h,x,y,roll,n=15):
    choices=[]
    for trace,(a,b) in plays((side(x,n=n),side(y,n=n)),roll):
        if a[0]==n:
            choices.append((0,None,trace))
        else:
            s=b.index(1,1),a.index(1,1)
            choices.append((h[s],s,trace))
    return max(choices,key=lambda a:a[0])


def check(h):
    initial=seed()
    if h[initial]<=0 or h[24,24]<=0 or max(h.values())>5:
        raise ValueError('seed or ceiling')
    for s in positions:
        if h[s]<=0:continue
        if s[0]<=4 or score(h,*s,(1,1))[1] is None:
            raise ValueError('early finish')
        for n in (1,15):
            total=sum(score(h,*s,d,n)[0] for d in DICE if d!=(1,1))
            if total<18*h[s]:raise ValueError((s,total))


if __name__=='__main__':
    table=find()
    check(table)
    print('prefix',len(PREFIX),'turns, weights',seed(),table[seed()],(24,24),table[24,24],
          'positive',sum(bool(x) for x in table.values()),'max',max(table.values()))
    for x in range(1,26):print(''.join(str(table.get((x,y),0)) for y in range(1,26)))
