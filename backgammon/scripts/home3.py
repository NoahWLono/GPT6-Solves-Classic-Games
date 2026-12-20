"""Read and cross-check the Home3 certificate. All distances face the player's own exit.
The scores are two away for the trailer and one away for the leader after Crawford."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from home_book import compute
from verify import ROLLS, boards, read_file, require

side,menus,win,lead,scale,unit=compute(3)
half=scale//2
ids=range(1,len(side))


def prices(i,j,dice):
    """Return the endpoint index and its three exact price numerators."""
    for k in menus[i][ROLLS.index(tuple(sorted(dice)))]:
        after=scale-win[j][k] if k else scale
        yield k,(after,max(half,after),scale-lead[j][k] if k else half)


def fields(i,j):
    took=win[i][j]
    delay=sum((1+(d!=e))*max(v[2] for k,v in prices(i,j,(d,e))) for d,e in ROLLS)
    return (Fraction(took,scale),Fraction(lead[i][j],scale),Fraction(delay,36*scale),
            Fraction(min(half,took),scale))


def inspect(i,j,dice):
    after,leader,delay,before=fields(i,j)
    reply='take' if after<Fraction(1,2) else 'pass' if after>Fraction(1,2) else 'take or pass'
    print('roller',side[i],'opponent',side[j])
    print('roller match win probabilities')
    print('accepted',after,'leader at center',leader,'trailer after no double',delay)
    print('trailer at center',before,'optimal',('double' if before>delay else 'double or roll'),
          'leader response',reply)
    for r in ([dice] if dice else ROLLS):
        values=list(prices(i,j,r))
        print('dice',*r)
        for a,name in enumerate(('accepted','leader','trailer')):
            best=max(v[a] for k,v in values)
            print(name,Fraction(best,scale),'optimal endpoints',*[side[k] for k,v in values if v[a]==best])


def scan():
    cnt=Counter()
    largest=None
    for i in ids:
        for j in ids:
            after,leader,delay,before=fields(i,j)
            require(delay<=before and leader>=Fraction(1,2),(i,j))
            cnt['strict double' if delay<before else 'indifferent double']+=1
            cnt['strict take' if after<Fraction(1,2) else
                'strict pass' if after>Fraction(1,2) else 'tied reply']+=1
            for r in ROLLS:
                m=list(prices(i,j,r))
                wt=1+(r[0]!=r[1])
                best=[max(v[a] for k,v in m) for a in range(3)]
                chosen=[{k for k,v in m if v[a]==b} for a,b in enumerate(best)]
                require(chosen[0]<=chosen[1],(i,j,r))
                cnt['ordered decisions per phase']+=wt
                if chosen[0].isdisjoint(chosen[2]):
                    cnt['strict switch']+=wt
                    delta=min(max(best[a]-v[a] for a in [0,2]) for k,v in m)
                    witness=delta,i,j,r
                    largest=max(largest or witness,witness)
                elif chosen[0]!=chosen[2]:
                    cnt['different optima with overlap']+=wt
    print(len(side)-1,'live sides',len(ids)**2,'pairs',scale//unit,'denominator')
    for k in sorted(cnt):
        print(k,cnt[k])
    if largest:
        d,i,j,r=largest
        print('maximum unavoidable loss from sharing a move',Fraction(d,scale))
        inspect(i,j,r)


def compare():
    # Separate win6 text certificate. The rank order is different.
    rank={s:i for i,s in enumerate(side)}
    sides=boards(6)
    indices={i:rank[s] for i,s in enumerate(sides) if s and s in rank}
    reached=set()
    with read_file('certs/win6.txt.xz') as f:
        mode,n,count,exp=f.readline().split()
        require((mode,n,int(count))==('win','6',len(sides)),'header')
        other=36**int(exp)
        for line in f:
            a,b,z,_=line.split(maxsplit=3)
            i,j=indices.get(int(a)),indices.get(int(b))
            if i and j:
                require(int(z,16)*scale==win[i][j]*other,(i,j,'win mismatch'))
                reached.add((i,j))
    require(len(reached)==len(ids)**2,'coverage')
    print('win6 cross-check',len(reached),'matched')


if __name__=='__main__':
    def layout(raw):
        s=tuple(sorted(map(int,raw.split(','))))
        if s not in side or not s:
            raise ValueError('use 1 to 3 comma-separated home distances')
        return side.index(s)
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--check',action='store_true',help='scan all decisions and compare with win6')
    ap.add_argument('--dice',type=int,nargs=2,choices=range(1,7))
    ap.add_argument('layout',type=layout,nargs='*',help='roller and opponent, e.g. 3,4,6 1,2,5')
    a=ap.parse_args()
    if a.check and not a.layout and not a.dice:
        scan()
        compare()
    elif len(a.layout)==2 and not a.check:
        inspect(*a.layout,a.dice)
    else:
        ap.error('provide both layouts or --check')
