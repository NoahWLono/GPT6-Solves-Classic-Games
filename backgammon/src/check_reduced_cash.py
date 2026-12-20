"""Independent integer replay for reduced live cubes with two-sided dice.

Use count-vector traces and four ordered rolls. Values are lower and
upper prices in roller signs. Both ends have to be checked together.
"""
from argparse import ArgumentParser
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from pathlib import Path
from check_reduced import require, traces

DICE = ((1,1),(1,2),(2,1),(2,2))
RIGHTS = ('opponent','roller','ordinary','Jacoby')


class Audit:
    def __init__(self, path):
        with path.open() as f:
            signature,h,n,d = f.readline().split()
            self.h, self.n, self.d = map(int, (h,n,d))
            require(signature=='DSRC1' and self.h in (1,2) and 0<=self.n<=2048
                    and self.d>0, 'bad header')
            self.bar = 4*self.h+1
            self.prices = {}
            self.weight = {}
            for line in f:
                a,b,c,e,w,*x = map(int,line.split())
                state = ((a,b),(c,e))
                require(len(x)==8 and state not in self.weight and w>0, 'bad row')
                self.weight[state] = w
                self.prices[state] = (tuple(x[:4]),tuple(-u for u in x[4:]))
        sides = list(combinations_with_replacement(range(self.bar+1),2))[1:]
        self.states = [s for s in product(sides, repeat=2) if all(
            p in (0,self.bar) or self.bar-p not in s[1] for p in s[0])]
        require(set(self.states)==self.weight.keys(), 'incomplete domain')
        self.graph = {}
        self.trace_count = 0
        for s in self.states:
            row = []
            for die in DICE:
                options = traces(self.h,*s,*die)
                require(options, ('empty',s,die))
                self.trace_count += len(options)
                row.append(tuple(t for path,t in options))
            self.graph[s] = row
            longest = sum(max(self.weight[t] if t[1][1] else 0 for t in opt)
                          for opt in row)
            require(4+longest<=4*self.weight[s], ('termination',s))

    def leaf(self, t, r, side, values, d):
        # The player to move is reversed at every nonterminal endpoint.
        winner_is_off = t[1][1]==0
        if winner_is_off:
            loser = t[0]
            if r==3 or not loser[0]:
                return d
            return (3 if loser[1]>3*self.h else 2)*d
        after = 1-r if r<2 else r
        return -values[t][1-side][after]

    def evaluate(self, s, side, values, d, menus=None):
        roll = []
        for r in range(4):
            total = 0
            for choices in self.graph[s]:
                moves = tuple(self.leaf(t,r,side,values,d) for t in choices)
                total += max(moves)
                if menus is not None and len(moves)>1:
                    menus.append(moves)
            roll.append(total)
        offer = (4*d, 2*roll[0])
        response = min(offer)
        if menus is not None:
            menus.append(offer)
            menus.extend((roll[r],response) for r in range(1,4))
        return (roll[0], *(max(u,response) for u in roll[1:]))

    def guard(self, reserve=None):
        x = dict.fromkeys(self.states, ((-4,)*4,(4,)*4))
        den = 1
        require(reserve is None or 0<=reserve<=self.n+1, 'bad reserve')
        for k in range(self.n if reserve is None else reserve-1):
            new = {}
            for s in self.states:
                below = self.evaluate(s,0,x,den)
                above = self.evaluate(s,1,x,den)
                if reserve is None:
                    fee = (4*den)//(2**k)
                    lo = tuple(max(-16*den, z-fee) for z in below)
                    hi = tuple(min(16*den, z+fee) for z in above)
                else:
                    lo, hi = below, above
                new[s] = (lo,hi)
            den *= 4
            x = new
        return x, den

    def verify(self):
        v,g = self.guard()
        self.charged = v,g
        gaps = []
        stats = Counter()
        d = self.d
        for s in self.states:
            for side in (0,1):
                menus, charges = [], []
                out = self.evaluate(s,side,self.prices,d,menus)
                bound = self.evaluate(s,side,v,g,charges)
                require(tuple(4*z for z in self.prices[s][side])==out, ('Bellman',s,side))
                orient = 1-2*side
                for a,b in zip(menus,charges,strict=True):
                    for i,j in product(range(len(a)),repeat=2):
                        if a[i]<a[j]:
                            require(a[i]*g < b[j]*d if side==0 else b[i]*d < a[j]*g,
                                    ('guard',s,side,i,j))
                            stats['strict'] += 1
                for r in range(4):
                    w = v[s][side][r]
                    x = self.prices[s][side][r]
                    require(abs(x)<=3*d and -4*g<orient*w and orient*w*d<orient*x*g,
                            ('price bounds',s,side,r))
                    require(orient*(bound[r]-4*w) >= 4*g//(2**self.n), ('fee',s,side,r))
            for r in range(4):
                lo,hi = (u[r] for u in self.prices[s])
                require(lo<=hi,('crossed',s,r))
                if lo<hi:
                    gaps.append((F(hi-lo,d),s,r))
                    stats[RIGHTS[r]] += 1
        print('boards',len(self.states),'traces',self.trace_count,'prices',len(self.states)*8,
              'counter',self.n,'denominatorBits',d.bit_length(),'maxTurns',max(self.weight.values()))
        print('checks',dict(stats),'gaps',len(gaps),'maxGap',max(gaps,default=None))
        return gaps

    def policy(self, state, right, dice=None, reserve=None):
        """Both actors' programs in roller signs at a common local mode.

        Each output lists options, lower and upper subtree prices, chosen
        index, and indices which trigger the observing actor's reserve.
        Each actor maintains their own mode. Never decrement mid-turn.
        """
        require(state in self.prices and right in range(4), 'unknown position')
        v,g = self.charged if reserve is None else self.guard(reserve)

        def decide(labels, scores, reply=False):
            exact = [[F(u,self.d) for u in scores(self.prices,self.d,j)] for j in (0,1)]
            main = scores(v,g,int(reply))
            choose = min if reply else max
            choice = main.index(choose(main)) if reserve!=0 else 0
            other = exact[1-int(reply)]
            switches = [i for i,z in enumerate(other) if z!=choose(other)]
            return dict(actions=labels, lower=exact[0], upper=exact[1],
                        pick=choice, switch_if_monitoring=switches)

        if dice is not None:
            require(dice in DICE, 'unknown roll')
            options = traces(self.h,*state,*dice)
            return {'checker':decide([path for path,t in options],lambda x,d,j:
                [self.leaf(t,right,j,x,d) for path,t in options])}
        if not right:
            return {'forced':'roll'}
        def roll(x,d,j,r):
            return sum(max(self.leaf(t,r,j,x,d) for t in opts)
                       for opts in self.graph[state])
        def reply(x,d,j):
            return [d,F(roll(x,d,j,0),2)]
        def cube(x,d,j):
            return [F(roll(x,d,j,right),4),min(reply(x,d,j))]
        return {'roller':decide(['roll','double'],cube),
                'responder':decide(['pass','take'],reply,True)}

    def opening(self):
        start = (self.bar-2,self.bar-1)
        s = (start,start)
        for r in (2,3):
            conditional = []
            for side in (0,1):
                w = [max(self.leaf(z,r,side,self.prices,self.d) for z in opt)
                     for opt in self.graph[s][1:3]]
                require(w[0]==w[1], 'order of opening dice')
                conditional.append(F(w[0],self.d))
            print('opening',RIGHTS[r],'starter',*conditional,'freshLower',
                  (conditional[0]-conditional[1])/2)

    def reachable(self, gaps):
        # Opening labels collapse only the identity of the named starter.
        start = (self.bar-2,self.bar-1)
        initial = (start,start)
        paths = {}
        queue = deque()

        def extend(s, r, history, opening=False):
            for dice,options in zip(DICE,self.graph[s]):
                if opening and dice[0]==dice[1]:
                    continue
                for child in options:
                    t = (child,1-r if r<2 else r)
                    if child[1][1] and t not in paths:
                        paths[t] = (*history,(s,r,dice))
                        queue.append(t)
        for r in (2,3):
            extend(initial,r,(),True)
        while queue:
            s,r = queue.popleft()
            extend(s,r,paths[s,r])
            if r:
                extend(s,0,paths[s,r])  # take first, roller faces other owner
        accessible = [(len(paths[s,r]),s,r,g) for g,s,r in gaps if (s,r) in paths]
        print('reachable',len(paths),'reachableGaps',len(accessible),
              'byRight',dict(Counter(RIGHTS[r] for _,s,r,g in accessible)))
        if accessible:
            length,s,r,g = min(accessible)
            print('shortest',length,s,RIGHTS[r],g,'witness',paths[s,r])
        for r in (0,1,2,3):
            for y in (1,2):
                s = ((0,self.bar),(0,y))
                if (s,r) in paths:
                    print('bar',y,RIGHTS[r],*(F(u[r],self.d) for u in self.prices[s]),
                          'depth',len(paths[s,r]))
        return paths


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('path',type=Path)
    parser.add_argument('--query',nargs=4,type=int,metavar=('A','B','C','D'))
    parser.add_argument('--right',choices=RIGHTS,default='ordinary')
    parser.add_argument('--dice',type=int,nargs=2)
    parser.add_argument('--reserve',type=int)
    args = parser.parse_args()
    audit = Audit(args.path)
    result = audit.verify()
    if args.query:
        a,b,c,d = args.query
        dice = tuple(args.dice) if args.dice else None
        for name,info in audit.policy(((a,b),(c,d)),RIGHTS.index(args.right),
                                      dice,args.reserve).items():
            print(name,info)
        print('reserve after first strict opponent move',audit.n+1)
        raise SystemExit(0)
    audit.opening()
    audit.reachable(result)
    print('verified')
