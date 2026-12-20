"""Verify the comparison game's rational Bellman table without using the solver."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
import lzma


def check(v,reason):
    if not v:raise ValueError(reason)


def number(field):
    a,b=field.split('/')
    x=Q(int(a,16),int(b,16))
    check(field==f'{x.numerator:x}/{x.denominator:x}','noncanonical rational')
    return x


def legal_stakes(n,m):
    return [2**j for j in range((max(n,m)-1).bit_length()+1)]


class Table:
    def __init__(self,data):
        header,count,r=data.readline().split()
        self.N=int(count)
        self.r=r=number(r)
        check(header=='TG1' and self.N>=1,'header')
        check(1<=r<=Q(11,10) and 40*r*r+145>=176*r,'parameter')
        self.p=(10*r-7)/(6+6*r)
        self.w=(20-14*r)/(25-4*r)
        check(Q(1,8)<=min(self.p,1-self.p,self.w)<1 and self.w<1,'lotteries')
        self.rows={}
        scores=range(1,self.N+1)
        for a,b in product(scores,repeat=2):
            for spent,c,i,o in product((0,1),legal_stakes(a,b),(0,1),(0,1,2)):
                fields=data.readline().split()
                k=(a,b,spent,c,i,o)
                check(len(fields)==9 and tuple(map(int,fields[:6]))==k,('coverage',k))
                row=tuple(map(number,fields[6:]))
                check(0<=min(row) and max(row)<=1,('range',k))
                self.rows[k]=row
        check(not data.read(1),'trailing bytes')

    def opening(self,a,b,spent):
        if a<=0:return Q(1)
        if b<=0:return Q(0)
        return (self.rows[a,b,spent,1,0,2][0]+self.rows[a,b,spent,1,1,2][0])/2

    def inspect(self,k,j):
        a,b,spent,c,i,o=k
        frozen=spent==0 and min(a,b)==1
        after=int(frozen or spent)
        def award(winner,factor):
            return self.opening(a-(1-winner)*c*factor,b-winner*c*factor,after)
        opt=min if i else max
        against=max if i else min
        moves={}
        if j==1:
            moves['simple']=self.p*award(i,1)+(1-self.p)*award(1-i,1)
            moves['risk']=self.w*award(1-i,3)+(1-self.w)*self.rows[a,b,spent,c,1-i,o][2]
        else:
            moves['advance']=self.rows[a,b,spent,c,1-i,o][(j+1)%3]
        roll=opt(moves.values())
        actions={'roll':roll}
        responses={}
        if not frozen and o in (2,i) and c<(a,b)[i]:
            responses={'pass':award(i,1),'take':self.rows[a,b,spent,2*c,i,1-i][j]}
            actions['double']=against(responses.values())
        return actions,responses,moves

    def verify(self):
        seen=doubles=both=offers=0
        for k,price in self.rows.items():
            a,b,spent,c,i,o=k
            opt=min if i else max
            for j in range(3):
                actions,responses,_=self.inspect(k,j)
                check(opt(actions.values())==price[j],('Bellman',k,j))
                if responses:
                    offers+=1
                    doubles+=actions['double']==price[j]
                    both+=actions['double']==actions['roll']
                seen+=1
            other=self.rows[b,a,spent,c,1-i,1-o if o<2 else 2]
            check(all(x+y==1 for x,y in zip(price,other)),('reflection',k))
            if c==1 and i==0 and o==2:
                check(32*self.N*self.opening(a,b,spent)>=self.r*b-a+Q(1,20),
                      ('finite strategy bound',a,b,spent))
        return seen,offers,doubles,both


def load(path):
    with lzma.open(path,'rt',encoding='ascii') as f:
        return Table(f)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('table')
    p.add_argument('--state',nargs=7,type=int,metavar=('A','B','SPENT','STAKE','ROLLER','OWNER','STAGE'))
    args=p.parse_args()
    book=load(args.table)
    a,b,c,d=book.verify()
    print(f'checked={a} permittedOffers={b} optimalOffers={c} indifference={d} r={book.r}')
    if args.state:
        *k,j=args.state
        if tuple(k) not in book.rows or j not in range(3):p.error('outside the table')
        print('value',book.rows[tuple(k)][j])
        print('opening',book.opening(*k[:3]))
        for label,v in zip(['action','response','roll'],book.inspect(tuple(k),j)):
            for name,q in v.items():print(label,name,q)
