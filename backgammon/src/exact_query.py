"""Read a verified two-checker certificate, expanding only dependencies."""
from argparse import ArgumentParser
from contextlib import closing
import mmap
from struct import unpack_from

from check_system import DICE,DOUBLES,OTHERS,display,require
from query import parse
from policy import Policy,trace_text


class Exact:
    def __init__(self,mode):
        single=mode=='single'
        tag='-single' if single else ''
        self.policy=Policy(2,f'build/{mode}2.audit',mode)
        self.row={}
        with open(f'build/chosen{tag}2.bin','rb') as f:
            self.selected=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
        for offset in range(0,len(self.selected),88):
            self.row[unpack_from('<I',self.selected,offset)[0]]=offset+4
        with open(f'build/points-system{tag}2.bin','rb') as f:
            self.data=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
        header,q,w=unpack_from('<4sII',self.data)
        require(header==b'DS2A' and len(self.data)==12+w+q*(4+w),'certificate')
        self.width=w
        self.den=int.from_bytes(self.data[12:12+w],'little')
        self.core={v:12+w+4*q+w*i for i,v in enumerate(unpack_from(f'<{q}I',self.data,12+w))}
        self.cache={i:-self.den*(1 if single else i+1) for i in range(3)}
        self.active=set()

    def close(self):
        self.data.close()
        self.selected.close()
        self.policy.close()

    def children(self,i):
        return unpack_from('<21I',self.selected,self.row[i])

    def num(self,i):
        if i in self.cache:return self.cache[i]
        require(i not in self.active,'remaining cycle')
        if i in self.core:
            p=self.core[i]
            n=int.from_bytes(self.data[p:p+self.width],'little',signed=True)
        else:
            self.active.add(i)
            a=self.children(i)
            total=sum(self.num(a[k]) for k in DOUBLES)+2*sum(self.num(a[k]) for k in OTHERS)
            n,r=divmod(-total,36)
            require(r==0,'nonintegral value')
            self.active.remove(i)
        self.cache[i]=n
        return n

    def query(self,x,y,dice,path):
        i=self.policy.index(x,y)
        if not dice:
            display('pre-roll',self.num(i),self.den,path)
            return
        j,tr,_=self.policy.choice(x,y,dice)
        require(j==self.children(i)[DICE.index(tuple(sorted(dice)))],'selection mismatch')
        optimal=self.num(j)
        opts=self.policy.endpoints(x,y,dice)
        require(all(optimal<=self.num(k) for k in opts),'profitable deviation')
        print('play',trace_text(tr),'equally optimal endpoints',sum(optimal==self.num(k) for k in opts))
        display('after dice',-optimal,self.den,path)

    def opening(self,path):
        require(self.policy.mode=='contact','no fresh opening with thirteen off')
        i=self.policy.index((23,24),(23,24))
        row=self.children(i)
        display('23,24 conditional opener',-sum(self.num(row[k]) for k in OTHERS),15*self.den,path)


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('mode',choices=['contact','single'])
    ap.add_argument('roller',nargs='?')
    ap.add_argument('other',nargs='?')
    ap.add_argument('--opening',action='store_true')
    ap.add_argument('--dice',type=int,nargs=2)
    ap.add_argument('--export')
    args=ap.parse_args()
    with closing(Exact(args.mode)) as db:
        if args.opening and not (args.roller or args.other or args.dice):db.opening(args.export)
        elif args.roller and args.other and not args.opening:
            db.query(parse(args.roller),parse(args.other),tuple(args.dice or ()),args.export)
        else:ap.error('supply either two sides or --opening')
        print('expanded',len(db.cache)-3,'live values')
