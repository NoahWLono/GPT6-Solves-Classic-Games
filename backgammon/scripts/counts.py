"""Independent combinatorial baselines. No reachability assumption."""
from math import comb


def all_raw(n):
    return sum(comb(24,i)*comb(24-i,j)*comb(n+1,i+1)*comb(n+1,j+1)
               for i in range(n+1) for j in range(min(24-i,n)+1))


def live(n):
    return all_raw(n)-2*comb(n+25,n)+1


def race(n):
    return sum(comb(n-1+i,i)*(comb(24-i+n,n)-1) for i in range(1,24))


def home(n):
    return (comb(n+6,6)-1)**2


if __name__=='__main__':
    print('n,all_static,live_static,races,home')
    for n in range(1,16):
        print(n,all_raw(n),live(n),race(n),home(n),sep=',')
