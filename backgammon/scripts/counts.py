"""Independent combinatorial baselines. No reachability assumption."""
from math import comb


def all_raw(n):
    return sum(comb(24,i)*comb(24-i,j)*comb(n+1,i+1)*comb(n+1,j+1)
               for i in range(n+1) for j in range(min(24-i,n)+1))


def live(n):
    return all_raw(n)-2*comb(n+25,n)+1


def locked(n):
    # Each side has two at each home point, plus one on the bar.
    # Place any extra checkers among home, middle, bar, off. Use
    # inclusion-exclusion on collisions at the 12 shared middle points.
    k=n-13
    return sum((-1)**i*comb(12,i)*comb(19+k-i,19)**2
               for i in range(min(k,12)+1))


def no_last_turn(n):
    # Previous roller is barred with no back checker in its entry zone.
    # The current roller has no made home point. All such boards are live
    # after explicitly excluding the current roller having finished.
    return sum(comb(6,h)*comb(18,i)*comb(18-i,j)*
               (comb(n-h+1,i+1)-(h==i==0))*comb(n,j+1)
               for h in range(min(6,n)+1) for i in range(min(n-h,18)+1)
               for j in range(min(n-1,18-i)+1))


def race(n):
    return sum(comb(n-1+i,i)*(comb(24-i+n,n)-1) for i in range(1,24))


def home(n):
    return (comb(n+6,6)-1)**2


if __name__=='__main__':
    print('n,all_static,live_static,races,home,mutual_locks,live_unlocked')
    for n in range(1,16):
        print(n,all_raw(n),live(n),race(n),home(n),locked(n),live(n)-locked(n),sep=',')
