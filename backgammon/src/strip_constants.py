"""Prove the response thresholds at the one-checker limit for every m.

Uses the rational root bracket and signed-free coefficient evaluations.
The separately replayed tables determine the exact algebraic constants.
No numerical matching decision uses a floating point calculation.
"""
from fractions import Fraction as Q
from pathlib import Path
import argparse
from collections import Counter

from check_strip_profiles import Band, POWERS
from check_post_rate import Independent
from check_post_family import Grid, plan
from check_mini import check, positions


def data(root, folder, file):
    rate = Independent(root/'post1.rate.xz')
    poly = list(map(int, (root/'post1.poly').read_text().split()))
    check(poly == rate.verify(), 'root polynomial')
    lo, hi = Q(rate.a,rate.q), Q(rate.b,rate.q)
    cfg = plan(root/'postfamily')
    final = Grid(root/'postfamily'/cfg['tail'], window=cfg['window'])
    post,craw = final.verify()
    opening = [Q(int(n,16),int(d,16)) for label,n,d in
               (row.split() for row in file.read_text().splitlines())]
    check(opening[:5] == [Q(n,30*final.d) for n in post], 'boundary weights')
    check(opening == Band(folder,1,rate).verify(), 'recompute unit opening')
    b2,b3 = opening[5:7]
    check(b2 > 0 and b3 > 0, 'missing leader weights')
    B = b3/b2
    crown = [Q(u,30*final.d) for u in craw]
    check(all(x >= 0 for x in crown) and sum(crown) == Q(1,2), 'Crawford coefficients')
    def evaluate(v,t):
        return sum(a*t**j for j,a in zip(POWERS,v,strict=True))
    C1,C2 = evaluate(crown,lo),evaluate(crown,hi)
    check(0 < C1 <= C2 < 1, 'Crawford limit')
    slopes = [q*j for q,j in zip(opening[:5],POWERS,strict=True)]
    mu1,mu2 = evaluate(slopes,lo),evaluate(slopes,hi)
    two = Band(folder,2,rate)
    two.verify()
    reply = {}
    margins = []
    for p in positions:
        v = [Q(y, two.d) for y in two.db[1,1,p][:5]]
        x,y = evaluate(v,lo**2),evaluate(v,hi**2)
        if x == 0:
            check(p[0] <= 3 and y == 0, p)
            reply[p] = None
        else:
            # At an even opposing score m = 2k+2 the limiting price
            # of declining the leader's centered offer is C/(1+kBC).
            # Take exactly when k is above (1/x - 1/C) / B.
            lower = (1/y - 1/C1) / B
            upper = (1/x - 1/C2) / B
            cut = max(0, int(upper//1)+1)
            check(upper < cut and (cut == 0 or cut-1 < lower), ('ambiguous threshold',p))
            margins.append(min(cut-upper,lower-cut+1) if cut else cut-upper)
            reply[p] = cut
    return (C1,C2), (mu1,mu2), (b2/mu2,b2/mu1), B, reply, min(margins)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('folder', type=Path)
    ap.add_argument('file', type=Path)
    ap.add_argument('csv', type=Path)
    ap.add_argument('--root', type=Path, default=Path('certs'))
    a = ap.parse_args()
    C, mu, A, B, reply, gap = data(a.root,a.folder,a.file)
    lines = ['leader_on_roll,trailer,first_take_k']
    for (p,q),k in reply.items():
        lines.append(f'{p},{q},{"never" if k is None else k}')
    a.csv.write_text(''.join(s+'\n' for s in lines))
    last = max(k for k in reply.values() if k is not None)
    print('approximate C mu A B',*(float(u) for u in (C[0],mu[0],A[0],B)))
    print('reply categories',Counter('never' if k is None else 'always' if not k else 'changes'
                                     for k in reply.values()))
    print('largest first take k',last,'boards',[p for p,k in reply.items() if k == last][:10])
    print('minimum separation from decision threshold, billionths', int(gap*10**9))
    for k in range(5):
        print('m',2*k+2,'eventual takes',sum(c is not None and k>=c for c in reply.values()))


if __name__ == '__main__':
    main()
