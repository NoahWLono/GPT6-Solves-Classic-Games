"""Number of live boards whose forced-pass multiplier can reach one.

Two independent counts for every pair of full home-point counts. Point-by-
point generation uses positive integer weights. The second count is a
coefficient formula with inclusion-exclusion. Costs a few million additions
at n=15. No dice or player policies are sampled.
"""
from collections import defaultdict
from math import comb
from counts import all_raw, live, locked


def insertion(n):
    # Reserve one man on each bar. A uses physical points 1..6 as home.
    d = {(1, 1, 0, 0, False): 1}
    for i in range(1, 25):
        home, away = i <= 6, i >= 19
        nxt = defaultdict(int)
        for (x, y, r, s, bridge), v in d.items():
            nxt[x, y, r, s, bridge] += v
            for z in range(1, n-x+1):
                nxt[x+z, y, r+(home and z >= 2), s, bridge or away] += v
            for z in range(1, n-y+1):
                nxt[x, y+z, r, s+(away and z >= 2), bridge or home] += v
        d = nxt
    total = defaultdict(int)
    for (x, y, r, s, bridge), v in d.items():
        # Unassigned checkers on each side are split between off and bar.
        total[r, s, bridge] += (n-x+1)*(n-y+1)*v
    return total


def coefficient(n, r, s, restricted):
    """If restricted, forbid either player from having men on 19..24."""
    u, v = n-1-2*r, n-1-2*s
    total = 0
    for a in range(7-r):
        for b in range(7-s):
            f = 14+r+(0 if restricted else 6-s-b)
            g = 14+s+(0 if restricted else 6-r-a)
            for k in range(min(12, u-a, v-b)+1):
                total += ((-1)**k * comb(6-r, a)*comb(6-s, b)*comb(12, k) *
                          comb(f+u-a-k-1, u-a-k)*comb(g+v-b-k-1, v-b-k))
    return total * comb(6, r)*comb(6, s)


def previous(n):
    """Live unlocked boards with at least one checker of roller A barred."""
    out = 0
    for i in range(min(n-1,24)+1):
        for j in range(min(n,24-i)+1):
            out += (comb(24, i)*comb(24-i, j)*comb(n, i+1) *
                    (comb(n+1, j+1)-(j == 0)))
    return out - locked(n)


def census(n):
    dp = insertion(n)
    total = 0
    critical = [0]*2
    larger = [0]*2
    if n == 15:
        print("r s total bridge")
    for r in range(7):
        for s in range(7):
            raw = coefficient(n, r, s, False)
            no = coefficient(n, r, s, True)
            inside = dp[r,s,True]
            if raw != dp[r,s,False]+inside or no != dp[r,s,False]:
                raise ArithmeticError((n,r,s,raw,no,inside))
            total += raw
            if r*s == 36:
                if raw != locked(n):
                    raise ArithmeticError(("lock", n, raw))
                continue
            if r*s < 18 or raw == 0:
                continue
            if n == 15:
                print(r, s, raw, inside)
            acc = critical if r*s == 18 else larger
            acc[0] += raw
            acc[1] += inside
    if total != all_raw(n-1):
        raise ArithmeticError(("total", n, total))
    return (live(n)-locked(n),previous(n),total-locked(n),*critical,*larger)


if __name__ == "__main__":
    rows = [census(n) for n in range(1, 16)]
    print("n live_unlocked roller_bar both_bar unit unit_bridge larger larger_bridge")
    for k, row in enumerate(rows, 1):
        print(k, *row)
