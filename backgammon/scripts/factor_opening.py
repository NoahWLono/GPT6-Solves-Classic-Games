"""Publish small opening extracts from a replayed original-checker pair."""
from contextlib import closing
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json
import sys
from factor_query import PackedPolicy
from policy import trace_text


def opening(db):
    start = tuple(range(25-db.n, 25))
    if db.mode != "contact":
        raise ValueError("no original-checker table")
    out = dict(start=start, rolls=[], conditional=None)
    l = h = Q(0)
    for d, e in combinations(range(1, 7), 2):
        i, t, (u, v) = db.choice(start, start, (d, e))
        choices = db.endpoints(start, start, (d, e))
        reverse = db.endpoints(start, start, (e, d))
        if choices.keys() != reverse.keys():
            raise ValueError('rolled order')
        rivals = []
        for j, tr in choices.items():
            a, b = db.value(j)
            if i != j and -a > u:
                raise ValueError(('unproved opening choice', d, e))
            rivals.append(dict(id=j, play=trace_text(tr), interval=[str(-b), str(-a)]))
        out['rolls'].append(dict(dice=[d, e], selected=i, play=trace_text(t),
                                 interval=[str(u), str(v)], endpoints=rivals))
        l, h = l+u, h+v
        print(f"{e}-{d}  {trace_text(t):22s}  {float((u+v)/2):+.14f}  {len(choices):2d} endpoints")
    if db.opening() != (l/15, h/15):
        raise ValueError('opening mismatch')
    out['conditional'] = [str(l/15), str(h/15)]
    print('conditional equity', *out['conditional'])
    return json.dumps(out, indent=2)+'\n'


if __name__ == '__main__':
    with closing(PackedPolicy(sys.argv[1])) as db:
        text = opening(db)
    path = Path(sys.argv[2])
    if len(sys.argv) == 4 and sys.argv[3] == '--write':
        path.write_text(text)
    elif text != path.read_text():
        raise ValueError('different opening extract')
