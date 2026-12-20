"""Check the cooperative 24-turn prefix to a five-point bar standoff."""
from rules import START,plays,side,consistent,Step

both=lambda trace:[trace,trace]
path=(both([(6,24),(5,18)])+
      [[(6,24),(5,18)],[(6,24),(4,18)]]+
      both([(6,13),(5,13)])*2+
      [[(3,13),(2,10)],[(3,13),(5,13)]]+
      both([(4,6),(5,6)])*2+
      both([(4,7),(5,8)])+
      both([(4,8),(3,8)])*2+
      [[(2,13),(4,13)],[(6,25),(1,10)],[(6,25),(5,11)],[(6,25)]])
target=side(1,1,2,2,3,3,4,4,5,5,7,8,9,19,25)
if __name__=='__main__':
    board=START
    for j,tr in enumerate(path,1):
        dice=tuple(t[0] for t in tr) if len(tr)==2 else (6,1)
        p=tuple(Step(*t) for t in tr)
        options=dict(plays(board,dice))
        if p not in options:raise ValueError((j,p,board))
        after=options[p]
        board=after[1],after[0]
        if not consistent(board):raise ValueError(j)
        print(j,dice,' '.join(f'{a.source}/{a.target}' for a in p),'bar',board[0][25],board[1][25])
    if board!=(target,target):raise ValueError(board)
    print('symmetric, one on each bar, five made points, only sixes enter')
