"""Cooperative path to the symmetric 12,14,15 rear-checker candidate."""
from rules import START,plays,side,consistent,Step

path=[
    [(5,8),(4,8)],[(6,24),(1,18)],
    [(5,25),(4,20)],[(3,17),(6,24)],
    [(6,24),(4,18)],[(3,18),(5,13)],
    [(6,24),(3,18)],[(6,13),(5,13)],
    [(6,13),(5,13)],[(2,8),(5,8)],
    [(6,13),(5,13)],[(4,8),(3,8)],
    [(4,7),(3,8)],[(4,8),(2,7)],
    [(2,7),(4,8)],[(5,6),(4,6)],
    [(5,6),(4,6)],[(5,6),(3,6)],
    [(5,6),(4,6)],[(1,13),(4,6)],
    [(6,25),(4,16)],[(6,25)]]

target=side(1,1,2,2,3,3,4,4,5,5,12,14,15,19,25)

if __name__=='__main__':
    board=START
    for j,tr in enumerate(path,1):
        dice=tuple(t[0] for t in tr) if len(tr)==2 else (6,1)
        z=tuple(Step(*t) for t in tr)
        options=dict(plays(board,dice))
        if z not in options:raise ValueError((j,z,board))
        after=options[z]
        board=after[1],after[0]
        if not consistent(board):raise ValueError(j)
        print(j,dice,' '.join(f'{a.source}/{a.target}' for a in z),'bar',board[0][25],board[1][25])
    if board!=(target,target):raise ValueError(board)
    print('symmetric, one on each bar, five made points, only sixes enter')
