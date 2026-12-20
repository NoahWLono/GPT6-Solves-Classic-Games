"""A reachable nonintegrable strategy profile. See docs/theory.md."""
from fractions import Fraction
from rules import START, DICE, Step, plays, consistent

# Each pair means (die, source). Player 0 starts with the larger opening die.
PREFIX = [
    [(3,8),(2,24)], [(3,8),(6,13)],
    [(3,8),(6,13)], [(3,8),(6,13)],
    [(3,7),(6,13)], [(3,7),(6,13)],
    [(3,7),(6,13)], [(3,7),(6,13)],
    [(5,7),(6,13)], [(5,7),(6,13)],
    [(5,7),(3,6)],  [(5,7),(2,8)],
    [(3,6),(2,8)],  [(3,6),(2,3)],
    [(1,25)]
]


def witness():
    board = START
    for i, trace in enumerate(PREFIX):
        roll = tuple(d for d, p in trace) if len(trace) == 2 else (1, 2)
        wanted = tuple(Step(*s) for s in trace)
        outcomes = [r for moves, r in plays(board, roll) if moves == wanted]
        if len(outcomes) != 1:
            raise AssertionError((i, trace, board))
        board = outcomes[0][::-1]
        if not consistent(board):
            raise AssertionError(i)
    return board


def dance(board):
    return Fraction(sum(plays(board, d)[0].steps == () for d in DICE), 36)


if __name__ == "__main__":
    b = witness()
    print("Player 1 to roll, then player 0", b)
    x, y = dance(b), dance(b[::-1])
    print("dance probabilities", x, y, "two-turn multiplier", 4*x*y)
