"""Tournament checker kernel. Coordinates are distances to off for EACH player."""
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import product
from typing import NamedTuple

Side = tuple[int, ...]  # 0 off, 25 bar
Board = tuple[Side, Side]
DICE = tuple(product(range(1, 7), repeat=2))
OPENING = {(int(a < b), (a, b)): Fraction(1, 30) for a, b in DICE if a != b}


def side(*checkers: int, n: int = 15) -> Side:
    if len(checkers) > n or any(not 1 <= p <= 25 for p in checkers):
        raise ValueError(checkers)
    return (n - len(checkers),) + tuple(checkers.count(i) for i in range(1, 26))


START = (side(*([24]*2 + [13]*5 + [8]*3 + [6]*5)),)*2


def consistent(board: Board, n: int = 15) -> bool:
    """Static invariants, not a test of reachability from START."""
    a, b = board
    return (all(len(x) == 26 and sum(x) == n and min(x) >= 0 for x in board)
            and not any(a[i] and b[25-i] for i in range(1, 25))
            and not (a[0] == b[0] == n)
            and not (a[25] and b[25] and min(a[1:7] + b[1:7]) >= 2))


class Step(NamedTuple):
    die: int
    source: int

    @property
    def target(self):
        return max(0, self.source-self.die)


class Play(NamedTuple):
    steps: tuple[Step, ...]
    result: Board  # still mover first


def singles(board: Board, die: int):
    if die not in range(1, 7):
        raise ValueError(die)
    a, b = board
    far = max((i for i, v in enumerate(a) if v), default=0)
    for p in ([25] if a[25] else range(1, far+1)):
        if not a[p]:
            continue
        q = max(0, p-die)
        if q == 0:
            if far > 6 or (die > p and p != far):
                continue
        elif b[25-q] >= 2:
            continue
        x = list(a)
        x[p] -= 1
        x[q] += 1
        y = b
        if q and b[25-q]:
            hit = list(b)
            hit[25-q] -= 1
            hit[25] += 1
            y = tuple(hit)
        yield Step(die, p), (tuple(x), y)


def plays(board: Board, roll: tuple[int, int]) -> list[Play]:
    """All legal move traces in relative coordinates. A dance is one empty trace."""
    d, e = roll
    if (d, e) not in DICE or any(x[0] == sum(x) for x in board):
        raise ValueError("invalid roll or terminal board")

    def visit(pos, dice, trace):
        stalled = True
        for i in range(len(dice)):
            if i and dice[i] == dice[0]:
                continue
            for step, after in singles(pos, dice[i]):
                stalled = False
                yield from visit(after, dice[:i]+dice[i+1:], trace+(step,))
        if stalled:
            yield Play(trace, pos)

    def priority(play):
        k = len(play.steps)
        return k, play.steps[0].die if k == 1 else 0

    leaves = list(visit(board, (d,)*4 if d == e else roll, ()))
    best = max(map(priority, leaves))
    return [p for p in leaves if priority(p) == best]


def multiplier(loser: Side) -> int:
    return 1 if loser[0] else 3 if any(loser[19:]) else 2


@dataclass(frozen=True)
class Game:
    """Fixed player indices 0,1. away=None means money play. cap=1 is cubeless."""
    board: Board = START
    turn: int = 0
    phase: str = "opening"
    dice: tuple[int, int] | None = None
    cube: int = 1
    owner: int | None = None
    away: tuple[int, int] | None = None
    crawford_used: bool = False
    cap: int | None = None
    jacoby: bool = False
    # Signed points at money terminal, ±1 at match terminal.
    reward: int | None = None

    def __post_init__(self):
        if self.cap is not None and (self.cap <= 0 or self.cap & (self.cap-1)
                                     or self.cube > self.cap):
            raise ValueError("invalid cap")
        if self.cube <= 0 or self.cube & (self.cube-1) or (
                (self.owner is None) != (self.cube == 1)):
            raise ValueError("invalid cube")
        if self.turn not in (0, 1) or self.owner not in (None, 0, 1):
            raise ValueError("invalid player")
        if self.away is not None and (self.jacoby or min(self.away) < 1):
            raise ValueError("invalid match")
        if self.phase not in ("opening", "pre", "response", "roll", "move", "over"):
            raise ValueError("invalid phase")
        if (self.phase == "move") != (self.dice is not None) or (
                self.dice is not None and self.dice not in DICE):
            raise ValueError("invalid dice")
        if (self.phase == "over") != (self.reward is not None):
            raise ValueError("invalid terminal flag")

    @property
    def crawford(self):
        return self.away is not None and not self.crawford_used and min(self.away) == 1

    @property
    def can_double(self):
        return (self.phase == "pre" and self.owner in (None, self.turn) and
                not self.crawford and (self.cap is None or self.cube < self.cap)
                and (self.away is None or self.cube < self.away[self.turn]))

    def chance(self):
        if self.phase == "opening":
            return [(p, replace(self, phase="move", turn=t, dice=d))
                    for (t, d), p in OPENING.items()]
        if self.phase == "roll":
            return [(Fraction(1, 36), replace(self, phase="move", dice=d)) for d in DICE]
        raise ValueError("not chance")

    def _win(self, factor):
        t = self.turn
        points = self.cube * factor
        sign = 1-2*t
        if self.away is None or points >= self.away[t]:
            return replace(self, phase="over", dice=None,
                           reward=sign*(points if self.away is None else 1))
        new = list(self.away)
        new[t] -= points
        return Game(away=tuple(new), crawford_used=self.crawford_used or self.crawford,
                    cap=self.cap)

    def decisions(self):
        """Return player making the decision and a map from actions to states."""
        t = self.turn
        if self.phase == "pre":
            actions = {"roll": replace(self, phase="roll")}
            if self.can_double:
                actions["double"] = replace(self, phase="response")
            return t, actions
        if self.phase == "response":
            return 1-t, {"take": replace(self, phase="roll", cube=2*self.cube, owner=1-t),
                         "pass": self._win(1)}
        if self.phase != "move":
            raise ValueError("not a decision")
        actions = {}
        for steps, (a, b) in plays((self.board[t], self.board[1-t]), self.dice):
            next_game = replace(self, board=(b, a) if t else (a, b))
            if a[0] == sum(a):
                factor = 1 if self.jacoby and self.owner is None else multiplier(b)
                actions[steps] = next_game._win(factor)
            else:
                actions[steps] = replace(next_game, phase="pre", turn=1-t, dice=None)
        return t, actions
