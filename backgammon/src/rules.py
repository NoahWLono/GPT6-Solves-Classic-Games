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
    if (type(n) is not int or n < 1 or len(checkers) > n or
            any(type(p) is not int or not 1 <= p <= 25 for p in checkers)):
        raise ValueError(checkers)
    return (n - len(checkers),) + tuple(checkers.count(i) for i in range(1, 26))


START = (side(*([24]*2 + [13]*5 + [8]*3 + [6]*5)),)*2


def consistent(board: Board, n: int = 15) -> bool:
    """Static invariants, not a test of reachability from START."""
    if (type(n) is not int or n < 1 or not isinstance(board, tuple) or len(board) != 2
            or any(not isinstance(x, tuple) or len(x) != 26 or
                   any(type(c) is not int or c < 0 for c in x) for x in board)):
        return False
    a, b = board
    return (all(sum(x) == n for x in board)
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
    if type(die) is not int or not 1 <= die <= 6:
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
    if (not isinstance(roll, tuple) or roll not in DICE or
            any(type(x) is not int for x in roll)):
        raise ValueError("invalid roll")
    if (not isinstance(board, tuple) or len(board) != 2 or
            not isinstance(board[0], tuple) or
            any(type(c) is not int for c in board[0]) or
            not consistent(board, sum(board[0])) or any(x[0] == sum(x) for x in board)):
        raise ValueError("invalid or terminal board")
    d, e = roll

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
        if not consistent(self.board):
            raise ValueError("invalid board")
        if (type(self.cube) is not int or self.cube <= 0 or self.cube & (self.cube-1) or
                (self.owner is None) != (self.cube == 1)):
            raise ValueError("invalid cube")
        if self.cap is not None and (type(self.cap) is not int or self.cap < self.cube
                                     or self.cap & (self.cap-1)):
            raise ValueError("invalid cap")
        if (type(self.turn) is not int or self.turn not in (0, 1)
                or self.owner is not None and
                (type(self.owner) is not int or self.owner not in (0, 1))):
            raise ValueError("invalid player")
        if type(self.jacoby) is not bool or type(self.crawford_used) is not bool:
            raise ValueError("invalid flag")
        if self.away is None:
            if self.crawford_used:
                raise ValueError("Crawford flag outside match")
        elif (self.jacoby or not isinstance(self.away, tuple) or len(self.away) != 2
              or any(type(a) is not int or a < 1 for a in self.away)
              or self.crawford_used and min(self.away) != 1):
            raise ValueError("invalid match")
        elif self.owner is not None:
            # The last doubler was the current owner's opponent. With
            # at least two offers, the owner made the preceding offer.
            if (self.crawford or self.away[1-self.owner] <= self.cube//2
                    or self.cube >= 4 and self.away[self.owner] <= self.cube//4):
                raise ValueError("impossible match cube")
        if self.phase not in ("opening", "pre", "response", "roll", "move", "over"):
            raise ValueError("invalid phase")
        if self.phase == "opening" and (self.board != START or self.cube != 1):
            raise ValueError("invalid fresh game")
        if self.phase == "response" and not self._eligible:
            raise ValueError("ineligible offer")
        if (self.phase == "move") != (self.dice is not None) or (
                self.dice is not None and (self.dice not in DICE or
                any(type(d) is not int for d in self.dice))):
            raise ValueError("invalid dice")
        if self.phase != "over":
            if self.reward is not None or any(s[0] == 15 for s in self.board):
                raise ValueError("terminal data during play")
        else:
            winner, loser = self.board[self.turn], self.board[1-self.turn]
            if loser[0] == 15 or (winner[0] != 15 and not self._eligible):
                raise ValueError("invalid terminal position")
            factor = (1 if winner[0] != 15 or self.jacoby and self.owner is None
                      else multiplier(loser))
            points = self.cube * factor
            expected = (1-2*self.turn)*(points if self.away is None else 1)
            if (type(self.reward) is not int or self.reward != expected
                    or self.away is not None and points < self.away[self.turn]):
                raise ValueError("invalid reward")

    @property
    def crawford(self):
        return self.away is not None and not self.crawford_used and min(self.away) == 1

    @property
    def _eligible(self):
        return (self.owner in (None, self.turn) and not self.crawford
                and (self.cap is None or self.cube < self.cap)
                and (self.away is None or self.cube < self.away[self.turn]))

    @property
    def can_double(self):
        return self.phase == "pre" and self._eligible

    def chance(self):
        if self.phase == "opening":
            return [(p, replace(self, phase="move", turn=t, dice=d))
                    for (t, d), p in OPENING.items()]
        if self.phase == "roll":
            return [(Fraction(1, 36), replace(self, phase="move", dice=d)) for d in DICE]
        raise ValueError("not chance")

    def _win(self, factor, board=None):
        t = self.turn
        points = self.cube * factor
        sign = 1-2*t
        if self.away is None or points >= self.away[t]:
            return replace(self, board=self.board if board is None else board,
                           phase="over", dice=None,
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
            board = (b, a) if t else (a, b)
            if a[0] == sum(a):
                factor = 1 if self.jacoby and self.owner is None else multiplier(b)
                actions[steps] = self._win(factor, board)
            else:
                actions[steps] = replace(self, board=board, phase="pre", turn=1-t, dice=None)
        return t, actions
