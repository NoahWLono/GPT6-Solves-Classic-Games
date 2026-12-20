# GPT6 Solves Classic Games

[Project 02 · Double Six (backgammon)](backgammon/) is an independent research programme in progress.

**Project 01: English draughts (American checkers, 8×8).**

**Status: work in progress, development stopped December 17, 2026. No full strong solution was obtained.**

This is a research repository, not a claim that standard checkers is strongly solved. The [Schaeffer et al. result](https://doi.org/10.1126/science.1144079) guarantees a draw with perfect play from the standard opening. The goal here is a reproducible, Lean-certified result from every legal game state under an explicitly stated ruleset.

| Artifact | What it establishes |
| --- | --- |
| [Retrograde.lean](lean/Retrograde.lean) | A ranked certificate implies game-theoretic W/L/D classification for every vertex of the modeled arena. |
| [Verifier.lean](lean/Verifier.lean) | A Boolean certificate scan implies the theorem's hypotheses, given proven enumeration coverage. |
| [TwoKings.lean](lean/TwoKings.lean) | Independent Lean move generation and a kernel-replayed certificate for the board-only endgame with one king per side: 992 normalized boards, 230 wins, 108 losses, 654 draws. |
| [Board and declarative rule relation](lean/RuleSpec.lean) | Lean proves membership in the move generator is equivalent to the declarative turn predicate, including compulsory capture and no capture truncation. |
| [History and evaluator](lean/Exact.lean) | Lean proves termination, outcome correctness and an optimal move for the modeled game, using an exhaustive evaluator. It has **not** been evaluated across the full game or made practical at that scale. |
| [Fresh transfer](lean/FreshTransfer.lean) | Certified board draws survive arbitrary history; certified decisive ranks below the quiet cap transfer to fresh history. |
| [C++ tablebase](checkers/tablebase.cpp) | Independent generation and runtime validation for 14,722,180 board states with one to four pieces. Separate compiled Lean certificate replay also covers this domain. |
| [Technical report (PDF)](paper/checkers-wip.pdf) · [LaTeX](paper/main.tex) | Scope, certificate, reproducible results, and missing steps. |

All 44 two-sided five-piece material signatures passed compiled Lean replay (278,901,616 board-and-turn pairs), as did the first two six-piece slices (21,748,608 pairs). These are board-only results, not classifications of every legal draw-claim history. The history-sensitive proofs and small fixtures are included separately. See the [artifact inventory](docs/artifacts.md) for the generated tables retained outside Git.

The C++ program and the initial Lean two-king benchmark implement a **board-only** baseline: no options to claim a draw based on previous moves. The graph labels infinite play as a draw. The baseline includes synthetic terminal boards with only one side present and makes no claim to enumerate only start-reachable boards. A rank is the solver's number of plies to a decisive terminal under its prescribed fastest win / slowest loss choices. An infinite-play draw gets rank zero by convention.

## Reproduce

Install a C++20 compiler, GNU Make, and Lean 4.19.0 (an Elan install will use the pinned `lean-toolchain` file).

```sh
make test       # rebuild and compare up to three pieces
make big-test   # compare the four-piece baseline; more RAM required
make proof      # rules, proof checker, history and evaluator, and executable fixtures
make crosscheck # compare all 992 independent two-king outcomes, not just totals
make bridge     # optional: kernel-check all two-king successor sets (slow)
make paper      # needs Tectonic
```

Query a three-piece table using a 32-character board string. Squares run across the playable squares on each row, starting in the top row. Use `r/R` and `w/W` for red and white men/kings; `.` for empty. Red moves toward the bottom, white toward the top. The side-to-move argument is `r` or `w`.

```sh
build/tablebase 3 r 'R....w..........................'
```

The printed successors are boards, not square-by-square move sequences. Each represents a full legal turn.

## Portable certificate replay

`make replay` builds a separate native executable from Lean, replays the
three-piece certificate, and tests malformed data. `make replay-four` and
`make replay-five-kings` exercise larger slices. `make replay-mixed`
checks a first promotion-dependent five-piece slice using those two
already-checked boundary tables. Set both `LEAN` and `LEANC` if the pinned
toolchain is not on PATH. See [wire format and measured evidence](docs/wire-certificate.md).
The larger native runs do not replace kernel replay, and none is the full game.

## What is missing

- Review the [WCDF move and draw-claim rules](https://wcdf.net/rules/rules_of_checkers_english.pdf) against the current formal model; the theorem is about that model, not about administrative or referee discretion. The complete-log equivalence and optimal-move lifting are proved in FullExact.lean; validate the rules interpretation independently.
- Use a separately verified toolchain for enumerating material slices and checking streaming certificates. Connect the optimized solver to the proof by checking actual certificates, not by trusting its implementation or its aggregate counts.
- Solve all remaining material strata and prove coverage, including unusual legal states and claim histories. Compute is not yet allocated for that stage.

See [rules and scope notes](docs/rules-and-scope.md) for the useful distinction between a board with fresh history and the same board inside a game.
