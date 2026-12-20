# Research ledger

## 2026-12-20 UTC · Intake

* Baseline 22d04bf, existing checkers files preserved. Four CPU quota, 16 GiB memory, about 30 GiB free disk at intake. CPU-only. No paid infrastructure. Lean 4.19.0, Mathlib pinned to the matching tag. Binary cache gave HTTP 403, building needed modules from source.
* Verified WBGF, USBGF and checker-guide snapshot hashes locally. Publication is by manifest and fetcher because the rule texts retain separate copyrights.
* First targets are all six-point one-player minimum-mean times and two-player win values. Distinguish the objectives. For a first run allow 54,264 boards times 21 roll classes, under 2 GiB and minutes of CPU for single-side generation. The two-checker alternating game has 729 live states. Use exact integer numerators and a common denominator by remaining depth.
* Open issues include full-board reachability, numerical bounds for large slices, formal refinement of compiled code, and money-play integrability.

## 02:43 · Specification and analysis

* Reference kernel and seven Python tests including a 15-turn witness from the opening. A test originally expected a redouble pass at 3-away on a 2 cube to end the match. Corrected the test to 1-away.
* [Theory](theory.md) gives a quantitative stopping proof, finite bounded-payoff saddle argument and an undefined unrestricted-profile expectation (growth 100/81). These are mathematical arguments with executable witness checks. Formal proof status is tracked separately.
