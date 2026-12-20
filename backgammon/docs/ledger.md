# Research ledger

## 2026-12-20 UTC · Intake

* Baseline 22d04bf, existing checkers files preserved. Four CPU quota, 16 GiB memory, about 30 GiB free disk at intake. CPU-only. No paid infrastructure. Lean 4.19.0, Mathlib pinned to the matching tag. Binary cache gave HTTP 403, building needed modules from source.
* Verified WBGF, USBGF and checker-guide snapshot hashes locally. Publication is by manifest and fetcher because the rule texts retain separate copyrights.
* First targets are all six-point one-player minimum-mean times and two-player win values. Distinguish the objectives. For a first run allow 54,264 boards times 21 roll classes, under 2 GiB and minutes of CPU for single-side generation. The two-checker alternating game has 729 live states. Use exact integer numerators and a common denominator by remaining depth.
* Open issues include full-board reachability, numerical bounds for large slices, formal refinement of compiled code, and money-play integrability.

## 02:43 · Specification and analysis

* Reference kernel and seven Python tests including a 15-turn witness from the opening. A test originally expected a redouble pass at 3-away on a 2 cube to end the match. Corrected the test to 1-away.
* [Theory](theory.md) gives a quantitative stopping proof, finite bounded-payoff saddle argument and an undefined unrestricted-profile expectation (growth 100/81). These are mathematical arguments with executable witness checks. Formal proof status is tracked separately.

## 02:44 · Exact home-board checkpoint

C++ found 54,264 single sides including empty, 9,208,660 distinct per-roll endpoint edges and maximum turn depth 33. Independent Python replay checked 54,263 live minimum-mean rows, 36 one-against-one and 729 up-to-two live win rows. With two sixes each the on-roll win probability is 410592493/544195584. Lean replay pending.

For up to six checkers each, 923²=851,929 live pairs, about 18 million chance classes and less than 200 MB uncompressed text. Budget 5 minutes and <1 GiB for the Python replay. Exact integers, no GPU.

## 02:46 · Six against six

Exact win6 C++ generation 2.812 s, peak 56,320 KiB. Independent verification passed all 851,929 live positions in 41.531 s, 307,840 KiB peak. Time15 C++ generation 1.287 s and 98,856 KiB, Python replay with graph export 8.983 s and 98,856 KiB reported. Measurements by scripts/measure.py in this shared environment. Timing varies under concurrent builds. No source-engine data used.

## 02:47 · First Lean replay and full home-board budget

Lean 4.19.0 kernel checked all 729 win2 Bellman rows using the padded pair game, 45.414 s, peak RSS 4,727,312 KiB. The replay theorem printed no axiom dependencies. Separate soundness bridge under development.

The bounded ordinary equity solver ran 9,012,004 live pairs at n=8 in 0.686 s on up to three threads, peak 41,584 KiB. Plan n=15 with 54,263² live pairs, 4·54,264² bytes mapped, 9,208,660·54,263 endpoint probes, 3 CPU threads and no GPU. Allow 5–30 min generation and up to an hour independent replay (I/O dependent). Scale 2^30−1. Depth ≤66 implies value error ≤33/(2^30−1) points. Checkpoint every five pip strata. A generated multi-GB matrix is local, with code and verification metadata for regeneration in Git.
