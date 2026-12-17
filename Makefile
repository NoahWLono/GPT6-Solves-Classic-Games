CXX ?= c++
CXXFLAGS ?= -std=c++20 -O3 -Wall -Wextra -Wpedantic
LEAN ?= lean
LEANC ?= leanc
MIXED_RED_KINGS ?= 0

.PHONY: all test big-test proof bridge crosscheck wire-native replay replay-four replay-five-kings mixed-native replay-mixed replay-mixed-all replay-clock replay-clock-witness replay-mixed-clock-witness audit-dependency-index paper clean
all: test proof

build/tablebase: checkers/tablebase.cpp
	mkdir -p build
	$(CXX) $(CXXFLAGS) $< -o $@

test: build/tablebase
	build/tablebase 3 > build/baseline-3.txt
	diff -u checkers/baseline-3.txt build/baseline-3.txt

big-test: build/tablebase
	build/tablebase 4 > build/baseline-4.txt
	diff -u checkers/baseline-4.txt build/baseline-4.txt

proof:
	cd lean && LEAN_PATH=. $(LEAN) -o Retrograde.olean Retrograde.lean
	cd lean && LEAN_PATH=. $(LEAN) -o Verifier.olean Verifier.lean
	cd lean && LEAN_PATH=. $(LEAN) -o TwoKings.olean TwoKings.lean
	cd lean && LEAN_PATH=. $(LEAN) -o FrozenCheck.olean FrozenCheck.lean
	cd lean && LEAN_PATH=. $(LEAN) -o Board.olean Board.lean
	cd lean && LEAN_PATH=. $(LEAN) -o History.olean History.lean
	cd lean && LEAN_PATH=. $(LEAN) -o Trace.olean Trace.lean
	cd lean && LEAN_PATH=. $(LEAN) -o Potential.olean Potential.lean
	cd lean && LEAN_PATH=. $(LEAN) -o Progress.olean Progress.lean
	cd lean && LEAN_PATH=. $(LEAN) -o CaptureSpec.olean CaptureSpec.lean
	cd lean && LEAN_PATH=. $(LEAN) -o RuleSpec.olean RuleSpec.lean
	cd lean && LEAN_PATH=. $(LEAN) -o MaterialSlices.olean MaterialSlices.lean
	cd lean && LEAN_PATH=. $(LEAN) -o RankedEval.olean RankedEval.lean
	cd lean && LEAN_PATH=. $(LEAN) -o HistoryRefinement.olean HistoryRefinement.lean
	cd lean && LEAN_PATH=. $(LEAN) -o FreshTransfer.olean FreshTransfer.lean
	cd lean && LEAN_PATH=. $(LEAN) -o ClockTransfer.olean ClockTransfer.lean
	cd lean && LEAN_PATH=. $(LEAN) -o LiveHistoryCut.olean LiveHistoryCut.lean
	cd lean && LEAN_PATH=. $(LEAN) -o RankCut.olean RankCut.lean
	cd lean && LEAN_PATH=. $(LEAN) -o Exact.olean Exact.lean
	cd lean && LEAN_PATH=. $(LEAN) -o ClockRules.olean ClockRules.lean
	cd lean && LEAN_PATH=. $(LEAN) -o ExactTwoKings.olean ExactTwoKings.lean
	cd lean && LEAN_PATH=. $(LEAN) -o TraceArena.olean TraceArena.lean
	cd lean && LEAN_PATH=. $(LEAN) -o FullExact.olean FullExact.lean
	cd lean && LEAN_PATH=. $(LEAN) -o HistoryFixture.olean HistoryFixture.lean
	cd lean && LEAN_PATH=. $(LEAN) -o HistoryOutcome.olean HistoryOutcome.lean
	cd lean && LEAN_PATH=. $(LEAN) -o HistoryDominance.olean HistoryDominance.lean
	cd lean && LEAN_PATH=. $(LEAN) -o HistoryDominanceFixture.olean HistoryDominanceFixture.lean
	cd lean && LEAN_PATH=. $(LEAN) -o ClockBoundaryFixture.olean ClockBoundaryFixture.lean
	cd lean && LEAN_PATH=. $(LEAN) -o Wire.olean Wire.lean
	cd lean && LEAN_PATH=. $(LEAN) -o WireCoverage.olean WireCoverage.lean
	cd lean && LEAN_PATH=. $(LEAN) -o PackedBounds.olean PackedBounds.lean
	cd lean && LEAN_PATH=. $(LEAN) -o RestrictedReplay.olean RestrictedReplay.lean
	cd lean && LEAN_PATH=. $(LEAN) -o WireMixed.olean WireMixed.lean
	cd lean && LEAN_PATH=. $(LEAN) -o WireTwoMan.olean WireTwoMan.lean
	cd lean && LEAN_PATH=. $(LEAN) -o WireSameMen.olean WireSameMen.lean
	cd lean && LEAN_PATH=. $(LEAN) -o WireMultiMen.olean WireMultiMen.lean
	cd lean && LEAN_PATH=. $(LEAN) -o FlatWire.olean FlatWire.lean
	cd lean && LEAN_PATH=. $(LEAN) -o WireSixKings.olean WireSixKings.lean
	cd lean && LEAN_PATH=. $(LEAN) -o DenseRank.olean DenseRank.lean
	cd lean && LEAN_PATH=. $(LEAN) -o WireDense.olean WireDense.lean
	cd lean && LEAN_PATH=. $(LEAN) -o WireClock.olean WireClock.lean
	cd lean && LEAN_PATH=. $(LEAN) -o ClockSlice.olean ClockSlice.lean
	cd lean && LEAN_PATH=. $(LEAN) -o ClockSupport.olean ClockSupport.lean
	cd lean && LEAN_PATH=. $(LEAN) -o TwoManFresh.olean TwoManFresh.lean
	cd lean && LEAN_PATH=. $(LEAN) -o SixKingFresh.olean SixKingFresh.lean
	cd lean && LEAN_PATH=. $(LEAN) -o LiveSupport.olean LiveSupport.lean
	cd lean && LEAN_PATH=. $(LEAN) -o GuardedExact.olean GuardedExact.lean
	cd lean && LEAN_PATH=. $(LEAN) -o LiveHistoryFixture.olean LiveHistoryFixture.lean
	cd lean && LEAN_PATH=. $(LEAN) --run ExactCLI.lean

bridge: proof
	cd lean && LEAN_PATH=. $(LEAN) TwoKingBridge.lean

crosscheck: proof build/tablebase
	mkdir -p build
	cd lean && LEAN_PATH=. $(LEAN) --run TwoKings.lean -- --dump > ../build/two-kings-lean.csv
	build/tablebase --two-kings > build/two-kings-cpp.csv
	diff -u build/two-kings-lean.csv build/two-kings-cpp.csv

WIRE_MODULES := Retrograde Verifier Board Wire WireCoverage WireCLI

wire-native:
	mkdir -p build/wire-native
	set -e; cd lean; export LEAN_PATH=.; for m in $(WIRE_MODULES); do \
	  $(LEAN) -o "$$m.olean" -c "../build/wire-native/$$m.c" "$$m.lean"; \
	  $(LEANC) -O3 -c "../build/wire-native/$$m.c" -o "../build/wire-native/$$m.o"; \
	done
	$(LEANC) -O3 -o build/wire-native/check-coverage $(addprefix build/wire-native/,$(addsuffix .o,$(WIRE_MODULES)))

replay: build/tablebase wire-native
	build/tablebase 2 --certificate build/certificate-2.bin
	build/tablebase 3 --certificate build/certificate-3.bin
	build/wire-native/check-coverage build/certificate-3.bin
	python3 checkers/tamper_test.py build/wire-native/check-coverage build/certificate-2.bin

replay-four: build/tablebase wire-native
	build/tablebase 4 --certificate build/certificate-4.bin
	build/wire-native/check-coverage build/certificate-4.bin

replay-five-kings: build/tablebase wire-native
	build/tablebase --five-kings build/certificate-5k.bin
	build/wire-native/check-coverage build/certificate-5k.bin

mixed-native: wire-native
	set -e; cd lean; export LEAN_PATH=.; for m in WireMixed WireMixedCLI; do \
	  $(LEAN) -o "$$m.olean" -c "../build/wire-native/$$m.c" "$$m.lean"; \
	  $(LEANC) -O3 -c "../build/wire-native/$$m.c" -o "../build/wire-native/$$m.o"; \
	done
	$(LEANC) -O3 -o build/wire-native/check-mixed $(addprefix build/wire-native/,$(addsuffix .o,$(filter-out WireCLI,$(WIRE_MODULES)) WireMixed WireMixedCLI))
# Verify the two dependency files separately before either replay target.
# MIXED_RED_KINGS is the number of additional red kings (0 through 3).
replay-mixed: build/tablebase mixed-native
	build/tablebase --one-man-slice build/certificate-4.bin build/certificate-5k.bin build/certificate-5m-r$(MIXED_RED_KINGS).bin $(MIXED_RED_KINGS)
	build/wire-native/check-mixed build/certificate-4.bin build/certificate-5k.bin build/certificate-5m-r$(MIXED_RED_KINGS).bin

replay-mixed-all: build/tablebase mixed-native
	set -e; for r in 0 1 2 3; do \
	  build/tablebase --one-man-slice build/certificate-4.bin build/certificate-5k.bin build/certificate-5m-r$$r.bin $$r; \
	  build/wire-native/check-mixed build/certificate-4.bin build/certificate-5k.bin build/certificate-5m-r$$r.bin; \
	done

CLOCK_MODULES := Retrograde Verifier Board Wire WireCoverage History HistoryRefinement FreshTransfer ClockTransfer Potential Progress WireClock WireClockCLI

replay-clock: build/tablebase
	mkdir -p build/clock-native
	set -e; cd lean; export LEAN_PATH=.; for m in $(CLOCK_MODULES); do \
	  $(LEAN) -o "$$m.olean" -c "../build/clock-native/$$m.c" "$$m.lean"; \
	  $(LEANC) -O3 -c "../build/clock-native/$$m.c" -o "../build/clock-native/$$m.o"; \
	done
	$(LEANC) -O3 -o build/clock-native/check $(addprefix build/clock-native/,$(addsuffix .o,$(CLOCK_MODULES)))
	build/tablebase 4 --clock-summary build/certificate-4-clock.bin
	build/clock-native/check build/certificate-4-clock.bin

replay-clock-witness: build/tablebase
	build/tablebase 4 --clock-witness build/clock-witness-109.csv
	cd lean && LEAN_PATH=. $(LEAN) --run ClockWitnessCLI.lean ../build/clock-witness-109.csv

# First verify the CHK1, CHK2 and 2:2 CHK5 inputs independently.
WITNESS_MODULES := $(filter-out WireClockCLI,$(CLOCK_MODULES)) LiveHistoryCut ClockWitnessCLI

.PHONY: clock-witness-native replay-two-man-clock-witness
clock-witness-native:
	mkdir -p build/witness-native
	set -e; cd lean; export LEAN_PATH=.; for m in $(WITNESS_MODULES); do \
	  $(LEAN) -o "$$m.olean" -c "../build/witness-native/$$m.c" "$$m.lean"; \
	  $(LEANC) -O3 -c "../build/witness-native/$$m.c" -o "../build/witness-native/$$m.o"; \
	done
	$(LEANC) -O3 -o build/witness-native/check $(addprefix build/witness-native/,$(addsuffix .o,$(WITNESS_MODULES)))

replay-mixed-clock-witness: build/tablebase clock-witness-native
	build/tablebase --mixed-clock-witness build/certificate-4.bin build/certificate-5k.bin build/certificate-5m-r2.bin build/clock-witness-147.csv
	build/witness-native/check build/clock-witness-147.csv

# Verify the four, five-king, two one-man, and seed certificates first.
replay-two-man-clock-witness: build/tablebase clock-witness-native
	build/tablebase --two-man-clock-witness build/certificate-4.bin build/certificate-5k.bin build/certificate-5m.bin build/certificate-5m-w3.bin build/certificate-5m-two-seed.bin build/clock-witness-two-man.csv
	build/witness-native/check build/clock-witness-two-man.csv

# CHIX is a local acceleration cache, not proof data. Retain original CHK inputs.
audit-dependency-index:
	set -e; for d in 4 5k 5m-r2; do \
	  python3 checkers/dependency_index.py build "build/certificate-$$d.bin" "build/index-$$d.bin"; \
	  python3 checkers/dependency_index.py audit "build/certificate-$$d.bin" "build/index-$$d.bin"; \
	done


paper:
	mkdir -p build
	cd paper && tectonic --outdir ../build main.tex

clean:
	rm -rf build
	rm -f lean/*.olean lean/*.ilean

# A CHK6 family is generated independently; mirror comparisons are supplementary.
.PHONY: replay-mixed-white-all
replay-mixed-white-all: build/tablebase mixed-native
	set -e; for r in 0 1 2 3; do \
	  build/tablebase --white-man-slice build/certificate-4.bin build/certificate-5k.bin build/certificate-5m-w$$r.bin $$r; \
	  build/wire-native/check-mixed build/certificate-4.bin build/certificate-5k.bin build/certificate-5m-w$$r.bin; \
	done

.PHONY: two-man-native replay-two-man-seed
two-man-native: mixed-native
	set -e; cd lean; export LEAN_PATH=.; for m in WireTwoMan WireTwoManCLI; do \
	  $(LEAN) -o "$$m.olean" -c "../build/wire-native/$$m.c" "$$m.lean"; \
	  $(LEANC) -O3 -c "../build/wire-native/$$m.c" -o "../build/wire-native/$$m.o"; \
	done
	$(LEANC) -O3 -o build/wire-native/check-two-man $(addprefix build/wire-native/,$(addsuffix .o,$(filter-out WireCLI,$(WIRE_MODULES)) WireMixed WireTwoMan WireTwoManCLI))

# First replay the four-piece table, red r0, and white w3.
replay-two-man-seed: build/tablebase two-man-native
	build/tablebase --two-man-seed build/certificate-4.bin build/certificate-5m.bin build/certificate-5m-w3.bin build/certificate-5m-two-seed.bin
	build/wire-native/check-two-man build/certificate-4.bin build/certificate-5m.bin build/certificate-5m-w3.bin build/certificate-5m-two-seed.bin
	python3 checkers/two_man_tamper_test.py build/wire-native/check-two-man build/certificate-4.bin build/certificate-5m.bin build/certificate-5m-w3.bin build/certificate-5m-two-seed.bin

.PHONY: dense-native replay-dense-seed
dense-native: two-man-native
	set -e; cd lean; export LEAN_PATH=.; for m in DenseRank WireDense WireDenseCLI; do \
	  $(LEAN) -o "$$m.olean" -c "../build/wire-native/$$m.c" "$$m.lean"; \
	  $(LEANC) -O3 -c "../build/wire-native/$$m.c" -o "../build/wire-native/$$m.o"; \
	done
	$(LEANC) -O3 -o build/wire-native/check-dense $(addprefix build/wire-native/,$(addsuffix .o,$(filter-out WireCLI,$(WIRE_MODULES)) WireMixed WireTwoMan DenseRank WireDense WireDenseCLI))

replay-dense-seed: dense-native
	python3 checkers/dense_seed.py build build/certificate-5m-two-seed.bin build/dense-5m-two-seed.bin
	python3 checkers/dense_seed.py audit build/certificate-5m-two-seed.bin build/dense-5m-two-seed.bin
	build/wire-native/check-dense build/certificate-4.bin build/certificate-5m.bin build/certificate-5m-w3.bin build/certificate-5m-two-seed.bin build/dense-5m-two-seed.bin

# Requires audited one-man and four-piece inputs. Replay serially on the cloud host.
.PHONY: replay-two-man-all
replay-two-man-all: build/tablebase two-man-native
	set -e; for r in 0 1 2 3; do \
	  red=build/certificate-5m-r$$r.bin; if [ "$$r" = 0 ]; then red=build/certificate-5m.bin; fi; \
	  white=build/certificate-5m-w$$((3-r)).bin; \
	  out=build/certificate-5m-two-r$$r.bin; \
	  build/tablebase --two-man-slice build/certificate-4.bin "$$red" "$$white" "$$out" $$r; \
	  build/wire-native/check-two-man build/certificate-4.bin "$$red" "$$white" "$$out"; \
	done
	python3 checkers/mirror_audit.py 0 build/certificate-5m-two-r0.bin build/certificate-5m-two-r3.bin --two-man
	python3 checkers/mirror_audit.py 1 build/certificate-5m-two-r1.bin build/certificate-5m-two-r2.bin --two-man

.PHONY: same-men-native replay-same-men
same-men-native: two-man-native
	set -e; cd lean; export LEAN_PATH=.; for m in WireSameMen WireSameMenCLI; do \
	  $(LEAN) -o "$$m.olean" -c "../build/wire-native/$$m.c" "$$m.lean"; \
	  $(LEANC) -O3 -c "../build/wire-native/$$m.c" -o "../build/wire-native/$$m.o"; \
	done
	$(LEANC) -O3 -o build/wire-native/check-same $(addprefix build/wire-native/,$(addsuffix .o,$(filter-out WireCLI,$(WIRE_MODULES)) WireMixed WireTwoMan WireSameMen WireSameMenCLI))

# Requires replayed CHK1 and CHK5/6 dependencies. Replay in promotion order.
replay-same-men: build/tablebase same-men-native
	set -e; for m in 2 3 4; do for c in 0 1; do for k in $$(seq 0 $$((4-m))); do \
	  if [ "$$m" = 2 ]; then \
	    p=r; if [ "$$c" = 1 ]; then p=w; fi; dep=build/certificate-5m-$$p$$((k+1)).bin; \
	  else dep=build/certificate-5same-$$((m-1))-$$c-$$((k+1)).bin; fi; \
	  out=build/certificate-5same-$$m-$$c-$$k.bin; \
	  build/tablebase --same-men-slice build/certificate-4.bin "$$dep" "$$out" "$$m" "$$k" "$$c"; \
	  build/wire-native/check-same build/certificate-4.bin "$$dep" "$$out"; \
	done; done; done
	set -e; for m in 2 3 4; do for k in $$(seq 0 $$((4-m))); do \
	  python3 checkers/mirror_audit.py "$$k" build/certificate-5same-$$m-0-$$k.bin build/certificate-5same-$$m-1-$$k.bin --same-men "$$m"; \
	done; done

.PHONY: replay-same-clock-witness
# Requires independently replayed dependencies and CHK8 mode 17.
replay-same-clock-witness: build/tablebase clock-witness-native
	build/tablebase --same-men-clock-witness build/certificate-4.bin build/certificate-5k.bin build/certificate-5m-r2.bin build/certificate-5same-2-0-1.bin build/clock-witness-same-men.csv
	build/witness-native/check build/clock-witness-same-men.csv

.PHONY: test-live-history
test-live-history: clock-witness-native
	python3 checkers/live_history_test.py build/witness-native/check

.PHONY: multi-men-native replay-multi-men
multi-men-native: same-men-native
	set -e; cd lean; export LEAN_PATH=.; for m in WireMultiMen WireMultiMenCLI; do \
	  $(LEAN) -o "$$m.olean" -c "../build/wire-native/$$m.c" "$$m.lean"; \
	  $(LEANC) -O3 -c "../build/wire-native/$$m.c" -o "../build/wire-native/$$m.o"; \
	done
	$(LEANC) -O3 -o build/wire-native/check-multi $(addprefix build/wire-native/,$(addsuffix .o,$(filter-out WireCLI,$(WIRE_MODULES)) WireMixed WireTwoMan WireSameMen WireMultiMen WireMultiMenCLI))

# Requires checked CHK1, CHK7 and CHK8, plus the matching CHK1 index.
replay-multi-men: build/tablebase multi-men-native
	python3 checkers/replay_multi.py

.PHONY: replay-multi-clock-witness
# Requires the verified 1022 slice and the promotion closure it names.
replay-multi-clock-witness: build/tablebase clock-witness-native
	build/tablebase --multi-men-clock-witness build/certificate-4.bin build/certificate-5k.bin build/certificate-5multi-1022.bin build/clock-witness-multi.csv build/certificate-5same-2-1-2.bin build/certificate-5m-two-seed.bin build/certificate-5m-w3.bin build/certificate-5m.bin
	build/witness-native/check build/clock-witness-multi.csv

.PHONY: six-kings-native replay-six-king-pilot audit-five-coverage
six-kings-native: multi-men-native
	set -e; cd lean; export LEAN_PATH=.; for m in FlatWire WireSixKings WireSixKingsCLI; do \
	  $(LEAN) -o "$$m.olean" -c "../build/wire-native/$$m.c" "$$m.lean"; \
	  $(LEANC) -O3 -c "../build/wire-native/$$m.c" -o "../build/wire-native/$$m.o"; \
	done
	$(LEANC) -O3 -o build/wire-native/check-six $(addprefix build/wire-native/,$(addsuffix .o,$(filter-out WireCLI,$(WIRE_MODULES)) WireMixed WireTwoMan WireSameMen WireMultiMen FlatWire WireSixKings WireSixKingsCLI))

# Requires checked CHK2 covering all smaller kings-only capture targets.
replay-six-king-pilot: build/tablebase six-kings-native
	set -e; for r in 1 5; do \
	  build/tablebase --six-king-slice build/certificate-5k.bin build/certificate-6k-r$$r.bin "$$r"; \
	  build/wire-native/check-six build/certificate-5k.bin build/certificate-6k-r$$r.bin; \
	done
	python3 checkers/mirror_audit.py 1 build/certificate-6k-r1.bin build/certificate-6k-r5.bin --six-kings

audit-five-coverage:
	python3 checkers/five_coverage.py

.PHONY: replay-six-king-clock-witness
replay-six-king-clock-witness: build/tablebase clock-witness-native
	build/tablebase --six-king-clock-witness build/certificate-5k.bin build/certificate-6k-r1.bin build/clock-witness-six-king.csv
	build/witness-native/check build/clock-witness-six-king.csv
