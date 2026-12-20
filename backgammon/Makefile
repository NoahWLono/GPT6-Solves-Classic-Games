CXX ?= g++
CXXFLAGS ?= -O3 -std=c++20 -Wall -Wextra
PAR ?= -fopenmp -march=native
export OMP_NUM_THREADS ?= 3
export PYTHONPATH := src
.PHONY: test small exact proof matrix verify-matrix clean-test paper
build:
	mkdir -p build
build/exact: src/exact.cpp src/bear.hpp src/wide.hpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
build/bounds: src/bounds.cpp src/bear.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
build/check_bounds: src/check_bounds.cpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
small: build/exact
	python3 -m unittest discover -s tests
	for i in 1 2; do build/exact win $$i >build/win$$i.txt && cmp build/win$$i.txt certs/win$$i.txt && python3 src/verify.py win $$i certs/win$$i.txt || exit 1; done
	python3 scripts/fixture.py >build/Fixture.lean
	cmp build/Fixture.lean DoubleSix/Fixture.lean
	python3 scripts/last_fixture.py >build/LastInput.lean
	cmp build/LastInput.lean DoubleSix/LastInput.lean
	python3 src/churn.py >build/churn-audit.txt
exact: small
	build/exact time 15 >build/time15.txt
	xz -dc certs/time15.txt.xz | cmp build/time15.txt -
	python3 src/verify.py time 15 certs/time15.txt.xz
	build/exact win 6 >build/win6.txt
	xz -dc certs/win6.txt.xz | cmp build/win6.txt -
	python3 src/verify.py win 6 certs/win6.txt.xz
test: small build/bounds build/check_bounds build/codec
	python3 scripts/matrix_test.py
	python3 scripts/codec_test.py
proof:
	lake build
matrix: build/bounds
	python3 scripts/measure.py build/bounds 15 build/b15.bin
verify-matrix: build/check_bounds
	python3 src/verify.py time 15 certs/time15.txt.xz --graph build/g15
	python3 scripts/measure.py build/check_bounds build/g15 build/b15.bin

.PHONY: contact verify-contact renew
build/contact: src/contact.cpp src/contact_graph.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
build/check_contact: src/check_contact.cpp src/check_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
N ?= 2
contact: build/contact build/check_contact
	python3 scripts/measure.py build/contact $(N) build/contact$(N).raw 700
	build/check_contact $(N) build/contact$(N).raw
	sha256sum -c certs/contact$(N).sha256
verify-contact: build/check_contact
	python3 scripts/contact_files.py unpack $(N)
	build/check_contact $(N) build/contact$(N).audit
renew: build/contact
	build/contact 1 build/contact1.raw 350
	python3 src/renewal.py build/one.json build/contact1.raw
	cmp build/one.json certs/one.json

.PHONY: verify-mini mini races verify-races
verify-mini:
	python3 src/check_mini.py certs/money64.xz --cap 64
	python3 src/check_mini.py certs/jacoby64.xz --cap 64 --jacoby
	python3 src/check_mini.py certs/match5.xz --length 5
mini: | build
	python3 src/mini.py --cap 64 build/money64.xz
	python3 src/mini.py --cap 64 --jacoby build/jacoby64.xz
	python3 src/mini.py --length 5 build/match5.xz
	for i in money64 jacoby64 match5; do xz -dc build/$$i.xz >build/check.json && xz -dc certs/$$i.xz | cmp build/check.json - || exit 1; done
build/check_races: src/check_races.cpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
races: build/check_races
	python3 src/races.py build/races.bin
	xz -dc certs/races.xz | cmp build/races.bin -
	build/check_races build/races.bin
verify-races: build/check_races
	xz -dc certs/races.xz >build/races.audit
	build/check_races build/races.audit

build/livecube: src/livecube.cpp src/contact_graph.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@

build/stake: src/stake.cpp src/contact_graph.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@

build/wins: src/wins.cpp src/contact_graph.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@

build/check_live: src/check_live.cpp src/audit_turns.hpp src/check_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@

.PHONY: live verify-live
live: build/livecube build/wins build/stake build/check_live
	python3 scripts/measure.py build/livecube $(N) build/live$(N).raw 450
	python3 scripts/measure.py build/wins $(N) build/live$(N).raw build/wins$(N).raw
	python3 scripts/measure.py build/stake $(N) build/live$(N).raw build/pair$(N).raw 300 pair
	build/check_live $(N) build/live$(N).raw build/pair$(N).raw build/wins$(N).raw
	sha256sum -c certs/live$(N).sha256 certs/wins$(N).sha256 certs/pair$(N).sha256
verify-live: build/check_live
	for k in live wins pair; do python3 scripts/contact_files.py unpack $(N) --kind $$k || exit 1; done
	build/check_live $(N) build/live$(N).audit build/pair$(N).audit build/wins$(N).audit

.PHONY: races4 verify-races4 single verify-single
build/check_races4: src/check_races.cpp | build
	$(CXX) $(CXXFLAGS) -DCHECKERS=4 $< -o $@
races4: | build
	python3 scripts/measure.py python3 src/races.py --four build/race4.bin
verify-races4: build/check_races4
	python3 scripts/measure.py build/check_races4 build/race4.bin
	sha256sum -c certs/race4.sha256
single: build/contact build/check_contact
	python3 scripts/measure.py build/contact 3 build/single3.raw 600 single
	build/check_contact 3 build/single3.raw single
	sha256sum -c certs/single3.sha256
verify-single: build/check_contact
	python3 scripts/contact_files.py unpack 3 --kind single
	build/check_contact 3 build/single3.audit single
build/homecube: src/homecube.cpp src/bear.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
build/codec: src/codec.cpp src/codec.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -lzstd -o $@
build/check_homecube: src/check_homecube.cpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
.PHONY: owned-home verify-owned-home
owned-home: build/homecube
	python3 scripts/measure.py build/homecube 15 build/c15.bin
verify-owned-home: build/check_homecube
	python3 src/verify.py time 15 certs/time15.txt.xz --graph build/g15
	python3 scripts/measure.py build/check_homecube build/g15 build/c15.bin
.PHONY: center-home verify-center-home
KIND ?= center
center-home: build/homecube
	python3 scripts/measure.py build/homecube 15 build/$(KIND)15.bin $(KIND) build/c15.bin
verify-center-home: build/check_homecube
	python3 scripts/measure.py build/check_homecube build/g15 build/c15.bin $(KIND) build/$(KIND)15.bin
.PHONY: exact-cube6 verify-cube6
build/check_races6: src/check_races.cpp | build
	$(CXX) $(CXXFLAGS) -DCHECKERS=6 $< -o $@
exact-cube6: build/check_races6
	python3 scripts/measure.py python3 src/races.py --home-six build/home6.bin
	build/check_races6 build/home6.bin
	xz -dc certs/home6.xz | cmp build/home6.bin -
verify-cube6: build/check_races6
	xz -dc certs/home6.xz >build/home6.audit
	build/check_races6 build/home6.audit
.PHONY: unpack-races4
unpack-races4: | build
	python3 scripts/race_archive.py unpack build/race4.bin

build/cutoff: src/cutoff.cpp src/audit_turns.hpp src/check_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@

.PHONY: verify-cutoff
HORIZON = $(word $(N),33 119 172)
verify-cutoff: build/cutoff
	python3 scripts/contact_files.py unpack $(N) --kind live
	python3 scripts/measure.py build/cutoff $(N) build/live$(N).audit $(HORIZON) out=build/previous$(N).raw

build/weights: src/weights.cpp src/contact_graph.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
build/check_weights: src/check_weights.cpp src/audit_turns.hpp src/check_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
.PHONY: weights verify-weights one-live verify-one-live
weights: build/weights
	python3 scripts/measure.py build/weights $(N) build/live$(N).raw build/weight$(N).raw 180
verify-weights: verify-cutoff build/check_weights
	python3 scripts/contact_files.py unpack $(N) --kind weight
	python3 scripts/measure.py build/check_weights $(N) build/live$(N).audit build/weight$(N).audit
one-live: | build
	python3 scripts/contact_files.py unpack 1 --kind live
	python3 src/one_live.py build/live1.audit build/one-live.xz
	xz -dc build/one-live.xz >build/one-live.json
	xz -dc certs/one-live.xz | cmp build/one-live.json -
verify-one-live:
	python3 src/check_one_live.py certs/one-live.xz
paper: export SOURCE_DATE_EPOCH ?= 1797724800
paper:
	cd paper && pdflatex -halt-on-error -interaction=batchmode main.tex
	cd paper && pdflatex -halt-on-error -interaction=batchmode main.tex
	cd paper && grep -E 'Warning|Overfull' main.log | head -30
.PHONY: verify-home-overlap
verify-home-overlap: build/codec
	python3 scripts/cube_overlap.py
build/ties: src/ties.cpp src/contact_graph.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
build/lift: src/lift.cpp src/contact_graph.hpp src/wide.hpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
build/check_lift: src/check_lift.cpp src/audit_turns.hpp src/check_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@

.PHONY: late verify-late verify-policy produce-policy
LATE_TURNS = $(word $(N),36 120 167)
late:
	scripts/late.sh $(N)
verify-late: build/check_live build/cutoff build/check_weights
	for k in late lwins lpair lweight; do python3 scripts/contact_files.py unpack $(N) --kind $$k || exit 1; done
	build/cutoff $(N) build/late$(N).audit $(LATE_TURNS) single out=build/lprevious$(N).raw
	build/check_weights $(N) build/late$(N).audit build/lweight$(N).audit
	build/check_live $(N) build/late$(N).audit build/lpair$(N).audit build/lwins$(N).audit single

MODE ?= contact
POLICY := $(MODE)$(N)
SCORING = $(if $(filter single,$(MODE)),single)
verify-policy: build/check_lift
	python3 scripts/contact_files.py unpack $(N) --kind $(MODE)
	xz -dc certs/lift-$(POLICY).xz >build/refined-$(POLICY).txt
	python3 scripts/measure.py build/check_lift $(N) build/$(POLICY).audit build/refined-$(POLICY).txt $(SCORING)
produce-policy: build/ties build/lift
	python3 scripts/contact_files.py unpack $(N) --kind $(MODE)
	build/ties $(N) build/$(POLICY).audit build/ties-$(POLICY).bin
	build/lift $(N) build/$(POLICY).audit build/ties-$(POLICY).bin build/lift-$(POLICY).txt
	python3 scripts/shrink_lift.py build/$(POLICY).audit build/lift-$(POLICY).txt build/lift-$(POLICY).xz
	xz -dc build/lift-$(POLICY).xz >build/refined-$(POLICY).txt
	xz -dc certs/lift-$(POLICY).xz | cmp build/refined-$(POLICY).txt -
build/refine: src/refine.cpp src/contact_graph.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
build/cube_lift: src/cube_lift.cpp src/contact_graph.hpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
build/check_fine: src/check_fine.cpp src/audit_turns.hpp src/check_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
build/finepack: src/finepack.cpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
VARIANT ?= live
FINE := $(VARIANT)$(N)
PARENT_WEIGHT := $(if $(filter late,$(VARIANT)),lweight,weight)
SINGLE_OPTION := $(if $(filter late,$(VARIANT)),single)
FINE_H := $(if $(filter late,$(VARIANT)),$(LATE_TURNS),$(HORIZON))

.PHONY: fine-source verify-fine unpack-fine
unpack-fine: build/finepack
	python3 scripts/contact_files.py unpack $(N) --kind $(VARIANT)
	python3 scripts/contact_files.py unpack $(N) --kind $(PARENT_WEIGHT)
	python3 scripts/fine_archive.py unpack $(VARIANT) $(N)
verify-fine: unpack-fine build/cutoff build/check_weights build/check_fine
	python3 scripts/measure.py build/cutoff $(N) build/$(FINE).audit $(FINE_H) $(SINGLE_OPTION)
	python3 scripts/measure.py build/check_weights $(N) build/$(FINE).audit build/shield-$(FINE).audit 256
	python3 scripts/measure.py build/check_fine $(N) build/fine-$(FINE).audit build/cube-$(FINE).audit $(SINGLE_OPTION)
fine-source: build/refine build/weights build/cube_lift
	python3 scripts/contact_files.py unpack $(N) --kind $(VARIANT)
	build/refine $(N) build/$(FINE).audit build/fine-$(FINE).raw 260
	build/weights $(N) build/$(FINE).audit build/shield-$(FINE).raw 300 256
	build/cube_lift $(N) build/fine-$(FINE).raw build/cube-$(FINE).txt
	sha256sum -c certs/fine-$(FINE).sha256
build/post: src/post.cpp src/audit_turns.hpp src/check_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@

.PHONY: verify-post
verify-post: build/post
	$(MAKE) verify-policy N=3 MODE=single
	python3 scripts/measure.py build/post build/single3.audit build/refined-single3.txt build/post.open
build/structure: src/structure.cpp src/contact_graph.hpp | build
	$(CXX) $(CXXFLAGS) $< -o $@

.PHONY: reduced verify-reduced
reduced: | build
	for i in 1 2; do python3 src/reduced.py $$i 2 build/reduced$$i.txt && cmp build/reduced$$i.txt certs/reduced$$i.txt || exit 1; done
verify-reduced: | build
	for i in 1 2; do python3 src/check_reduced.py certs/reduced$$i.txt && python3 scripts/reduced_fixture.py $$i >build/Reduced$$i.lean && cmp build/Reduced$$i.lean DoubleSix/Reduced$$i.lean || exit 1; done
test: verify-reduced

.PHONY: reduced-cash verify-reduced-cash
reduced-cash: | build
	for i in 1 2; do python3 src/reduced_cash.py $$i build/cash$$i.txt && cmp build/cash$$i.txt certs/reduced-cash$$i.txt || exit 1; done
verify-reduced-cash:
	for i in 1 2; do python3 src/check_reduced_cash.py certs/reduced-cash$$i.txt || exit 1; done
	python3 -m unittest discover -s tests -p test_reduced_cash.py

.PHONY: center-codec
center-codec: | build
	set -e; for i in 1 2; do \
	  python3 src/center_codec.py encode certs/reduced-cash$$i.txt build/z$$i.txt; \
	  cmp build/z$$i.txt certs/center$$i.txt; \
	  python3 src/center_codec.py decode certs/center$$i.txt build/rz$$i.txt; \
	  cmp build/rz$$i.txt certs/reduced-cash$$i.txt; \
	  python3 src/check_reduced_cash.py build/rz$$i.txt; \
	done
	python3 -m unittest discover -s tests -p test_center_codec.py
build/feedback: src/feedback.cpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
build/lift_system: src/lift_system.cpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
build/check_order: src/check_order.cpp src/check_men.hpp src/audit_turns.hpp | build
	$(CXX) $(CXXFLAGS) $< -o $@

SYS = $(if $(filter single,$(MODE)),system-single2,system2)
PFX = $(if $(filter single,$(MODE)),-single)
DIGITS ?= 20480
.PHONY: verify-system rebuild-system system-policy
system-policy: build/structure
	python3 scripts/contact_files.py unpack 2 --kind $(MODE)
	build/structure 2 build/$(MODE)2.audit build/chosen$(PFX)2.bin
verify-system: system-policy build/check_order
	python3 scripts/system_files.py unpack $(MODE)
	python3 scripts/measure.py python3 src/check_system.py build/points-$(SYS).bin build/chosen$(PFX)2.bin --compare build/$(MODE)2.audit $(SCORING:%=--%) $(QUERY)
rebuild-system: system-policy build/feedback build/lift_system
	build/feedback build/chosen$(PFX)2.bin build/feedback$(PFX)2.txt 2
	build/lift_system build/chosen$(PFX)2.bin build/feedback$(PFX)2.txt build/$(SYS) $(DIGITS) $(RESUME) $(SCORING)
	python3 src/reconstruct.py build/$(SYS) --digits $(DIGITS) --out build/points-$(SYS).bin
	sha256sum -c certs/$(SYS).sha256
build/frontier: src/frontier.cpp src/bear.hpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
build/precise: src/precise.cpp src/bear.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -lcrypto -o $@
build/check_precise: src/check_precise.cpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -lcrypto -o $@

.PHONY: precise verify-precise test-precise
precise: build/precise
	python3 scripts/measure.py build/precise $(N) build/precise$(N) $(DUMP) $(RESUME)
	cmp build/precise$(N).rows certs/precise$(N).rows
	cmp build/precise$(N).exceptions certs/precise$(N).exceptions
verify-precise: build/check_precise
	python3 -c "import verify; verify.export($(N), 'build/sg$(N)')"
	python3 scripts/measure.py build/check_precise build/sg$(N) certs/precise$(N)
test-precise: build/precise build/check_precise
	python3 scripts/precise_test.py
test: test-precise
build/gauge: src/gauge.cpp src/bear.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
build/cash_count: src/cash_count.cpp src/codec.hpp src/bear.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -lzstd -lcrypto -o $@
build/cold: src/cold.cpp src/bear.hpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
build/stripe_plan: src/stripe_plan.cpp src/stripes.hpp src/bear.hpp | build
	$(CXX) $(CXXFLAGS) $< -lcrypto -o $@
build/cash_mask: src/cash_mask.cpp src/codec.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -lzstd -o $@
STRIPE_FILES = src/pricebook.hpp src/stripes.hpp src/bear.hpp
build/vault: src/vault.cpp src/stripe_checkpoint.hpp src/cone.hpp $(STRIPE_FILES) | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -lcrypto -lzstd -o $@
build/check_vault: src/check_vault.cpp $(STRIPE_FILES) | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -lcrypto -lzstd -o $@
.PHONY: vault verify-vault test-vault
VAULT_MASK = $(if $(filter 15,$(N)),mask=certs/filter15.bin)
VAULT_MEM ?= 14900
vault: build/vault
	python3 scripts/measure.py build/vault $(N) 15 owned build/vault$(N) cap=$(VAULT_MEM) $(VAULT_MASK) $(DUMP)
	cmp build/vault$(N).owned.rows certs/vault$(N).owned.rows
	python3 scripts/measure.py build/vault $(N) 15 center build/vault$(N) cap=$(VAULT_MEM) $(DUMP)
	cmp build/vault$(N).center.rows certs/vault$(N).center.rows
verify-vault: build/check_vault
	python3 -c "import verify; verify.export($(N), 'build/sg$(N)')"
	cp certs/vault$(N).owned.rows certs/vault$(N).center.rows build/
	python3 scripts/measure.py build/check_vault $(N) 15 owned build/vault$(N) build/sg$(N) cap=$(VAULT_MEM) $(VAULT_MASK)
	python3 scripts/measure.py build/check_vault $(N) 15 center build/vault$(N) build/sg$(N) cap=$(VAULT_MEM)
test-vault: build/vault build/check_vault
	python3 scripts/vault_test.py
test: test-vault

.PHONY: stream-grid
stream-grid: build/bounds build/codec
	bash -o pipefail -c 'build/bounds 15 - | build/codec pack 54264 4 1 - build/b15.dsc'
	bash -o pipefail -c 'build/codec unpack build/b15.dsc | sha256sum >build/grid.raw.sha'
	test "$$(cut -d " " -f1 build/grid.raw.sha)" = "$$(grep "build/b15.bin" certs/home.sha256 | cut -d " " -f1)"

.PHONY: static-rank
build/static_rank: src/static_rank.cpp src/static_rank.hpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
static-rank: build/static_rank
	python3 scripts/check_rank.py
	python3 scripts/measure.py build/static_rank 15 1000000
	python3 scripts/measure.py build/static_rank 15a 1000000
build/race_plan: src/race_plan.cpp src/race_graph.hpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
build/race_sweep: src/race_sweep.cpp src/race_graph.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -lcrypto -o $@
build/compare_sweep: src/compare_sweep.cpp | build
	$(CXX) $(CXXFLAGS) $< -lcrypto -o $@
build/check_race_sweep: src/check_race_sweep.cpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -lcrypto -o $@

.PHONY: test-sweep sweep compare-sweep verify-sweep check-ranking
test-sweep: build/race_sweep build/check_race_sweep
	python3 scripts/race_restart.py
	python3 scripts/race_cones.py
sweep: build/race_sweep
	python3 scripts/measure.py build/race_sweep $(N) build/sweep$(N) $(DUMP) $(RESUME)
	cmp build/sweep$(N).rows certs/sweep$(N).rows
verify-sweep: build/check_race_sweep
	python3 scripts/measure.py build/check_race_sweep $(N) certs/sweep$(N).rows
compare-sweep: build/compare_sweep
	bash -o pipefail -c 'xz -dc certs/races.xz | build/compare_sweep 3 certs/sweep3.rows'
	bash -o pipefail -c 'python3 scripts/stream_four.py | build/compare_sweep 4 certs/sweep4.rows'
check-ranking: build/static_rank
	python3 scripts/rank_fixture.py >build/RankCount.lean
	cmp build/RankCount.lean DoubleSix/RankCount.lean
	python3 scripts/counts.py >build/counts.csv
	cmp build/counts.csv benchmarks/counts.csv
test: check-ranking test-sweep

build/chapters: src/chapters.cpp src/contact_graph.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
build/check_chapters: src/check_chapters.cpp src/score_rules.hpp src/score_proof.hpp src/audit_turns.hpp src/check_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@

CHART ?= ch2match
CHAPTER_MODE ?= match
LIMIT ?= 5
.PHONY: test-chapters unpack-chapters verify-chapters rebuild-chapters
test-chapters: build/chapters build/check_chapters
	python3 scripts/chapter_test.py
test: test-chapters
unpack-chapters:
	python3 scripts/chapter_files.py unpack build/$(CHART) certs/$(CHART)
verify-chapters: build/check_chapters unpack-chapters
	build/check_chapters build/$(CHART) exact
rebuild-chapters: build/chapters build/check_chapters
	python3 src/chapters.py $(N) $(CHAPTER_MODE) $(LIMIT) build/$(CHART)/plan
	build/chapters build/$(CHART)
	python3 scripts/chapter_files.py check build/$(CHART) certs/$(CHART)
	build/check_chapters build/$(CHART) exact

.PHONY: plan-factor
build/factor: src/factor.cpp src/factor_graph.hpp src/factor_ops.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) -mavx512f -Wno-maybe-uninitialized -Wno-uninitialized $< -o $@
plan-factor: build/factor
	build/factor $(N) - 0 plan
build/check_factor: src/check_factor.cpp src/factor_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
build/factor_divide: src/factor_divide.cpp src/factor_ops.hpp src/factor_graph.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) -mavx512f -Wno-maybe-uninitialized -Wno-uninitialized $< -o $@
build/factor_wide: src/factor_wide.cpp src/factor_ops.hpp src/factor_graph.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) -mavx512f -Wno-maybe-uninitialized -Wno-uninitialized $< -o $@
build/check_factor_wide: src/check_factor_wide.cpp src/factor_scan.hpp src/factor_proof.hpp src/factor_prices.hpp src/factor_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
build/factor_refine: src/factor_refine.cpp src/factor_graph.hpp src/factor_prices.hpp src/factor_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@

.PHONY: test-factor reproduce-factor2 reproduce-factor3
FACTORTOOLS = build/factor build/factor_wide build/check_factor build/check_factor_wide build/factor_refine
test-factor: $(FACTORTOOLS) build/contact build/factor_divide build/factor_gap
	python3 scripts/factor_gap_test.py
	build/factor_divide
	python3 scripts/factor_test.py
reproduce-factor2: $(FACTORTOOLS)
	build/factor_wide 2 build/fw2full 232
	xz -dc certs/fw2.delta.xz >build/fw2full.delta
	sha256sum -c certs/fw2.sha256
	build/check_factor_wide 2 build/fw2full proof=build/fw2full.delta
reproduce-factor3: $(FACTORTOOLS)
	build/factor 3 build/f3full 158
	build/check_factor 3 build/f3full
	build/factor_wide 3 build/fw3full 184 from=build/f3full.last coarse
	xz -dc certs/fw3.delta.xz >build/fw3full.delta
	sha256sum -c certs/fw3.sha256
	build/check_factor_wide 3 build/fw3full proof=build/fw3full.delta

.PHONY: compare-factor
compare-factor:
	python3 scripts/factor_cross.py

.PHONY: check-post reproduce-post
check-post: | build
	python3 scripts/phase_masks.py
	python3 scripts/degree.py certs/post1.poly
	python3 src/check_post_rate.py certs/post1.rate.xz --poly build/post1.poly
	cmp build/post1.poly certs/post1.poly
	python3 src/check_post_family.py certs/postfamily --poly certs/post1.poly --compare certs/match5.xz --index build/post1.index.xz
	xz -dc certs/post1.index.xz >build/post1.index
	xz -dc build/post1.index.xz | cmp - build/post1.index
	python3 -m unittest discover -s tests -p test_post.py
reproduce-post: | build
	python3 src/post_rate.py build/post1.rate.xz
	xz -dc build/post1.rate.xz >build/post1.rate
	xz -dc certs/post1.rate.xz | cmp - build/post1.rate
	python3 src/post_family.py build/postfamily
	cmp build/postfamily/plan certs/postfamily/plan
	for f in certs/postfamily/*.xz; do xz -dc $$f >build/post1.data && xz -dc build/postfamily/$$(basename $$f) | cmp - build/post1.data || exit 1; done
	$(MAKE) check-post

.PHONY: check-second reproduce-second
check-second: | build
	python3 src/check_post_rate.py certs/post1.rate.xz --poly build/post1.poly
	cmp build/post1.poly certs/post1.poly
	python3 src/check_second.py
	python3 -m unittest discover -s tests -p test_second.py
reproduce-second: | build
	python3 src/second.py build/second 60
	cmp build/second/plan certs/second/plan
	for f in certs/second/*.xz; do xz -dc $$f >build/second.data && xz -dc build/second/$$(basename $$f) | cmp - build/second.data || exit 1; done
	$(MAKE) check-second

.PHONY: check-strips reproduce-strips
check-strips: check-post check-second
	python3 scripts/strip_gate.py
	python3 src/check_strip_profiles.py certs/profiles --out build/strip.weights
	cmp build/strip.weights certs/strip.weights
	python3 src/strip_constants.py certs/profiles build/strip.weights build/strip.csv
	cmp build/strip.csv certs/strip.csv
	python3 -m unittest discover -s tests -p test_strips.py

reproduce-strips: | build
	python3 src/strip_profiles.py build/profiles
	for f in certs/profiles/*.xz; do xz -dc $$f >build/strip.data && xz -dc build/profiles/$$(basename $$f) | cmp - build/strip.data || exit 1; done
	$(MAKE) check-strips

.PHONY: check-third reproduce-third
build/three: src/three.cpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
check-third: check-second check-post
	python3 src/check_three.py certs/three.plan --out build/third.index.xz
	xz -dc certs/third.index.xz >build/third.index
	xz -dc build/third.index.xz | cmp - build/third.index
	python3 scripts/three_witness.py
	python3 -m unittest discover -s tests -p test_third.py

reproduce-third: build/three
	python3 src/score_basis.py 176000 build/basis
	build/three build/basis build/three.plan 176000
	cmp build/three.plan certs/three.plan
	$(MAKE) check-third

.PHONY: check-fourth reproduce-fourth
check-fourth: check-second check-post
	python3 src/check_three.py certs/four.plan --four --out build/fourth.index.xz --third-index build/third.index.xz
	for i in third fourth; do xz -dc certs/$$i.index.xz >build/$$i.index && xz -dc build/$$i.index.xz | cmp - build/$$i.index || exit 1; done
	python3 scripts/three_witness.py
	python3 scripts/three_witness.py --four
	python3 -m unittest discover -s tests -p test_third.py

reproduce-fourth: build/three
	python3 src/score_basis.py 176000 build/four.basis --four
	build/three build/four.basis build/four.plan 176000 four
	cmp build/four.plan certs/four.plan
	$(MAKE) check-fourth

.PHONY: score-table
score-table: | build
	python3 src/envelope.py 25 --book build/envelope25.txt
	cmp build/envelope25.txt certs/envelope25.txt
	python3 src/check_envelope.py certs/envelope25.txt
	python3 scripts/score_table.py certs/envelope25.txt >build/ScoreTable.lean
	cmp build/ScoreTable.lean DoubleSix/ScoreTable.lean
	python3 -m unittest discover -s tests -p test_envelope.py -v

.PHONY: rates search-rates
rates: | build
	python3 src/check_rates.py
	python3 src/check_split.py
	python3 scripts/split_lean.py build/split-lean
	for f in build/split-lean/StakeBatch*.lean; do cmp $$f DoubleSix/$$(basename $$f) || exit 1; done
	python3 -m unittest discover -s tests -p test_split.py -v
	python3 scripts/rate_lean.py >build/StakeCatalog.lean
	cmp build/StakeCatalog.lean DoubleSix/StakeCatalog.lean
	python3 -m unittest discover -s tests -p test_rates.py -v

search-rates: | build
	OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 scripts/rate_search.py >build/proposed-rates.txt
	python3 src/check_rates.py build/proposed-rates.txt
	OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 scripts/split_search.py >build/proposed-split.txt
	python3 src/check_split.py build/proposed-split.txt

.PHONY: probe-factor
build/factor_probe: src/factor_probe.cpp src/factor_ops.hpp src/factor_graph.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) -mavx512f -Wno-maybe-uninitialized -Wno-uninitialized $< -o $@
probe-factor: build/factor_probe build/factor build/factor_wide
	OMP_NUM_THREADS=1 build/factor 3 build/probe3 16
	OMP_NUM_THREADS=1 build/factor_wide 3 build/probe3_wide 10
	sha256sum -c certs/factor-probe.sha256
	python3 scripts/measure.py build/factor_probe

.PHONY: reject-mix
reject-mix: build/check_factor
	python3 scripts/measure.py python3 scripts/reject_mix.py

.PHONY: coarse-factor4
coarse-factor4: build/factor build/check_factor
	build/factor 4 build/f4full 162
	sha256sum -c certs/f4.sha256
	build/check_factor 4 build/f4full

.PHONY: test-critical
test-critical:
	PYTHONPATH=src python3 -m unittest discover -s tests -p test_critical.py
	python3 src/critical.py 21 20 --assume 21/20 --fraction
	python3 src/critical.py 2100 2000 --assume 21/20
	python3 src/critical.py 2200 2000 --assume 21/20

.PHONY: test-decay
test-decay:
	PYTHONPATH=src python3 -m unittest discover -s tests -p test_decay.py
	python3 src/decay.py 1 11/10 6/5 13/10 7/5 3/2 2 3 5 10 20 50 100 1000 --digits 28

.PHONY: reproduce-factor4 wide-factor4 verify-factor4
reproduce-factor4: coarse-factor4
	$(MAKE) wide-factor4

wide-factor4: build/factor_wide
	build/factor_wide 4 build/fw4full 230 from=build/f4full.last coarse
	$(MAKE) verify-factor4

verify-factor4: build/check_factor_wide
	xz -dc certs/fw4.delta.xz >build/fw4full.delta
	sha256sum -c certs/fw4.sha256
	build/check_factor_wide 4 build/fw4full proof=build/fw4full.delta
	python3 scripts/factor_opening.py build/fw4full certs/opening4.json
	python3 scripts/embedded.py build/fw4full

build/factor_gap: src/factor_gap.cpp | build
	$(CXX) $(CXXFLAGS) $< -o $@

build/factor_post: src/factor_post.cpp src/factor_scan.hpp src/factor_proof.hpp src/factor_prices.hpp src/factor_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@

.PHONY: test-factor-post coarse-late4
test-factor-post: $(FACTORTOOLS) build/factor_post
	set -e; for n in 2 3; do \
		b=build/fws"$$n"test; k=360; if test "$$n" = 3; then k=430; fi; \
		build/factor_wide $$n $$b $$k late; \
		build/check_factor_wide $$n $$b late flags=$$b.flags; \
		build/factor_refine $$n $$b $$b.flags $$b.delta late; \
		build/check_factor_wide $$n $$b late proof=$$b.delta; \
		build/factor_post $$n $$b $$b.delta $$b.open; \
		python3 scripts/late_match_test.py $$b; \
	done

coarse-late4: build/factor build/check_factor
	build/factor 4 build/fs4full 182 late
	sha256sum -c certs/fs4.sha256
	build/check_factor 4 build/fs4full late

.PHONY: test-toy
test-toy: | build
	python3 src/toy.py build/toy12.xz --limit 12 --tilt 1097/1000
	xz -dc build/toy12.xz >build/toy12.txt
	xz -dc certs/toy12.xz | cmp build/toy12.txt -
	python3 src/check_toy.py certs/toy12.xz --state 3 2 0 1 0 2 0
	python3 -m unittest discover -s tests -p test_toy.py

.PHONY: verify-heat reproduce-heat
verify-heat: | build
	python3 src/check_lone_heat.py certs/heat --summary build/heat-verified.json
	cmp build/heat-verified.json certs/heat/summary.json
	python3 -m unittest discover -s tests -p 'test_lone_heat.py'

reproduce-heat: | build
	python3 src/lone_heat.py build/heat
	python3 src/check_lone_heat.py build/heat --summary build/heat-rebuilt.json
	cmp build/heat-rebuilt.json certs/heat/summary.json
	@for f in certs/heat/*.xz; do cmp "$$f" "build/heat/$$(basename "$$f")" || exit 1; done

.PHONY: test-cap-bounds
test-cap-bounds:
	python3 -m unittest discover -s tests -p 'test_cap_bounds.py'
	python3 scripts/cap_examples.py

.PHONY: reproduce-late4 wide-late4 verify-late4 post-late4
reproduce-late4: coarse-late4
	$(MAKE) wide-late4

wide-late4: build/factor_wide
	build/factor_wide 4 build/fws4full 230 from=build/fs4full.last coarse late
	$(MAKE) verify-late4

verify-late4: build/check_factor_wide
	xz -dc certs/fws4.delta.xz >build/fws4full.delta
	sha256sum -c certs/fws4.sha256
	build/check_factor_wide 4 build/fws4full late proof=build/fws4full.delta
	python3 scripts/embedded.py build/fws4full

post-late4: verify-late4 build/factor_post
	build/factor_post 4 build/fws4full build/fws4full.delta build/fws4full.open
	python3 scripts/late_match_test.py build/fws4full
	python3 scripts/post_switch.py --packed build/fws4full

build/factor_fold: src/factor_fold.cpp src/factor_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -lcrypto -o $@

.PHONY: test-fold
test-fold: build/factor_fold build/factor_wide
	python3 scripts/fold_test.py

.PHONY: check-fold4 unpack-factor4 unpack-late4
check-fold4: build/factor_fold
	python3 scripts/fold_files.py check fw4
	python3 scripts/fold_files.py check fws4

unpack-factor4: build/factor_fold
	python3 scripts/fold_files.py unpack fw4
	$(MAKE) verify-factor4

unpack-late4: build/factor_fold
	python3 scripts/fold_files.py unpack fws4
	$(MAKE) verify-late4

.PHONY: check-lone-coefficient
check-lone-coefficient: | build
	python3 scripts/lone_constant.py --lean >build/LoneDigits.lean
	cmp DoubleSix/LoneDigits.lean build/LoneDigits.lean
	python3 scripts/lone_constant.py

build/chapter_fold: src/chapter_fold.cpp src/score_rules.hpp src/audit_turns.hpp src/check_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@ -lcrypto

.PHONY: test-fold-chapters unpack-fold-chapters check-fold-chapters
test-fold-chapters: build/chapters build/check_chapters build/chapter_fold
	python3 scripts/chapter_fold_test.py
test: test-fold-chapters
unpack-fold-chapters: build/chapter_fold build/check_chapters
	python3 scripts/chapter_fold.py unpack $(CHART)
	build/check_chapters build/$(CHART) exact
check-fold-chapters: build/chapter_fold
	python3 scripts/chapter_fold.py check $(CHART)

.PHONY: check-switch
check-switch: | build
	python3 scripts/switch_book.py >build/SwitchData.lean
	cmp build/SwitchData.lean DoubleSix/SwitchData.lean
	python3 scripts/post_switch.py
	lake build DoubleSix.SwitchProof

.PHONY: check-home3
check-home3: | build
	for block in Data A B C D E F Final; do python3 scripts/home_book.py 3 --module $$block >build/Home3$$block.lean && cmp build/Home3$$block.lean DoubleSix/Home3$$block.lean || exit 1; done
	python3 scripts/home3.py --check
	lake build DoubleSix.Home3Final

.PHONY: check-parallel
check-parallel: | build
	python3 scripts/sheet.py $(N) --check DoubleSix
	python3 scripts/parallel_home.py $(N) --check
	lake build DoubleSix.Parallel$(N)Final

build/corridor: src/corridor.cpp src/contact_graph.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
build/check_corridor: src/check_corridor.cpp src/audit_turns.hpp src/check_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
.PHONY: check-corridor generate-corridor
check-corridor: build/check_corridor
	python3 scripts/corridor_files.py check
generate-corridor: build/corridor build/check_corridor
	python3 scripts/corridor_files.py generate
test: check-corridor

build/factor_rights: src/factor_rights.cpp src/factor_grid.hpp src/factor_graph.hpp src/factor_ops.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) -mavx512f -Wno-maybe-uninitialized -Wno-uninitialized $< -o $@
build/factor_plan: src/factor_plan.cpp src/factor_graph.hpp src/factor_ops.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) -mavx512f -Wno-maybe-uninitialized -Wno-uninitialized $< -o $@
build/check_hit_cache: src/check_hit_cache.cpp src/factor_grid.hpp src/factor_graph.hpp src/factor_ops.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) -mavx512f -Wno-maybe-uninitialized -Wno-uninitialized $< -o $@
.PHONY: check-hit-cache
check-hit-cache: build/check_hit_cache
	python3 scripts/measure.py build/check_hit_cache
build/hit_unfiltered: src/factor_rights.cpp src/factor_grid.hpp src/factor_graph.hpp src/factor_ops.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) -mavx512f -Wno-maybe-uninitialized -Wno-uninitialized -DDOUBLE_SIX_UNFILTERED $< -o $@
build/hit_lanes: src/factor_rights.cpp src/factor_grid.hpp src/factor_graph.hpp src/factor_ops.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) -mavx512f -Wno-maybe-uninitialized -Wno-uninitialized -DDOUBLE_SIX_CHECK_HITS $< -o $@
.PHONY: test-hit-cache
test-hit-cache: check-hit-cache build/hit_unfiltered build/hit_lanes
	python3 scripts/hit_test.py build/hit_unfiltered build/hit_lanes
.PHONY: plan-rights
plan-rights: build/factor_rights build/factor_plan
	build/factor_plan
	build/factor_rights 4 - 0 plan
	build/factor_rights 4 - 0 plan wide
build/check_rights: src/check_rights.cpp src/factor_scan.hpp src/factor_prices.hpp src/factor_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
.PHONY: test-rights
test-rights: build/factor_rights build/check_rights build/factor_wide
	python3 scripts/rights_test.py
build/factor_drift: src/factor_drift.cpp src/factor_grid.hpp src/factor_graph.hpp src/factor_ops.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) -mavx512f -Wno-maybe-uninitialized -Wno-uninitialized $< -o $@
build/check_drift: src/check_drift.cpp src/factor_prices.hpp src/factor_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
.PHONY: test-drift
test-drift: build/factor_rights build/check_rights build/factor_drift build/check_drift
	python3 scripts/drift_test.py
build/right_proof: src/right_proof.cpp src/factor_proof.hpp src/factor_prices.hpp src/factor_men.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
.PHONY: test-right-proof
test-right-proof: build/factor_rights build/check_rights build/right_proof
	python3 scripts/right_proof_test.py
build/factor_center: src/factor_center.cpp src/factor_grid.hpp src/factor_graph.hpp src/factor_ops.hpp | build
	$(CXX) $(CXXFLAGS) $(PAR) -mavx512f -Wno-maybe-uninitialized -Wno-uninitialized $< -o $@
.PHONY: test-center
test-center: build/factor_center build/factor_rights build/check_rights build/right_proof
	python3 scripts/center_test.py

.PHONY: dance
dance:
	python3 -m unittest discover -s tests -p test_dance.py -v
	python3 scripts/dance_census.py

build/block_probe: src/block_probe.cpp src/pass_block.hpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
build/block_sweep: src/block_sweep.cpp src/pass_block.hpp src/contact_graph.hpp | build
	$(CXX) $(CXXFLAGS) $< -o $@
.PHONY: test-blocks bench-blocks
test-blocks: build/block_probe
	python3 scripts/static_count.py
	python3 scripts/test_blocks.py
bench-blocks: build/block_sweep build/cube_lift build/check_fine
	python3 scripts/bench_blocks.py

.PHONY: test-pass unpack-pass pack-pass
PASSTOOLS = build/block_sweep build/cube_lift build/cutoff build/weights
unpack-pass: $(PASSTOOLS)
	python3 scripts/pass_archive.py unpack
test-pass: $(PASSTOOLS) build/check_fine build/check_weights
	python3 scripts/measure.py python3 scripts/pass_archive.py verify
	python3 scripts/pass_test.py
pack-pass: bench-blocks build/cutoff build/weights build/check_weights
	python3 scripts/pass_archive.py pack

.PHONY: test-local
test-local:
	python3 -m unittest discover -s tests -p test_local_gap.py -v
	python3 src/local_gap.py --census
