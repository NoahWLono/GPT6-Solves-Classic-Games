CXX ?= g++
CXXFLAGS ?= -O3 -std=c++20 -Wall -Wextra
PAR ?= -fopenmp -march=native
export OMP_NUM_THREADS ?= 3
export PYTHONPATH := src
.PHONY: test small exact proof matrix verify-matrix clean-test paper
build:
	mkdir -p build
build/exact: src/exact.cpp src/bear.hpp | build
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
exact: small
	build/exact time 15 >build/time15.txt
	xz -dc certs/time15.txt.xz | cmp build/time15.txt -
	python3 src/verify.py time 15 certs/time15.txt.xz
	build/exact win 6 >build/win6.txt
	xz -dc certs/win6.txt.xz | cmp build/win6.txt -
	python3 src/verify.py win 6 certs/win6.txt.xz
test: small build/bounds build/check_bounds
	python3 scripts/matrix_test.py
proof:
	lake build
matrix: build/bounds
	python3 scripts/measure.py build/bounds 15 build/b15.bin
verify-matrix: build/check_bounds
	python3 src/verify.py time 15 certs/time15.txt.xz --graph build/g15
	python3 scripts/measure.py build/check_bounds build/g15 build/b15.bin

.PHONY: contact verify-contact renew
build/contact: src/contact.cpp | build
	$(CXX) $(CXXFLAGS) $(PAR) $< -o $@
build/check_contact: src/check_contact.cpp | build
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
