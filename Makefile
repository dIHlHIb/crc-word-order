PYTHON ?= python3
CXX ?= c++
CXXFLAGS ?= -O3 -std=c++20 -Wall -Wextra -pedantic
YOSYS ?= yosys

.PHONY: check regenerate rtl
check:
	$(PYTHON) verify.py
	$(PYTHON) tools/crosscheck.py
	$(PYTHON) experiment/check.py
	$(PYTHON) tools/extension_check.py
	$(PYTHON) tools/order_attack.py

regenerate:
	mkdir -p build
	$(CXX) $(CXXFLAGS) src/search.cpp -o build/search
	build/search > build/crc16-w24.csv
	cmp certificates/crc16-w24.csv build/crc16-w24.csv

rtl:
	@set -e; for fault in 0 1 2 3 4 5 6; do \
		$(YOSYS) -Q -T -q -p "read_verilog rtl/full24.v rtl/miter_$$fault.v; prep -top miter -flatten; memory_map; opt; sat -verify -prove ok 1"; \
		echo "Proved 96-bit recovery for fault $$fault"; \
	done
