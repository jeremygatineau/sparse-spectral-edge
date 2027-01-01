export LEAN_NUM_THREADS ?= 2

.PHONY: lean audit comparator lean-replay note
lean:
	test -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib || lake exe cache get
	lake build
	$(MAKE) audit

audit:
	bash tools/audit.sh

comparator:
	set -e; for f in palomar/*/comparator.json; do bash tools/comparator.sh $$f; done

lean-replay:
	bash tools/lean_replay/replay.sh

note:
	set -e; cd note; for f in singular-values eigenvalues noise-sensitivity; do SOURCE_DATE_EPOCH=0 $(or $(TECTONIC),tectonic) -Z deterministic-mode $$f.tex; done
