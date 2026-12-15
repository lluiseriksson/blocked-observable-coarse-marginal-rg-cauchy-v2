# Verification Report — ARR-2026-70T922KQ6294MT24 (Version 2)

- **Canonical PDF SHA-256:** `b1f01abab926f2374860127a305967dbd015ef154b82157be09858890c25e718`
- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (standalone zero-Mathlib, `packages = []`, `-DwarningAsError=true`)
- **Audited Headline Declarations:** `63` across 5 modules:
  - `RangeSumAlgebra` (11)
  - `CoarseMarginalTower` (14)
  - `TransportAndTruncation` (12)
  - `BlockingLipschitzFloor` (13)
  - `SummabilityObstructions` (13)
- **Axiom Audit (`lean/AuditAxioms.lean`):** All `63/63` declarations depend strictly on `[propext, Classical.choice, Quot.sound]` (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` warnings).
- **AST Zero-Float Audit & Exact Rational/SymPy Suite:** `0` float/complex literals or forbidden float APIs across `src/verify_zero_float.py` and `tests/test_blocked_rg_cauchy.py`; `5/5` suites PASS; `6/6` `pytest -v -W error` tests PASS; deterministic summary archived in `data/verification_summary.json`.
- **PDF Presentation & Hygiene Gate:** Stamped on Page 1 via `stamp_airr_pdf.py --backend matplotlib`; `check_pdf_presentation.py` PASSED (`0` errors); `0` legacy-archive references, `0` deprecated affiliation strings, `0` invalid ORCID strings.
