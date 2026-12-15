# Coarse-Marginal Calculus for Blocked Observables in Finite Lattice Renormalization (ARR-2026-70T922KQ6294MT24, Version 2)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Canonical Record:** https://airr.science/papers/ARR-2026-70T922KQ6294MT24/  
**Release Tag:** `v1.0.1`

## Overview

This repository contains the complete Version 2 manuscript (`paper.pdf`, `paper.tex`, `references.bib`, `figures/*.pdf`), standalone zero-Mathlib **Lean 4.36.0** formalization (**63 audited headline theorems** across 5 modules + `AuditAxioms.lean`), and AST-audited zero-float **Python/SymPy + pytest** verification suite for AIRR.SCIENCE Record `ARR-2026-70T922KQ6294MT24`.

Version 2 explicitly retracts all unproved 4D continuum SU(N_c) Yang-Mills, Balaban small/large-field stability, and continuum RG-Cauchy convergence assertions from Version 1, and proves unconditionally over finite rational spaces:
1. **Coarse-Marginal Pushforward Calculus & Multi-Scale RG Tower (`lean/CoarseMarginalTower.lean`, 14 theorems):** exact RG identity, pushforward functoriality, l1 data-processing contraction, sharp half-oscillation expectation bound with 2-point saturation, exact dual indicator characterization `||u - v||_1 = 2(E_u 1_{u>=v} - E_v 1_{u>=v})`, multi-scale tower telescoping, coupled geometric + remainder tail bound, and necessity of l1-Cauchy coarse marginals.
2. **Sharp Conditioning/Truncation, Transport, and Discrete Duhamel (`lean/TransportAndTruncation.lean`, 12 theorems):** exact conditioning identity sharpening v1 Lemma 7.3 by factor 2 to `(hi - lo)(1 - s)`, exact `||w - w|_S||_1 = 2(1 - s)` and parametric saturation witness, pushed coupling transport, exact Boltzmann-tilt covariance identity `E_{w1}[f] - E_{w0}[f] = Cov_{w0}(f, phi) / E_{w0}[phi]`, discrete Duhamel telescope, convex-interpolation step identity, and unified two-channel finite-lattice RG step decomposition.
3. **Blocking Lipschitz Floors, Nonlinear Influence Conservation, and 4D Volume Obstructions (`lean/BlockingLipschitzFloor.lean`, 13 theorems):** flat-preservation floor `K >= 1` refuting v1 Assumption 3.6 `(H-LIP)` in unscaled metrics, metric-rescaling artifact `K >= lambda_c / lambda_f`, iterated flatness floor, exact sup-Lipschitz constants for pair averaging (`1`) and Abelian path product (`2`), nonlinear total-influence conservation `sum I_i >= 1` and `n sum I_i^2 >= 1` attained by uniform averaging, coordinate-max and quadratic-observable obstructions, and 4D Lemma 7.5 volume-factor obstructions (`16^k * 4^-k = 4^k`, l2-root exact cancellation `4^k * 4^-k = 1`, sharp phase boundary `V*q < 1`).
4. **Multi-Scale Summability Criteria, Coherent Zigzag, and Remark 5.3 Erratum (`lean/SummabilityObstructions.lean`, 13 theorems):** non-Oresme triadic divergence `sum_{k<3^n} 1/(k+1) >= 1 + (2/3)n` vs `4^-k` rescue (`< 4/3`), harmonic-free `(F-SQRT)` block-sequence witness (`sum sigma_i = n`, `sum sigma_i^2 = (1 - 4^-n)/3 < 1/3`), Cauchy-Schwarz ceiling, coupled multi-scale Cauchy criterion, coherent block-mean invariance and coherent zigzag refutation of v1 Remark 9.1, and exact algebraic certificate for v1 Remark 5.3 (`2^10 = 1024 > 210`; `1668` pinned at `eps = 1/20` where `(21/10)^10 = 1667.988...`; amplitude-halving multiplier `2^p = 1024`).

## Reproducibility

```bash
# 1. Build standalone Lean 4.36.0 formalization (-DwarningAsError=true, 0 external deps)
lake build
lake env lean lean/AuditAxioms.lean

# 2. Run AST zero-float audit, exact rational/SymPy suite, and pytest -W error
python3 src/verify_zero_float.py
pytest -v -W error tests/
```
