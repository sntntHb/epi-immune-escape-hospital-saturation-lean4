# Lean 4 Mathematical Model Formalization of Two-Strain Immune-Escape Coexistence and Hospital-Capacity-Saturation Bifurcations and Oscillations

[![Verify Lean 4](https://github.com/sntntHb/epi-immune-escape-hospital-saturation-lean4/actions/workflows/verify-lean4.yml/badge.svg)](https://github.com/sntntHb/epi-immune-escape-hospital-saturation-lean4/actions/workflows/verify-lean4.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25560336.svg)](https://doi.org/10.5281/zenodo.25560336)

A standalone, zero-import **Lean 4.36.0** (`Init`-only) mathematical epidemiology model formalization and publication-ready manuscript ([**Compiled PDF**](paper/manuscript.pdf), [`paper/manuscript.tex`](paper/manuscript.tex), [`paper/PAPER.md`](paper/PAPER.md), [`scripts/generate_figures.py`](scripts/generate_figures.py)) analyzing:

1. **Two-Strain Competitive Exclusion & Asymmetric Immune Escape (Part A):**
   - Exact invasion threshold $\sigma_{12}^{\mathrm{crit}} = (R_1 - R_2)/(\kappa_1 R_2 (R_1 - 1))$ and coinfection-exclusion floor even at 100% immune escape.
   - Proof that an invading less-transmissible variant always enters protected coexistence (`R_{2|1} > 1 ∧ R_{1|2} > 1`) and never replaces the resident strain.
   - Exact product identity $R_{2|1} R_{1|2} = (1+\sigma_{12}\kappa_1(R_1-1))(1+\sigma_{21}\kappa_2(R_2-1)) \ge 1$ ruling out founder-effect mutual exclusion, and exact asymmetric strain-replacement criterion.
2. **Hospital-Capacity-Saturation SIRS Backward Bifurcation & Hopf Oscillations (Parts B–C):**
   - Exact critical hospital-saturation threshold $b_{\mathrm{crit}} = (\mu+\gamma_0+\gamma_h)(\mu+\omega+\gamma_0+\gamma_h)/((\mu+\omega)\gamma_h)$ and **Global Forward Capacity Theorem** ($b \le b_{\mathrm{crit}}, R_0^{\mathrm{hosp}} \le 1 \implies$ no sub-threshold equilibrium).
   - **Exact Jacobian Determinant Identity:** $\det J(I^*) = \frac{I^*}{1+bI^*} P'_{\mathrm{hosp}}(I^*)$, proving the lower backward-bifurcation branch is strictly a hyperbolic saddle ($\det J < 0$).
   - **Universal No-Hopf Oscillation Theorem:** whenever $\gamma_h \le 4(\mu+\omega)$, $\mathrm{tr}\,J(I^*) < 0$ strictly across ALL $b \ge 0, \beta > 0, I^* > 0$.
3. **Five Concrete Exact-Rational Witnesses (`RatQ`)**, including an explicit Hopf unstable focus (`tr J = 57/80 > 0, det J = 89/640 > 0`) generating sustained periodic hospital-collapse epidemic limit cycles.

## Visual Figures (Reproducible Vector SVGs)

![Figure 1: Two-Strain Immune-Escape Phase Diagram](paper/figures/fig1_immune_escape_phase_diagram.svg)

![Figure 2: Hospital-Capacity-Saturation Backward Bifurcation](paper/figures/fig2_hospital_saturation_bifurcation.svg)

![Figure 3: Hospital-Saturation Hopf Limit-Cycle Oscillations](paper/figures/fig3_hospital_hopf_limit_cycle.svg)

## Verification

```bash
lean -o ImmuneEscapeHospitalSaturation.olean ImmuneEscapeHospitalSaturation.lean
python3 verify_all.py
python3 scripts/generate_figures.py
```

## Scope & Limitations

This repository provides a **machine-checked mathematical model formalization** of exact algebraic, equilibrium, bifurcation, and planar Jacobian stability theorems for idealized deterministic SIRS models over arbitrary ordered fields. It does **not** claim to resolve empirical public-health, clinical, or healthcare-capacity planning questions in real-world populations.

## Citation & Permanent Archive
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25560336`](https://doi.org/10.5281/zenodo.25560336)
- **Zenodo Concept DOI (all versions):** [`10.5281/zenodo.25560335`](https://doi.org/10.5281/zenodo.25560335)
