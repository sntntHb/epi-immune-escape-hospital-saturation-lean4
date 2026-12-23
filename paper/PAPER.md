# Two-Strain Immune-Escape Coexistence and Hospital-Capacity-Saturation Bifurcations and Oscillations: A Machine-Checked Lean 4 Formalization

**Author:** Keito Takeyama  
**Compiled PDF:** [`paper/manuscript.pdf`](manuscript.pdf)  
**LaTeX Manuscript:** [`paper/manuscript.tex`](manuscript.tex)  
**Lean 4 Formalization:** [`ImmuneEscapeHospitalSaturation.lean`](../ImmuneEscapeHospitalSaturation.lean) (Lean 4.36.0, `Init`-only, zero imports)  
**Reproducible Figures:** [`scripts/generate_figures.py`](../scripts/generate_figures.py)

## Visual Summary

### Figure 1: Two-Strain Immune-Escape Invasion & Coexistence Phase Diagram
![Figure 1](figures/fig1_immune_escape_phase_diagram.svg)

### Figure 2: Hospital-Capacity-Saturation Backward Bifurcation & Saddle Collapse
![Figure 2](figures/fig2_hospital_saturation_bifurcation.svg)

### Figure 3: Hospital-Saturation Hopf Limit-Cycle Oscillations (RK4 Simulation at Lean Witness 4)
![Figure 3](figures/fig3_hospital_hopf_limit_cycle.svg)

## Theorem Correspondence Table (Paper ↔ Lean 4)

| Part | Mathematical Result | Lean 4 Theorem (`ImmuneEscapeHospitalSaturation`) |
|---|---|---|
| Part A | Single-strain SIRS equilibrium conservation | `resident_equilibrium_simplex_conservation` |
| Part A | Complete cross-immunity competitive exclusion | `complete_cross_immunity_exclusion` |
| Part A | Exact immune-escape threshold `R_{2|1} > 1 ↔ σ_{12} > σ_{12}^crit` | `immune_escape_invasion_threshold_iff` |
| Part A | Coinfection-exclusion floor at 100% escape | `full_immune_escape_feasibility_iff` |
| Part A | Less-transmissible invading variant coexists, never replaces | `less_transmissible_variant_coexists_never_replaces` |
| Part A | Exact product `R_{2|1} R_{1|2} ≥ 1` (no founder exclusion) | `mutual_invasion_product_identity_and_no_exclusion` |
| Part A | Asymmetric strain replacement iff `σ_{21} < σ_{21}^crit` | `asymmetric_strain_replacement_iff` |
| Part B | Exact quadratic normal form & fixed-point equivalence | `hospital_poly_quadratic_expansion`, `hospital_fixed_point_iff` |
| Part B | Threshold linear coefficient `a_1 = (μ+ω)γ_h(b_crit - b)` | `hospital_a1_at_threshold_identity` |
| Part B | **Global Forward Capacity Theorem (`b ≤ b_crit, R_0^hosp ≤ 1`)** | `hospital_global_forward_no_subthreshold_eq` |
| Part B | Converse backward bifurcation root & sub-threshold bistability | `hospital_backward_bifurcation_threshold_root`, `hospital_subthreshold_bistability_positive_roots` |
| Part B | Supercritical endemic uniqueness | `hospital_supercritical_uniqueness` |
| Part C | **Exact Jacobian Determinant Identity `det J = (I/(1+bI)) P'(I)`** | `hospital_jacobian_det_eq_poly_deriv` |
| Part C | Lower backward branch is strictly a hyperbolic saddle | `hospital_lower_branch_hyperbolic_saddle`, `hospital_supercritical_det_pos` |
| Part C | AM–GM saturation trace ceiling (`b γ_h I/(1+bI)^2 ≤ γ_h/4`) | `hospital_trace_amgm_upper_bound` |
| Part C | **Universal No-Hopf Oscillation Theorem (`γ_h ≤ 4(μ+ω)`)** | `universal_no_hopf_oscillation_criterion`, `hopf_instability_necessary_condition` |

## Scope & Limitations

This repository formalizes exact algebraic, bifurcation, and planar Jacobian stability theorems for idealized deterministic SIRS models over arbitrary ordered fields. It does **not** claim to resolve empirical public-health, clinical, or healthcare-capacity outcomes in real-world populations.
