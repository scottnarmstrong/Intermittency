module

import MatrixChaos.Provider.variance_sepChaos_lower_bound
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.chat
public import MatrixChaos.Frozen.Defs.jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `variance_sepChaos_lower_bound`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:471-476`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

/-- Theorem 5.1(i), variance part: let `β ≠ 0`, `𝖢 = Ĉ`, `k₀` satisfy (K2) with `κ₀ = 1`, `e ∈ S^{d-1}`, and
`v ∈ C_c^∞(ℝ^d; ℝ^d)` with `div v = 0`, `v ≠ 0`. For every `t > 0`, (e.cmp.div):
`Var(∫ v · (E_t e) dx) ≥ β² ∫_0^t ∬ k₀(e^s(x - y)) v(x) · E[(Ge) ⊗ (Ge)] v(y) dx dy ds > 0`, with
`E[(Ge) ⊗ (Ge)]_ik = ∑_{j,l} Ĉ_ijkl e_j e_l` for `G` of covariance `Ĉ`. If `γ = β² < d`, then `Var Z > 0` for
every `L²(P)` limit `Z` of `∫ v · (E_t e) dx` as `t → ∞` (this is `Var(⟨v, M e⟩)` for the limit `M` of Theorem
4.4). Stated for every jointly measurable version `E'` of `E`. -/
theorem variance_sepChaos_lower_bound (hd : 2 ≤ d) {β : ℝ} (hβ : β ≠ 0)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hvc : HasCompactSupport v) (hdiv : ∀ x, (jacobian v x).trace = 0) (hv0 : v ≠ 0) :
    (∀ t : ℝ≥0, 0 < t →
      β ^ 2 * ∫ s in (0 : ℝ)..t, ∫ x, ∫ y, k₀ (Real.exp s • (x - y)) *
          (v x ⬝ᵥ (Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l) *ᵥ v y)) ≤
        variance (fun ω => ∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)) P ∧
      0 < β ^ 2 * ∫ s in (0 : ℝ)..t, ∫ x, ∫ y, k₀ (Real.exp s • (x - y)) *
          (v x ⬝ᵥ (Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l) *ᵥ v y))) ∧
    (β ^ 2 < d → ∀ Z : Ω → ℝ, MemLp Z 2 P →
      Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω => (∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)) - Z ω) 2 P)
        atTop (𝓝 0) →
      0 < variance Z P) :=
  by exact MatrixChaos.Provider.variance_sepChaos_lower_bound hd hβ hk₀ hX hE' he hv hvc hdiv hv0

end MatrixChaos
