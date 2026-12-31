module

public import MatrixChaos.Composition.Driver.Basic
public import MatrixChaos.Composition.Driver.Euler
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Moments.Jets
import MatrixChaos.Composition.Moments.Steps

/-! # The Euler product with the position held fixed

`coupleNVec V b τ x v k` is `(1 + b_{k-1} DΔV_{k-1}(x)) ⋯ (1 + b_0 DΔV_0(x)) v`: the Jacobian recursion of
the Euler composition of a flow driver `V` along the times `τ`, with the position frozen at `x`
(`sections/07-pf-composition.tex:60`, the process `N`). It is adapted to `k ↦ 𝓕 (τ k)`.
-/

public section

open MeasureTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {b : ℝ≥0 → ℝ≥0 → ℝ}

/-- The Jacobian recursion at the fixed position `x`, applied to `v`. -/
@[expose] noncomputable def coupleNVec
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (b : ℝ≥0 → ℝ≥0 → ℝ)
    (τ : ℕ → ℝ≥0) (x v : EuclideanSpace ℝ (Fin d)) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => v
  | k + 1, ω => coupleNVec V b τ x v k ω + b (τ k) (τ (k + 1)) •
      fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x (coupleNVec V b τ x v k ω)

/-- The frozen-position products are adapted. -/
theorem IsFlowDriver.measurable_coupleNVec (h : IsFlowDriver P 𝓕 s₀ Λ V) {N : ℕ} {τ : ℕ → ℝ≥0}
    (hτ : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) (x v : EuclideanSpace ℝ (Fin d)) :
    ∀ k ≤ N, Measurable[𝓕 (τ k)] (coupleNVec V b τ x v k) := by
  intro k
  induction k with
  | zero => exact fun _ => measurable_const
  | succ k ih =>
    intro hk
    obtain ⟨h0, h1, h2⟩ := hτ k hk
    have hD := (ih (Nat.le_of_succ_le hk)).mono (h.mono _ _ h0 h1) le_rfl
    have hΔ : ∀ y, StronglyMeasurable[𝓕 (τ (k + 1))]
        fun ω => V (τ (k + 1)) ω y - V (τ k) ω y := fun y =>
      (h.measurable_increment ⟨h0, h1⟩ ⟨h0.trans h1, le_rfl⟩ h2 y).stronglyMeasurable
    have hDΔ : StronglyMeasurable[𝓕 (τ (k + 1))] fun ω =>
        fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x :=
      measurable_fderiv_comp (m := 𝓕 (τ (k + 1)))
        (fun ω => (h.contDiff_increment _ _ ω).of_le (by norm_num)) hΔ measurable_const
    have hprod : Measurable[𝓕 (τ (k + 1))] fun ω =>
        fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x (coupleNVec V b τ x v k ω) :=
      (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
        (hDΔ.prodMk hD.stronglyMeasurable) :).measurable
    exact hD.add (hprod.fun_const_smul (b (τ k) (τ (k + 1))))

end MatrixChaos
