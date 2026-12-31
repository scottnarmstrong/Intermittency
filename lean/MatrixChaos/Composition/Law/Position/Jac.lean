module

public import MatrixChaos.Composition.Driver.Basic
public import MatrixChaos.Composition.Driver.Euler
import MatrixChaos.Composition.Driver.Measurable
public import MatrixChaos.Composition.Law.Position.Chain

/-! # Jacobians along the Euler scheme

The derivative of the Euler composition over `τ 0, …, τ N` at `y` is the recursion
`D_{k+1} = (1 + b • DΔV_k (X_k)) D_k`, with `X_k` the positions of the scheme; the entries of
`D_k` are adapted to `𝓕 (τ k)`.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {r Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {b : ℝ≥0 → ℝ≥0 → ℝ}
  {τ : ℕ → ℝ≥0} {y : EuclideanSpace ℝ (Fin d)}

/-- The Jacobians of the Euler scheme along `τ`. -/
@[expose] noncomputable def eulerJac (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 → ℝ≥0 → ℝ) (τ : ℕ → ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    ℕ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)
  | 0 => 1
  | k + 1 => (1 + b (τ k) (τ (k + 1)) • fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z)
      (eulerPos V b τ y ω k)) * eulerJac V b τ y ω k

theorem fderiv_flowEuler_map_range (hV : ∀ u ω, Differentiable ℝ (V u ω)) (ω : Ω) (N : ℕ) :
    fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) y = eulerJac V b τ y ω N := by
  induction N with
  | zero => exact fderiv_id
  | succ N ih =>
    have hlast : ((List.range (N + 1)).map τ).getLast? = some (τ N) := by
      rw [List.getLast?_map, List.getLast?_range]
      rfl
    rw [List.range_succ (n := N + 1), List.map_append, List.map_singleton,
      fderiv_flowEuler_concat hV hlast, flowEuler_map_range_apply, ih]
    rfl

/-- The `(i, j)` entry of a linear map of `ℝ^d`, as a continuous linear functional. -/
@[expose] noncomputable def jacEntry (i j : Fin d) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single j 1))

theorem jacEntry_mul (A D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    jacEntry i j (A * D) = ∑ c, jacEntry c j D * jacEntry i c A := by
  have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (D (EuclideanSpace.single j 1))
  simp only [jacEntry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    mul_apply_eq_comp]
  conv_lhs => rw [← h]
  simp [map_sum, mul_comm]

/-- The Jacobians along the scheme are adapted. -/
theorem measurable_eulerJac (h : IsFlowDriver P 𝓕 r Λ V) (hτ : Monotone τ) (hr : r ≤ τ 0)
    (hΛ : ∀ k, τ k ≤ Λ) (k : ℕ) :
    StronglyMeasurable[𝓕 (τ k)] fun ω => eulerJac V b τ y ω k := by
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    let _ : MeasurableSpace Ω := 𝓕 (τ (k + 1))
    have hk : r ≤ τ k := hr.trans (hτ (Nat.zero_le k))
    have hk' : τ k ≤ τ (k + 1) := hτ (Nat.le_succ k)
    have hY : Measurable fun ω => eulerPos V b τ y ω k :=
      (measurable_eulerPos h hτ hr hΛ k).mono (h.mono _ _ hk hk') le_rfl
    have hA : StronglyMeasurable[𝓕 (τ (k + 1))] fun ω => fderiv ℝ
        (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) (eulerPos V b τ y ω k) :=
      measurable_fderiv_comp (f := fun ω z => V (τ (k + 1)) ω z - V (τ k) ω z)
        (fun ω => ((h.smooth _ ω).sub (h.smooth _ ω)).of_le (by norm_num))
        (fun z => (h.measurable_increment ⟨hk, hk'⟩ ⟨hk.trans hk', le_rfl⟩ (hΛ _) z).stronglyMeasurable)
        hY
    have hD : StronglyMeasurable[𝓕 (τ (k + 1))] fun ω => eulerJac V b τ y ω k :=
      ih.mono (h.mono _ _ hk hk')
    have hS : StronglyMeasurable[𝓕 (τ (k + 1))] fun ω => (1 : EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d)) + b (τ k) (τ (k + 1)) • fderiv ℝ
          (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) (eulerPos V b τ y ω k) :=
      stronglyMeasurable_const.add (hA.fun_const_smul _)
    exact hS.mul hD

end MatrixChaos
