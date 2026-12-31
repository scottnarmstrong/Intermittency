module

public import MatrixChaos.Composition.Kunita.Back.Grid
public import MatrixChaos.Composition.Instance.Driver
import MatrixChaos.Composition.Backward.Partition
import MatrixChaos.Composition.Jacobian.Block
import MatrixChaos.Composition.Kunita.Forward.OneStep

/-! # The one-step Jacobian error of the backward Euler scheme

For a step `[u', u] ⊂ [0, t]` of length `δ`, the Jacobian of the backward Euler composition on `N`
substeps differs from the one-step expression `1 + √g(u') D(W_u - W_{u'})(y)` by `R` with
`E ‖R v‖² ≤ C (δ + η²) δ ‖v‖²`, uniformly in `N`, `y` and `v`, where `η` bounds the oscillation of
`√g` on `[u', u]` (the Jacobian block error `IsFlowDriver.exists_fderiv_flowEuler_block_le` for the
reversed noise; `sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}

/-- **The Jacobian block error of the backward Euler scheme.** -/
theorem compEulerBack_exists_jac_step_sq_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (t : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u' u : ℝ≥0}, u' ≤ u → u ≤ t → ∀ {η : ℝ},
      (∀ a ∈ Set.Icc u' u, ∀ b ∈ Set.Icc u' u, |Real.sqrt (g a) - Real.sqrt (g b)| ≤ η) →
      ∀ {N : ℕ}, 0 < N → ∀ y v : EuclideanSpace ℝ (Fin d),
      MemLp (fun ω => fderiv ℝ (compEulerBack W g u' u N ω) y v - v -
        Real.sqrt (g u') • fderiv ℝ (fun z => W u ω z - W u' ω z) y v) 2 P ∧
      ∫ ω, ‖fderiv ℝ (compEulerBack W g u' u N ω) y v - v -
          Real.sqrt (g u') • fderiv ℝ (fun z => W u ω z - W u' ω z) y v‖ ^ 2 ∂P ≤
        C * (((u - u' : ℝ≥0) : ℝ) + η ^ 2) * ((u - u' : ℝ≥0) : ℝ) * ‖v‖ ^ 2 := by
  have h := hW.isFlowDriver_rev hd hQ t
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp hg).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le⟩)
  obtain ⟨C, hC0, hC⟩ := h.exists_fderiv_flowEuler_block_le (b := fun _ v => Real.sqrt (g (t - v)))
    hB0 (fun a a' _ _ => by simpa using hB (t - a') ⟨zero_le, tsub_le_self⟩)
  refine ⟨C, hC0, fun {u' u} hu'u hut {η} hη {N} hN y v => ?_⟩
  have h1 : t - u ≤ t - u' := tsub_le_tsub_left hu'u t
  obtain ⟨τ, Y, hτm, hτ0, hτN, hτle, hτg, -, -, -⟩ := exists_kunita_stoppedEuler
    (V := revNoise W t) (b := fun _ v => Real.sqrt (g (t - v))) h1 hN y
  have hu't : u' ≤ t := hu'u.trans hut
  have hτI : ∀ i ≤ N, t - τ i ∈ Set.Icc u' u := fun i hi => by
    rw [hτg i hi]
    have e1 : kunitaGrid (t - u) (t - u') N i ≤ t - u' := kunitaGrid_le h1 hi
    have e2 : t - u ≤ kunitaGrid (t - u) (t - u') N i := le_kunitaGrid i
    exact ⟨(tsub_tsub_cancel_of_le hu't).symm.le.trans (tsub_le_tsub_left e1 t),
      (tsub_le_tsub_left e2 t).trans_eq (tsub_tsub_cancel_of_le hut)⟩
  have hτN' : t - τ N = u' := by rw [hτN, tsub_tsub_cancel_of_le hu't]
  have hτ0' : t - τ 0 = u := by rw [hτ0, tsub_tsub_cancel_of_le hut]
  obtain ⟨hmem, hR⟩ := hC N τ hτm (hτ0 ▸ zero_le) (fun n => (hτle n).trans tsub_le_self) (|η|) (abs_nonneg _)
    (fun k hk => by
      refine (abs_le.2 ?_).trans (le_abs_self η)
      have := hη _ (hτI (k + 1) hk) u' ⟨le_rfl, hu'u⟩
      simpa only [hτN'] using abs_le.1 this) y v
  have hΔ : (τ N : ℝ) - τ 0 = ((u - u' : ℝ≥0) : ℝ) := by
    rw [hτN, hτ0, NNReal.coe_sub hu'u, NNReal.coe_sub hu't, NNReal.coe_sub hut]
    ring
  have hlist : gridOn (t - u) (t - u') N = (List.range (N + 1)).map τ :=
    List.map_congr_left fun i hi => (hτg i (Nat.lt_succ_iff.1 (List.mem_range.1 hi))).symm
  have he : ∀ ω, compEulerBack W g u' u N ω =
      flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v))) ((List.range (N + 1)).map τ) ω :=
    fun ω => by rw [compEulerBack_eq_flowEuler_horizon hu'u hut hN, hlist]
  have hf : ∀ ω, (fun z => revNoise W t (τ N) ω z - revNoise W t (τ 0) ω z) =
      fun z => W u ω z - W u' ω z := fun ω => by
    funext z
    simp only [revNoise, hτN', hτ0']
    abel
  have hc : (fun (_ : ℝ≥0) v => Real.sqrt (g (t - v))) (τ 0) (τ N) = Real.sqrt (g u') := by
    simp only [hτN']
  simp only [hf, hc, hΔ, sq_abs] at hmem hR
  simp only [he]
  exact ⟨hmem, hR⟩

end MatrixChaos
