module

public import MatrixChaos.Composition.Kunita.Back.Grid
public import MatrixChaos.Composition.Instance.Driver
import MatrixChaos.Composition.Backward.Partition
import MatrixChaos.Composition.Kunita.Forward.OneStep
import MatrixChaos.Composition.L2.Refinement

/-! # The one-step error of the backward Euler scheme

For a step `[u', u] ⊂ [0, t]` of length `δ`, the backward Euler composition on `N` equal substeps
(the composition of the reversed noise `W_t - W_{t-v}` over `[t - u, t - u']`, coefficient `√g(t - v)`)
differs from the single Euler step at the left coefficient `√g u'` by
`E ‖Y^N(y) - y - √g(u') (W_u(y) - W_{u'}(y))‖² ≤ C (δ + η²) δ`, uniformly in `N` and `y`, where `η`
bounds the oscillation of `√g` on `[u', u]`; and its displacement has `q`-th moment `≤ K δ^{q/2}`
(the block error and the displacement bound of the refinement recursion `flowDriver_exists_block_le`,
`flowDriver_exists_position_sub_le`; `sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}

/-- **The block error of the backward Euler scheme.** -/
theorem compEulerBack_exists_step_sq_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (t : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u' u : ℝ≥0}, u' ≤ u → u ≤ t → ∀ {η : ℝ},
      (∀ a ∈ Set.Icc u' u, ∀ b ∈ Set.Icc u' u, |Real.sqrt (g a) - Real.sqrt (g b)| ≤ η) →
      ∀ {N : ℕ}, 0 < N → ∀ y : EuclideanSpace ℝ (Fin d),
      MemLp (fun ω => compEulerBack W g u' u N ω y - y -
        Real.sqrt (g u') • (W u ω y - W u' ω y)) 2 P ∧
      ∫ ω, ‖compEulerBack W g u' u N ω y - y - Real.sqrt (g u') • (W u ω y - W u' ω y)‖ ^ 2 ∂P ≤
        C * (((u - u' : ℝ≥0) : ℝ) + η ^ 2) * ((u - u' : ℝ≥0) : ℝ) := by
  have h := hW.isFlowDriver_rev hd hQ t
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp hg).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le⟩)
  obtain ⟨C, hC0, hC⟩ := flowDriver_exists_block_le h (b := fun _ v => Real.sqrt (g (t - v))) hB0
    (fun a a' _ _ => by simpa using hB (t - a') ⟨zero_le, tsub_le_self⟩) (q := 2) le_rfl
  refine ⟨C, hC0, fun {u' u} hu'u hut {η} hη {N} hN y => ?_⟩
  have h1 : t - u ≤ t - u' := tsub_le_tsub_left hu'u t
  obtain ⟨τ, Y, hτm, hτ0, hτN, hτle, hτg, hY0, hYN, hrec⟩ := exists_kunita_stoppedEuler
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
  have hosc : ∀ i, 0 ≤ i → i < N → |Real.sqrt (g (t - τ (i + 1))) - Real.sqrt (g (t - τ N))| ≤ η :=
    fun i _ hi => by
      rw [hτN']
      exact hη _ (hτI (i + 1) hi) u' ⟨le_rfl, hu'u⟩
  obtain ⟨hmem, -, hR⟩ := hC τ Y hτm (hτ0 ▸ zero_le) (fun n => (hτle n).trans tsub_le_self)
    (by rw [show Y 0 = fun _ => y from funext hY0]; exact measurable_const) hrec 0 N (Nat.zero_le _)
    (|η|) (abs_nonneg _) (fun i hi hiN => (hosc i hi hiN).trans (le_abs_self η))
  have hΔ : (τ N : ℝ) - τ 0 = ((u - u' : ℝ≥0) : ℝ) := by
    rw [hτN, hτ0, NNReal.coe_sub hu'u, NNReal.coe_sub hu't, NNReal.coe_sub hut]
    ring
  have he : ∀ ω, compEulerBack W g u' u N ω y - y - Real.sqrt (g u') • (W u ω y - W u' ω y) =
      Y N ω - Y 0 ω - Real.sqrt (g (t - τ N)) •
        (revNoise W t (τ N) ω (Y 0 ω) - revNoise W t (τ 0) ω (Y 0 ω)) := fun ω => by
    rw [compEulerBack_eq_flowEuler_horizon hu'u hut hN, hYN ω, hY0 ω, hτN', hτ0, hτN]
    simp only [revNoise, tsub_tsub_cancel_of_le hu't, tsub_tsub_cancel_of_le hut,
      sub_sub_sub_cancel_left]
    rfl
  simp only [he, hΔ, Nat.cast_ofNat, div_self (two_ne_zero' ℝ), Real.rpow_one, sq_abs] at hR hmem ⊢
  exact ⟨hmem, hR⟩

/-- **The displacement of the backward Euler scheme.** -/
theorem compEulerBack_exists_disp_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (t : ℝ≥0) {m : ℕ} (hm : 1 ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u' u : ℝ≥0}, u' ≤ u → u ≤ t → ∀ {N : ℕ}, 0 < N →
      ∀ y : EuclideanSpace ℝ (Fin d),
      MemLp (fun ω => compEulerBack W g u' u N ω y - y) ((2 * m : ℕ) : ℝ≥0∞) P ∧
      ∫ ω, ‖compEulerBack W g u' u N ω y - y‖ ^ (2 * m) ∂P ≤ K * ((u - u' : ℝ≥0) : ℝ) ^ m := by
  have h := hW.isFlowDriver_rev hd hQ t
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp hg).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le⟩)
  obtain ⟨K, hK0, hK⟩ := flowDriver_exists_position_sub_le h (b := fun _ v => Real.sqrt (g (t - v))) hB0
    (fun a a' _ _ => by simpa using hB (t - a') ⟨zero_le, tsub_le_self⟩) (q := 2 * m) (by omega)
  refine ⟨K, hK0, fun {u' u} hu'u hut {N} hN y => ?_⟩
  have h1 : t - u ≤ t - u' := tsub_le_tsub_left hu'u t
  have hu't : u' ≤ t := hu'u.trans hut
  obtain ⟨τ, Y, hτm, hτ0, hτN, hτle, -, hY0, hYN, hrec⟩ := exists_kunita_stoppedEuler
    (V := revNoise W t) (b := fun _ v => Real.sqrt (g (t - v))) h1 hN y
  obtain ⟨hmem, hint⟩ := hK τ Y hτm (hτ0 ▸ zero_le) (fun n => (hτle n).trans tsub_le_self)
    (by rw [show Y 0 = fun _ => y from funext hY0]; exact measurable_const) hrec 0 N (Nat.zero_le _)
  have hΔ : (τ N : ℝ) - τ 0 = ((u - u' : ℝ≥0) : ℝ) := by
    rw [hτN, hτ0, NNReal.coe_sub hu'u, NNReal.coe_sub hu't, NNReal.coe_sub hut]
    ring
  have hq : ((2 * m : ℕ) : ℝ) / 2 = m := by push_cast; ring
  rw [hΔ, hq, Real.rpow_natCast] at hint
  have he : ∀ ω, compEulerBack W g u' u N ω y - y = Y N ω - Y 0 ω := fun ω => by
    rw [compEulerBack_eq_flowEuler_horizon hu'u hut hN, hYN ω, hY0 ω]
    rfl
  simp only [he]
  exact ⟨by simpa using hmem, hint⟩

end MatrixChaos
