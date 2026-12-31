module

public import MatrixChaos.Composition.Instance.Driver
public import MatrixChaos.Frozen.Defs.IsCompFlow
import MatrixChaos.Composition.Forward.Limit
import MatrixChaos.Composition.Kunita.Forward.Adapted
import MatrixChaos.Composition.Kunita.Forward.OneStep
import MatrixChaos.Composition.Kunita.Strat.Fatou
import MatrixChaos.Composition.L2.Refinement

/-! # Moments of the displacement of the flow

For an `IsCompFlow` `φ` and `u ≤ u' ≤ T`, `E ‖φ_{u,u'}(y) - y‖^{2m} ≤ K (u' - u)^m`, uniformly in
`y`: the displacement of the Euler positions along the grids of `[u, u']` has this bound
(`flowDriver_exists_position_sub_le`), and `φ_{u,u'}(y)` is their `L²` limit, so Fatou's lemma passes
the bound to the limit (`sections/07-pf-composition.tex:3`; the fourth moments of the steps and the
eighth moments of the positions for the Stratonovich sums, third clause of Proposition 3.3(i)).
-/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **The moments of the displacement of the flow.** -/
theorem compFlow_exists_lintegral_displacement_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) (T : ℝ≥0) {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u u' : ℝ≥0}, u ≤ u' → u' ≤ T → ∀ y : EuclideanSpace ℝ (Fin d),
      ∫⁻ ω, ‖φ u u' ω y - y‖ₑ ^ (2 * m) ∂P ≤ ENNReal.ofReal (K * ((u' - u : ℝ≥0) : ℝ) ^ m) := by
  have h := hW.isFlowDriver_forward hd hQ 0 T
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp hg).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le⟩)
  obtain ⟨K, hK0, hK⟩ := flowDriver_exists_position_sub_le h (b := fun u _ => Real.sqrt (g u)) hB0
    (fun a a' _ ha' => by simpa using hB a ⟨zero_le, ha'.trans' (by assumption)⟩) (q := 2 * m)
    (by omega)
  refine ⟨K, hK0, fun {u u'} huu' hu' y => ?_⟩
  have hbd : ∀ n : ℕ, ∫⁻ ω, ‖flowEuler (fun u ω y => -W u ω y) (fun u _ => Real.sqrt (g u))
      (gridOn u u' (n + 1)) ω y - y‖ₑ ^ (2 * m) ∂P ≤
      ENNReal.ofReal (K * ((u' - u : ℝ≥0) : ℝ) ^ m) := fun n => by
    obtain ⟨τ, Y, hτm, hτ0, hτN, hτle, -, hY0, hYN, hrec⟩ := exists_kunita_stoppedEuler
      (V := fun u ω y => -W u ω y) (b := fun u _ => Real.sqrt (g u)) huu' n.succ_pos y
    obtain ⟨hmem, hint⟩ := hK τ Y hτm (hτ0 ▸ zero_le) (fun n => (hτle n).trans hu')
      (by rw [show Y 0 = fun _ => y from funext hY0]; exact measurable_const) hrec 0 (n + 1)
      (Nat.zero_le _)
    have hΔ : (τ (n + 1) : ℝ) - τ 0 = ((u' - u : ℝ≥0) : ℝ) := by
      rw [hτN, hτ0, NNReal.coe_sub huu']
    have hq : ((2 * m : ℕ) : ℝ) / 2 = m := by push_cast; ring
    rw [hΔ, hq, Real.rpow_natCast] at hint
    have hY0' : ∀ ω, Y 0 ω = y := hY0
    have e : ∀ ω, ‖flowEuler (fun u ω y => -W u ω y) (fun u _ => Real.sqrt (g u))
        (gridOn u u' (n + 1)) ω y - y‖ₑ ^ (2 * m) = ENNReal.ofReal (‖Y (n + 1) ω - Y 0 ω‖ ^ (2 * m)) :=
      fun ω => by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hY0', hYN]
        rfl
    simp only [e]
    rw [← ofReal_integral_eq_lintegral_ofReal (hmem.integrable_norm_pow (by omega))
      (ae_of_all _ fun ω => by positivity)]
    exact ENNReal.ofReal_le_ofReal hint
  refine lintegral_enorm_pow_le_of_tendsto_eLpNorm (F := fun n ω => flowEuler
    (fun u ω y => -W u ω y) (fun u _ => Real.sqrt (g u)) (gridOn u u' (n + 1)) ω y - y)
    (G := fun ω => φ u u' ω y - y) (fun n => ?_) ?_ hbd
  · exact (((measurable_compSigma_flowEuler hd hQ hW (fun _ => mem_Icc_of_mem_gridOn huu') y).mono
      ((hW.isFlowDriver_forward hd hQ u u').le u') le_rfl).sub_const y).aestronglyMeasurable
  · have hlim := tendsto_flowEuler_forward_of_dyadic hd hQ hW hg huu' y
      (hφ.tendsto_euler u u' huu' y).2 atTop (fun n => gridOn u u' (n + 1))
      (.of_forall fun n => isFlowPartition_gridOn huu' n.succ_pos)
      (tendsto_mesh_gridOn (tendsto_add_atTop_nat 1) u u')
    refine hlim.congr fun n => ?_
    congr 1
    funext ω
    simp

end MatrixChaos
