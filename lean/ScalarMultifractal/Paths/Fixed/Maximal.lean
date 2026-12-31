module

public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.Probability.Martingale.Basic

import AnomalousScaling.Model.Core.Facts
import IntermittentField.Inviscid.Bridge.Cutoff
import LagrangianIntermittency.Frozen.pathIncrement_martingale
import LagrangianIntermittency.PathLaw.Triple.Window
import LagrangianIntermittency.PathMoments.Quenched.Lyapunov
import LagrangianIntermittency.Paths.Measurable.Solution
import MatrixChaos.Separable.Version.Maximal
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Doob's inequality in `L^p` and the maximal structure function of the path

Step 2 of the proof of Theorem 3.20 (`sections/12-paths.tex:40`): `S^{L,*}_p ≤ C_p S^L_p` for `p > 1`. The constant is
`2^p p / (p - 1)`: the weak inequality is applied to the submartingales `(|M| - t/2)⁺`, and the tails are integrated
in `t`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess LagrangianIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal.Paths.Fixed

section Doob

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {M : ℝ≥0 → Ω → ℝ}

/-- The weak inequality at the level `t`, with the final value restricted to `{t < 2 |M_T|}`. -/
private theorem tail_le (hM : Martingale M 𝓕 P) (hc : ∀ ω, Continuous fun s ↦ M s ω) (T : ℝ≥0) {t : ℝ}
    (ht : 0 < t) :
    ENNReal.ofReal (t / 2) * P {ω | ∃ s ≤ T, t < |M s ω|} ≤
      P.withDensity (fun ω ↦ ENNReal.ofReal |M T ω|) {ω | t < 2 * |M T ω|} := by
  let f : ℝ≥0 → Ω → ℝ := ((M ⊔ -M) - fun _ _ ↦ t / 2)⁺
  have hf : Submartingale f 𝓕 P :=
    ((hM.submartingale.sup hM.neg.submartingale).sub_martingale (martingale_const 𝓕 P (t / 2))).pos
  have hfe : ∀ s ω, f s ω = max (|M s ω| - t / 2) 0 := fun _ _ ↦ rfl
  have hf0 : 0 ≤ f := fun s ω ↦ by rw [hfe]; exact le_max_right _ _
  have hfc : ∀ ω, Continuous fun s ↦ f s ω := fun ω ↦ by
    simp only [hfe]
    exact ((hc ω).abs.sub continuous_const).max continuous_const
  have h := MatrixChaos.Separable.sepVersion_maximal_tail hf hf0 hfc T ⟨t / 2, by positivity⟩
  have hTa : Measurable fun ω ↦ |M T ω| :=
    continuous_abs.measurable.comp ((hM.stronglyMeasurable T).mono (𝓕.le T)).measurable
  have hS : MeasurableSet {ω | t < 2 * |M T ω|} := measurableSet_lt measurable_const (hTa.const_mul 2)
  rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable T) (.of_forall (hf0 T))] at h
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  refine le_trans (mul_le_mul' ?_ (measure_mono ?_)) (h.trans (lintegral_mono fun ω ↦ ?_))
  · exact (ENNReal.ofReal_eq_coe_nnreal _).le
  · rintro ω ⟨s, hs, hω⟩
    refine ⟨s, hs, ?_⟩
    rw [hfe]
    exact lt_max_of_lt_left (by change t / 2 < _; linarith)
  · rw [hfe]
    by_cases hω : t < 2 * |M T ω|
    · rw [indicator_of_mem (by exact hω)]
      exact ENNReal.ofReal_le_ofReal (max_le (by linarith) (abs_nonneg _))
    · rw [max_eq_right (by linarith), ENNReal.ofReal_zero]
      exact zero_le

/-- **Doob's inequality in `L^p`**, `p > 1`, for a bounded continuous martingale. -/
theorem lintegral_iSup_rpow_le_of_martingale (hM : Martingale M 𝓕 P) (hc : ∀ ω, Continuous fun s ↦ M s ω)
    {B : ℝ} (hB : ∀ s ω, |M s ω| ≤ B) (T : ℝ≥0)
    (hm : Measurable fun ω ↦ ⨆ s ∈ Icc (0 : ℝ≥0) T, ENNReal.ofReal |M s ω|) {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, (⨆ s ∈ Icc (0 : ℝ≥0) T, ENNReal.ofReal |M s ω|) ^ p ∂P ≤
      ENNReal.ofReal (2 ^ p * p / (p - 1)) * ∫⁻ ω, ENNReal.ofReal (|M T ω| ^ p) ∂P := by
  set F : Ω → ℝ≥0∞ := fun ω ↦ ⨆ s ∈ Icc (0 : ℝ≥0) T, ENNReal.ofReal |M s ω| with hF
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hFt : ∀ ω, F ω ≠ ⊤ := fun ω ↦
    ((iSup₂_le fun s _ ↦ ENNReal.ofReal_le_ofReal (hB s ω)).trans_lt ENNReal.ofReal_lt_top).ne
  have hTa : Measurable fun ω ↦ |M T ω| :=
    continuous_abs.measurable.comp ((hM.stronglyMeasurable T).mono (𝓕.le T)).measurable
  set ν : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal |M T ω| with hν
  have h1 : ∀ ω, F ω ^ p = ENNReal.ofReal ((F ω).toReal ^ p) := fun ω ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le, ENNReal.ofReal_toReal (hFt ω)]
  have h2 : ∀ t ∈ Ioi (0 : ℝ), P {ω | t < (F ω).toReal} * ENNReal.ofReal (t ^ (p - 1)) ≤
      2 * (ν {ω | t < 2 * |M T ω|} * ENNReal.ofReal (t ^ (p - 1 - 1))) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hsub : {ω | t < (F ω).toReal} ⊆ {ω | ∃ s ≤ T, t < |M s ω|} := by
      intro ω hω
      have := (ENNReal.ofReal_lt_iff_lt_toReal ht0.le (hFt ω)).2 hω
      obtain ⟨s, hs⟩ := lt_iSup_iff.1 this
      obtain ⟨hsT, hs⟩ := lt_iSup_iff.1 hs
      exact ⟨s, hsT.2, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).1 hs⟩
    have e : ENNReal.ofReal (t ^ (p - 1)) =
        2 * (ENNReal.ofReal (t / 2) * ENNReal.ofReal (t ^ (p - 1 - 1))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
        Real.rpow_sub_one ht0.ne' (p - 1)]
      congr 1
      field_simp
    calc _ ≤ P {ω | ∃ s ≤ T, t < |M s ω|} *
          (2 * (ENNReal.ofReal (t / 2) * ENNReal.ofReal (t ^ (p - 1 - 1)))) := by
          rw [e]; exact mul_le_mul' (measure_mono hsub) le_rfl
      _ = 2 * ((ENNReal.ofReal (t / 2) * P {ω | ∃ s ≤ T, t < |M s ω|}) *
          ENNReal.ofReal (t ^ (p - 1 - 1))) := by ring
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (tail_le hM hc T ht0) le_rfl)
  have h3 : ∫⁻ ω, ENNReal.ofReal ((2 * |M T ω|) ^ (p - 1)) ∂ν =
      ENNReal.ofReal (2 ^ (p - 1)) * ∫⁻ ω, ENNReal.ofReal (|M T ω| ^ p) ∂P := by
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ hTa.ennreal_ofReal
      ((hTa.const_mul 2).pow_const _).ennreal_ofReal, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω ↦ ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      Real.mul_rpow (by norm_num) (abs_nonneg _)]
    congr 1
    rcases (abs_nonneg (M T ω)).eq_or_lt with h | h
    · rw [← h, Real.zero_rpow hp0.ne']; ring
    · rw [Real.rpow_sub_one h.ne' p]; field_simp
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul ν (.of_forall fun ω ↦ by positivity)
    (hTa.const_mul 2).aemeasurable hp1] at h3
  have hK : ENNReal.ofReal (2 ^ p * p / (p - 1)) * ENNReal.ofReal (p - 1) =
      ENNReal.ofReal p * 2 * ENNReal.ofReal (2 ^ (p - 1)) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hp0.le,
      ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub_one two_ne_zero p]
    congr 1
    field_simp
  have hne : ENNReal.ofReal (p - 1) ≠ 0 := (ENNReal.ofReal_pos.2 hp1).ne'
  calc ∫⁻ ω, F ω ^ p ∂P = ∫⁻ ω, ENNReal.ofReal ((F ω).toReal ^ p) ∂P := lintegral_congr h1
    _ = ENNReal.ofReal p * ∫⁻ t in Ioi 0, P {ω | t < (F ω).toReal} * ENNReal.ofReal (t ^ (p - 1)) :=
        lintegral_rpow_eq_lintegral_meas_lt_mul P (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
          hm.ennreal_toReal.aemeasurable hp0
    _ ≤ ENNReal.ofReal p * (2 * ∫⁻ t in Ioi 0, ν {ω | t < 2 * |M T ω|} * ENNReal.ofReal (t ^ (p - 1 - 1))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi h2)
    _ = _ := by
        refine (ENNReal.mul_right_inj hne ENNReal.ofReal_ne_top).1 ?_
        calc _ = ENNReal.ofReal p * 2 * (ENNReal.ofReal (p - 1) *
              ∫⁻ t in Ioi 0, ν {ω | t < 2 * |M T ω|} * ENNReal.ofReal (t ^ (p - 1 - 1))) := by ring
          _ = (ENNReal.ofReal p * 2 * ENNReal.ofReal (2 ^ (p - 1))) * ∫⁻ ω, ENNReal.ofReal (|M T ω| ^ p) ∂P := by
              rw [h3, mul_assoc (ENNReal.ofReal p * 2)]
          _ = _ := by rw [← hK]; ring

end Doob

variable {d : ℕ}

/-- `S^{L,*}_p(m,n;ξ) ≤ 2^p p / (p - 1) S^L_p(m,n;ξ)` for `p > 1` and a unit slope. -/
theorem lagMaxStructureFn_le (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (hM : IsShellModel M γ cstar) (hc : 0 < cstar) {p : ℝ} (hp : 1 < p) (m n : ℤ) (ξ : Vec d)
    (hξ : Book.Ch02.vecNorm ξ = 1) :
    lagMaxStructureFn M hd hγ p m n ξ ≤
      ENNReal.ofReal (2 ^ p * p / (p - 1)) * lagStructureFn M hd hγ p m n ξ := by
  have : NeZero d := ⟨by omega⟩
  have h := IntermittentField.ivbridge_regEvent_properties M hM hc
  have hΩ : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ OmegaReg d γ := by
    rw [← hM.1]
    exact (mem_ae_iff_prob_eq_one h.1).2 h.2.1
  rw [lagStructureFn, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (hΩ.mono fun ω hω ↦ ?_)
  unfold quenchedLagStructureFn quenchedLagMaxStructureFn startAverage
  rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (setLIntegral_mono_ae' (cube_isDomain 0 (m - 2)).1.measurableSet (.of_forall fun x hx ↦ ?_)) _
  obtain ⟨hB, hmart, -⟩ := LagrangianIntermittency.pathIncrement_martingale hd hγ M m hω ξ hξ
  refine lintegral_iSup_rpow_le_of_martingale (hmart x (cube_sub_two_subset 0 m hx)) (fun w ↦ ?_) hB _
    (PathMoments.ljquen_measurable_pathMaxIncrement_solution M hM hc hd hγ m n ξ ω p).1 hp
  exact ((Paths.isContinuousRep_continuousSolution M m ξ ω).1.comp
    ((map_continuous w).comp (PathLaw.llpath1_continuous_stoppedTime _ w))).sub continuous_const

end ScalarMultifractal.Paths.Fixed
