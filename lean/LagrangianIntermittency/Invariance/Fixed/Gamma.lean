module

public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import SpontaneousStochasticity.Brown.Clock
public import AnomalousScaling.Frozen.Defs.sigmaBar
import LagrangianIntermittency.Invariance.Erlang.Gamma
import LagrangianIntermittency.Process.Markov.Killed
import LagrangianIntermittency.Process.Markov.Restart
import LagrangianIntermittency.Process.Martingale.Basic

/-! # Step 3 of Proposition `p.clt`: Gamma times

`sections/10-clt.tex:77-88`. With `P_t f(x) = 𝔼^x_ω[f(X_t) 1_{t<T(U)}]` and `Γ` the sum of `k`
exponential clocks of mean `T`, `|𝔼 P_Γ f(x) − P_T f(x)| ≤ 2k^{-1/5} + δ + ε`, where `δ` bounds the
displacement over times at most `k^{-2/5}T` and `ε` the probability of leaving `U` before `2T`:
Chebyshev for `Γ` and the Markov property at the smaller of the two times. -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Invariance

variable {d : ℕ}

/-- **Step 3.** The killed semigroup at the Gamma time against the killed semigroup at its mean. -/
theorem llclt2_gamma_step (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (ν : {v : ℝ // 0 < v})
    (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) {U : Set (Vec d)} (hU : IsOpen U)
    {f : Vec d → ℝ} (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1) {a : ℝ}
    (hfa : ∀ z z', |f z - f z'| ≤ a * Book.Ch02.vecNorm (z - z'))
    (rate : Set.Ioi (0 : ℝ)) {k : ℕ} (hk : 1 ≤ k) {T : ℝ≥0} (hT : 0 < T) (hmean : rate.1 * T = k)
    (x : Vec d) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hmod : ∀ r : ℝ≥0, (r : ℝ) ≤ (k : ℝ) ^ (-(2 / 5 : ℝ)) * T → ∀ w ∈ U,
      ∫⁻ v, ENNReal.ofReal (min 2 (a * Book.Ch02.vecNorm (v r - w)))
        ∂(cutoffDiffusion hd hγ ν m ω w).toMeasure ≤ ENNReal.ofReal δ)
    (hexit : (cutoffDiffusion hd hγ ν m ω x).toMeasure
      {w | ContinuousPath.exitTime U w ≤ ((2 * T : ℝ≥0) : ℝ≥0∞)} ≤ ENNReal.ofReal ε) :
    |(∫ p : ℝ≥0 × ContinuousPath (Vec d),
        {p : ℝ≥0 × ContinuousPath (Vec d) | (p.1 : ℝ≥0∞) < ContinuousPath.exitTime U p.2}.indicator
          (fun p ↦ f (p.2 p.1)) p
          ∂(Brown.exponentialClockSum rate k).prod (cutoffDiffusion hd hγ ν m ω x).toMeasure) -
      ∫ w, {w : ContinuousPath (Vec d) | (T : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator
        (fun w ↦ f (w T)) w ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure| ≤
    2 * (k : ℝ) ^ (-(1 / 5 : ℝ)) + δ + ε := by
  have := Brown.exponentialClockSum_isProbabilityMeasure rate k
  have := (cutoffDiffusion hd hγ ν m ω x).2
  set μ := Brown.exponentialClockSum rate k with hμ
  set L := (cutoffDiffusion hd hγ ν m ω x).toMeasure with hL
  set F : ℝ≥0 → ContinuousPath (Vec d) → ℝ := fun t ↦
    {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}.indicator (fun w ↦ f (w t)) with hF
  have hFm (t : ℝ≥0) : Measurable (F t) := Process.llmarkov_measurable_killedObs hU t hf
  have hF1 (t : ℝ≥0) (w : ContinuousPath (Vec d)) : |F t w| ≤ 1 := by
    by_cases h : w ∈ {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w}
    · simp only [hF, Set.indicator_of_mem h, hf1]
    · simp only [hF, Set.indicator_of_notMem h, abs_zero, zero_le_one]
  have hFi (t : ℝ≥0) : Integrable (F t) L :=
    Integrable.of_bound (hFm t).aestronglyMeasurable 1 (ae_of_all _ fun w ↦ hF1 t w)
  -- the two times
  have htime (t₁ t₂ : ℝ≥0) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ 2 * T)
      (hr : ((t₂ - t₁ : ℝ≥0) : ℝ) ≤ (k : ℝ) ^ (-(2 / 5 : ℝ)) * T) :
      |(∫ w, F t₂ w ∂L) - ∫ w, F t₁ w ∂L| ≤ δ + ε := by
    set S : Set (ContinuousPath (Vec d)) := {w | (t₁ : ℝ≥0∞) < ContinuousPath.exitTime U w}
    set E : Set (ContinuousPath (Vec d)) :=
      {w | ContinuousPath.exitTime U w ≤ ((2 * T : ℝ≥0) : ℝ≥0∞)}
    set g : ContinuousPath (Vec d) → ℝ := fun w ↦
      min 2 (a * Book.Ch02.vecNorm (w t₂ - w t₁)) with hg
    have ha0 (z z' : Vec d) : 0 ≤ a * Book.Ch02.vecNorm (z - z') := (abs_nonneg _).trans (hfa z z')
    have hg0 (w : ContinuousPath (Vec d)) : 0 ≤ g w := le_min zero_le_two (ha0 _ _)
    have hgm : Measurable g := by
      refine measurable_const.min (Measurable.const_mul ?_ a)
      exact ((PiLp.continuous_toLp 2 _).comp
        ((continuous_eval_const (F := ContinuousPath (Vec d)) t₂).sub
          (continuous_eval_const t₁))).norm.measurable
    have hSm : MeasurableSet S := Process.llmarkov_measurableSet_alive hU t₁
    have hEm : MeasurableSet E := by
      exact measurableSet_le (ContinuousPath.measurable_exitTime U hU) measurable_const
    have hpt (w : ContinuousPath (Vec d)) :
        |F t₂ w - F t₁ w| ≤ S.indicator g w + E.indicator (fun _ ↦ (1 : ℝ)) w := by
      have hE0 : 0 ≤ E.indicator (fun _ ↦ (1 : ℝ)) w :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w
      by_cases h : (t₂ : ℝ≥0∞) < ContinuousPath.exitTime U w
      · have h1 : w ∈ S := lt_of_le_of_lt (ENNReal.coe_le_coe.2 h12) h
        have h2' : w ∈ {w | (t₂ : ℝ≥0∞) < ContinuousPath.exitTime U w} := h
        have h1' : w ∈ {w | (t₁ : ℝ≥0∞) < ContinuousPath.exitTime U w} := h1
        simp only [hF, Set.indicator_of_mem h2', Set.indicator_of_mem h1', Set.indicator_of_mem h1]
        refine le_add_of_le_of_nonneg (le_min ?_ (hfa _ _)) hE0
        exact (abs_sub _ _).trans ((add_le_add (hf1 _) (hf1 _)).trans_eq (by norm_num))
      · have h2' : w ∉ {w | (t₂ : ℝ≥0∞) < ContinuousPath.exitTime U w} := h
        have h0 : F t₂ w = 0 := by simp only [hF, Set.indicator_of_notMem h2']
        have hS0 : 0 ≤ S.indicator g w := Set.indicator_nonneg (fun v _ ↦ hg0 v) w
        rw [h0, zero_sub, abs_neg]
        by_cases h1 : w ∈ S
        · have hwE : w ∈ E := (not_lt.1 h).trans (ENNReal.coe_le_coe.2 h2)
          rw [Set.indicator_of_mem hwE]
          exact le_add_of_nonneg_of_le hS0 (hF1 t₁ w)
        · have h1' : w ∉ {w | (t₁ : ℝ≥0∞) < ContinuousPath.exitTime U w} := h1
          simp only [hF, Set.indicator_of_notMem h1', abs_zero]
          exact add_nonneg hS0 hE0
    have hgi : Integrable (S.indicator g) L :=
      (Integrable.of_bound hgm.aestronglyMeasurable 2 (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (hg0 w)]; exact min_le_left _ _)).indicator hSm
    have hEi : Integrable (E.indicator fun _ ↦ (1 : ℝ)) L := (integrable_const _).indicator hEm
    -- the Markov property at `t₁`
    have hgint : ∫ w, S.indicator g w ∂L ≤ δ := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun w ↦ Set.indicator_nonneg (fun v _ ↦ hg0 v) w) hgi.aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal hδ ?_
      set r : ℝ≥0 := t₂ - t₁ with hrdef
      set H : ContinuousPath (Vec d) → ℝ≥0∞ := fun v ↦
        ENNReal.ofReal (min 2 (a * Book.Ch02.vecNorm (v r - v 0))) with hH
      have hHm : Measurable H := by
        refine (measurable_const.min (Measurable.const_mul ?_ a)).ennreal_ofReal
        exact ((PiLp.continuous_toLp 2 _).comp
          ((continuous_eval_const (F := ContinuousPath (Vec d)) r).sub
            (continuous_eval_const 0))).norm.measurable
      have e : ∫⁻ w, ENNReal.ofReal (S.indicator g w) ∂L =
          ∫⁻ w, S.indicator (fun w ↦ 1 * H (ContinuousPath.shift t₁ w)) w ∂L := by
        refine lintegral_congr fun w ↦ ?_
        by_cases h : w ∈ S
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
          simp only [hH, hg, ContinuousPath.shift_apply, add_zero, hrdef, add_tsub_cancel_of_le h12]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, ENNReal.ofReal_zero]
      rw [e, Process.llmarkov_restart hd hγ ν m ω hU x t₁ (G := fun _ ↦ 1) measurable_const hHm]
      refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal δ) fun w ↦ ?_).trans (by simp [← hL])
      by_cases h : w ∈ S
      swap
      · rw [Set.indicator_of_notMem h]; exact zero_le
      rw [Set.indicator_of_mem h, one_mul]
      have hwU : w t₁ ∈ U := ContinuousPath.mem_of_lt_exitTime U w t₁ h
      refine le_trans (lintegral_congr_ae ?_).le (hmod r hr (w t₁) hwU)
      filter_upwards [Process.ljmartA_ae_start hd hγ ν m hω (w t₁)] with v hv
      simp only [hH, hv]
    have hEint : ∫ w, E.indicator (fun _ ↦ (1 : ℝ)) w ∂L ≤ ε := by
      rw [integral_indicator_const _ hEm, smul_eq_mul, mul_one, measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal hε hexit
    rw [← integral_sub (hFi t₂) (hFi t₁), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := fun w ↦
      S.indicator g w + E.indicator (fun _ ↦ (1 : ℝ)) w) (hgi.add hEi) (ae_of_all _ hpt)).trans ?_
    rw [integral_add hgi hEi]
    exact add_le_add hgint hEint
  -- Fubini and Chebyshev
  have hAm : MeasurableSet
      {p : ℝ≥0 × ContinuousPath (Vec d) | (p.1 : ℝ≥0∞) < ContinuousPath.exitTime U p.2} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst)
      ((ContinuousPath.measurable_exitTime _ hU).comp measurable_snd)
  have hJm : Measurable fun p : ℝ≥0 × ContinuousPath (Vec d) ↦ f (p.2 p.1) :=
    hf.comp (ContinuousEval.continuous_eval.comp continuous_swap).measurable
  have hJi : Integrable
      ({p : ℝ≥0 × ContinuousPath (Vec d) | (p.1 : ℝ≥0∞) < ContinuousPath.exitTime U p.2}.indicator
        fun p ↦ f (p.2 p.1)) (μ.prod L) :=
    (Integrable.of_bound hJm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ hf1 _)).indicator hAm
  rw [integral_prod _ hJi]
  change |(∫ t, ∫ w, F t w ∂L ∂μ) - ∫ w, F T w ∂L| ≤ _
  have hAi : Integrable (fun t ↦ ∫ w, F t w ∂L) μ := hJi.integral_prod_left
  have e : (∫ t, ∫ w, F t w ∂L ∂μ) - ∫ w, F T w ∂L =
      ∫ t, ((∫ w, F t w ∂L) - ∫ w, F T w ∂L) ∂μ := by
    rw [integral_sub hAi (integrable_const _), integral_const, probReal_univ, one_smul]
  set B : Set ℝ≥0 := {s : ℝ≥0 | (k : ℝ) ^ (-(2 / 5 : ℝ)) * (T : ℝ) < |(s : ℝ) - T|} with hB
  have hBm : MeasurableSet B := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_coe_nnreal_real.sub measurable_const))
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hk1 : (k : ℝ) ^ (-(2 / 5 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) (by norm_num)
  have hpt (t : ℝ≥0) : ‖(∫ w, F t w ∂L) - ∫ w, F T w ∂L‖ ≤
      B.indicator (fun _ ↦ (2 : ℝ)) t + (δ + ε) := by
    rw [Real.norm_eq_abs]
    by_cases ht : t ∈ B
    · rw [Set.indicator_of_mem ht]
      have h1 (s : ℝ≥0) : |∫ w, F s w ∂L| ≤ 1 := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun w ↦ hF1 s w)).trans_eq ?_
        rw [probReal_univ, mul_one]
      exact (abs_sub _ _).trans (by linarith [h1 t, h1 T])
    · rw [Set.indicator_of_notMem ht, zero_add]
      have ht' : |(t : ℝ) - T| ≤ (k : ℝ) ^ (-(2 / 5 : ℝ)) * T := not_lt.1 ht
      have htT : |(t : ℝ) - T| ≤ T := ht'.trans (mul_le_of_le_one_left hTr.le hk1)
      have ht2 : t ≤ 2 * T := by
        have : (t : ℝ) ≤ 2 * T := by linarith [(abs_le.1 htT).2]
        exact_mod_cast this
      rcases le_total t T with h | h
      · rw [abs_sub_comm]
        refine htime t T h (le_mul_of_one_le_left zero_le one_le_two) ?_
        rw [NNReal.coe_sub h, ← neg_sub]
        exact (neg_le_abs _).trans ht'
      · refine htime T t h ht2 ?_
        rw [NNReal.coe_sub h]
        exact (le_abs_self _).trans ht'
  rw [e, ← Real.norm_eq_abs]
  have hup : Integrable (fun t ↦ B.indicator (fun _ ↦ (2 : ℝ)) t + (δ + ε)) μ :=
    ((integrable_const _).indicator hBm).add (integrable_const _)
  refine (norm_integral_le_of_norm_le hup (ae_of_all _ hpt)).trans ?_
  rw [integral_add ((integrable_const _).indicator hBm) (integrable_const _),
    integral_indicator_const _ hBm, integral_const, probReal_univ, one_smul, smul_eq_mul,
    mul_comm, ← add_assoc]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) le_rfl) le_rfl
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (llerl_gamma_tail rate hk hTr hmean)

end LagrangianIntermittency.Invariance
