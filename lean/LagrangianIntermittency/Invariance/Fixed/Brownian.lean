module

public import LagrangianIntermittency.Invariance.Fixed.Gaussian
public import SpontaneousStochasticity.Brown.Clock
import LagrangianIntermittency.Brownian.Path.Tail
import LagrangianIntermittency.Invariance.Erlang.Gamma
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Step 5 of Proposition `p.clt`: Brownian motion at a Gamma time

`sections/10-clt.tex:92-100`. The Brownian motion with generator `σΔ`, killed on leaving `U` and
observed at the sum `Γ` of `k` exponential clocks of mean `T`, is compared with a Gaussian: the
killing costs `ℙ[Γ > 2T] ≤ 1/k` and the exit probability before the time `2S ≥ 2T`; the random time
and the diffusivity cost `√(2sd) (ρ k^{-1/2} + |ρ − 1|)`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  SpontaneousStochasticity.Brown
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Invariance

variable {d : ℕ}

/-- `𝔼|Γ − T| ≤ T/√k` for the sum `Γ` of `k` exponential clocks of mean `T`. -/
theorem llclt2_integral_abs_clock_sub (rate : Set.Ioi (0 : ℝ)) {k : ℕ} (hk : 1 ≤ k) {T : ℝ}
    (hT : 0 < T) (hmean : rate.1 * T = k) :
    Integrable (fun t : ℝ≥0 ↦ |(t : ℝ) - T|) (exponentialClockSum rate k) ∧
      ∫ t : ℝ≥0, |(t : ℝ) - T| ∂exponentialClockSum rate k ≤ T / Real.sqrt k := by
  have := exponentialClockSum_isProbabilityMeasure rate k
  obtain ⟨hint, hval⟩ := llerl_gamma_variance rate hk hmean
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  set c := T / Real.sqrt k with hc
  have hc0 : 0 < c := div_pos hT hsk
  have hc2 : c ^ 2 = T ^ 2 / k := by rw [hc, div_pow, Real.sq_sqrt hk0.le]
  have hle (t : ℝ≥0) : |(t : ℝ) - T| ≤ (((t : ℝ) - T) ^ 2 + c ^ 2) / (2 * c) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|(t : ℝ) - T| - c), sq_abs ((t : ℝ) - T)]
  have hup : Integrable (fun t : ℝ≥0 ↦ (((t : ℝ) - T) ^ 2 + c ^ 2) / (2 * c))
      (exponentialClockSum rate k) := (hint.add (integrable_const _)).div_const _
  have hint' : Integrable (fun t : ℝ≥0 ↦ |(t : ℝ) - T|) (exponentialClockSum rate k) :=
    hup.mono' (by fun_prop) (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hle t)
  refine ⟨hint', (integral_mono hint' hup hle).trans_eq ?_⟩
  rw [integral_div, integral_add hint (integrable_const _), hval, ← hc2]
  simp only [integral_const, probReal_univ, one_smul]
  field_simp
  ring

/-- **Step 5.** The killed Brownian motion at the Gamma time against the Gaussian `√(2s) Z`, with
`ρ = a² σ T / s`. -/
theorem llclt2_brownian_step [NeZero d] (sigma : Set.Ioi (0 : ℝ)) {U : Set (Vec d)} (hU : IsOpen U)
    {x : Vec d} {R : ℝ} (hR : 0 < R) (hball : ∀ v, ‖v - x‖ < R → v ∈ U) {ψ : Vec d → ℝ}
    (hψ1 : ∀ v, |ψ v| ≤ 1) (hψ : ∀ v v', |ψ v - ψ v'| ≤ Book.Ch02.vecNorm (v - v'))
    (rate : Set.Ioi (0 : ℝ)) {k : ℕ} (hk : 1 ≤ k) {T S : ℝ≥0} (hT : 0 < T) (hTS : T ≤ S)
    (hmean : rate.1 * T = k) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    |(∫ p : ℝ≥0 × ContinuousPath (Vec d),
        {p : ℝ≥0 × ContinuousPath (Vec d) | (p.1 : ℝ≥0∞) < ContinuousPath.exitTime U p.2}.indicator
          (fun p ↦ ψ (a • (p.2 p.1 - x))) p
          ∂(exponentialClockSum rate k).prod (brownianPathLaw sigma x).toMeasure) -
      ∫ z, ψ (Real.sqrt (2 * s) • z) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)| ≤
    1 / k + 2 * d * Real.exp (-(R ^ 2 / (4 * sigma.1 * (2 * S)))) +
      Real.sqrt (2 * s) * Real.sqrt d *
        (a ^ 2 * sigma.1 * T / s / Real.sqrt k + |a ^ 2 * sigma.1 * T / s - 1|) := by
  have := exponentialClockSum_isProbabilityMeasure rate k
  set μ := exponentialClockSum rate k with hμ
  set ν := (brownianPathLaw sigma x).toMeasure with hν
  set γ : Measure (Vec d) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  set A : Set (ℝ≥0 × ContinuousPath (Vec d)) :=
    {p | (p.1 : ℝ≥0∞) < ContinuousPath.exitTime U p.2} with hA
  set G : ℝ≥0 × ContinuousPath (Vec d) → ℝ := fun p ↦ ψ (a • (p.2 p.1 - x)) with hG
  have hψc : Continuous ψ := (llclt2_lipschitz hψ).continuous
  have hGm : Measurable G :=
    hψc.measurable.comp (((ContinuousEval.continuous_eval.comp continuous_swap).sub
      continuous_const).const_smul a).measurable
  have hAm : MeasurableSet A :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst)
      ((ContinuousPath.measurable_exitTime _ hU).comp measurable_snd)
  have hGi : Integrable G (μ.prod ν) :=
    Integrable.of_bound hGm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ hψ1 _)
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hS : (0 : ℝ≥0) < 2 * S := mul_pos two_pos (hT.trans_le hTS)
  -- removing the killing
  have hkill : |(∫ p, A.indicator G p ∂μ.prod ν) - ∫ p, G p ∂μ.prod ν| ≤
      1 / k + 2 * d * Real.exp (-(R ^ 2 / (4 * sigma.1 * (2 * S)))) := by
    set E : Set (ContinuousPath (Vec d)) :=
      {w | ContinuousPath.exitTime U w ≤ ((2 * S : ℝ≥0) : ℝ≥0∞)}
    set F : Set ℝ≥0 := {t | 2 * (T : ℝ) < (t : ℝ)}
    have hsub : Aᶜ ⊆ F ×ˢ Set.univ ∪ Set.univ ×ˢ E := by
      intro p hp
      by_cases h : 2 * (T : ℝ) < (p.1 : ℝ)
      · exact Or.inl ⟨h, trivial⟩
      · have hp' : ¬ (p.1 : ℝ≥0∞) < ContinuousPath.exitTime U p.2 := hp
        refine Or.inr ⟨trivial, (not_lt.1 hp').trans (ENNReal.coe_le_coe.2 ?_)⟩
        have h' : p.1 ≤ 2 * T := by exact_mod_cast not_lt.1 h
        exact h'.trans (by gcongr)
    have h1 : μ F ≤ ENNReal.ofReal (1 / k) := llerl_gamma_gt_two rate hk hTr hmean
    have h2 : ν E ≤ ENNReal.ofReal (2 * d * Real.exp (-(R ^ 2 / (4 * sigma.1 * (2 * S))))) := by
      refine (Brownian.llbm_exit_tail sigma hR hS hU hball).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_natCast]
      push_cast
      rfl
    have h3 : (μ.prod ν) Aᶜ ≤
        ENNReal.ofReal (1 / k + 2 * d * Real.exp (-(R ^ 2 / (4 * sigma.1 * (2 * S))))) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
      · rw [Measure.prod_prod, measure_univ, mul_one]; exact h1
      · rw [Measure.prod_prod, measure_univ, one_mul]; exact h2
    rw [integral_indicator hAm, abs_sub_comm, ← integral_add_compl hAm hGi, add_sub_cancel_left,
      ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (C := 1)
      fun p _ ↦ hψ1 _).trans ?_
    rw [one_mul, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3
  -- the free motion at the Gamma time
  set ρ := a ^ 2 * sigma.1 * T / s with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) sigma.2.le) hTr.le) hs.le
  have hfree : |(∫ p, G p ∂μ.prod ν) - ∫ z, ψ (Real.sqrt (2 * s) • z) ∂γ| ≤
      Real.sqrt (2 * s) * Real.sqrt d * (ρ / Real.sqrt k + |ρ - 1|) := by
    have hin (t : ℝ≥0) : ∫ w, G (t, w) ∂ν =
        ∫ z, ψ ((a * Real.sqrt (2 * sigma.1 * t)) • z) ∂γ :=
      llclt2_integral_brownian hψc sigma x t a
    have hpt (t : ℝ≥0) : |(∫ w, G (t, w) ∂ν) - ∫ z, ψ (Real.sqrt (2 * s) • z) ∂γ| ≤
        Real.sqrt (2 * s) * Real.sqrt d * (ρ / T * |(t : ℝ) - T| + |ρ - 1|) := by
      rw [hin]
      refine (llclt2_abs_gaussian_sub_le hψ1 hψ _ _).trans ?_
      have hy : 0 ≤ ρ * t / T := div_nonneg (mul_nonneg hρ0 t.coe_nonneg) hTr.le
      have e : a * Real.sqrt (2 * sigma.1 * t) = Real.sqrt (2 * s) * Real.sqrt (ρ * t / T) := by
        have h : a ^ 2 * (2 * sigma.1 * t) = 2 * s * (ρ * t / T) := by
          rw [hρ]; field_simp
        rw [← Real.sqrt_mul (by positivity), ← h, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
      have hsq : |Real.sqrt (ρ * t / T) - 1| ≤ |ρ * t / T - 1| := by
        have h : ρ * t / T - 1 =
            (Real.sqrt (ρ * t / T) - 1) * (Real.sqrt (ρ * t / T) + 1) := by
          nlinarith [Real.sq_sqrt hy]
        have h1 : (1 : ℝ) ≤ |Real.sqrt (ρ * t / T) + 1| := by
          rw [abs_of_nonneg (by positivity)]
          linarith [Real.sqrt_nonneg (ρ * t / T)]
        conv_rhs => rw [h, abs_mul]
        exact le_mul_of_one_le_right (abs_nonneg _) h1
      have htri : |ρ * t / T - 1| ≤ ρ / T * |(t : ℝ) - T| + |ρ - 1| := by
        have h : ρ * t / T - 1 = ρ / T * ((t : ℝ) - T) + (ρ - 1) := by field_simp; ring
        rw [h]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_nonneg (div_nonneg hρ0 hTr.le)]
      rw [e, show Real.sqrt (2 * s) * Real.sqrt (ρ * t / T) - Real.sqrt (2 * s) =
          Real.sqrt (2 * s) * (Real.sqrt (ρ * t / T) - 1) by ring, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_right_comm]
      exact mul_le_mul_of_nonneg_left (hsq.trans htri) (by positivity)
    obtain ⟨hti, htv⟩ := llclt2_integral_abs_clock_sub rate hk hTr hmean
    have hint : Integrable (fun t ↦ ∫ w, G (t, w) ∂ν) μ := hGi.integral_prod_left
    have hup : Integrable (fun t : ℝ≥0 ↦
        Real.sqrt (2 * s) * Real.sqrt d * (ρ / T * |(t : ℝ) - T| + |ρ - 1|)) μ :=
      ((hti.const_mul _).add (integrable_const _)).const_mul _
    have e : (∫ p, G p ∂μ.prod ν) - ∫ z, ψ (Real.sqrt (2 * s) • z) ∂γ =
        ∫ t, ((∫ w, G (t, w) ∂ν) - ∫ z, ψ (Real.sqrt (2 * s) • z) ∂γ) ∂μ := by
      rw [integral_prod _ hGi, integral_sub hint (integrable_const _), integral_const,
        probReal_univ, one_smul]
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hup (ae_of_all _ hpt)).trans ?_
    rw [integral_const_mul, integral_add (hti.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
    refine (mul_le_mul_of_nonneg_left htv (div_nonneg hρ0 hTr.le)).trans_eq ?_
    field_simp
  exact (abs_sub_le _ (∫ p, G p ∂μ.prod ν) _).trans (add_le_add hkill hfree)

end LagrangianIntermittency.Invariance
