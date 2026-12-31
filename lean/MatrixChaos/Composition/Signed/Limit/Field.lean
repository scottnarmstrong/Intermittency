module

public import MatrixChaos.Composition.Signed.Limit.Increment
import MatrixChaos.Composition.Signed.Limit.Moments
import MatrixChaos.Composition.Law.Position.Laws
import MatrixChaos.Frozen.IsIsotropicDivFreeCov_apply_zero
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! # The limit field `φ_∞` of the flow

`sections/07-pf-composition.tex:15-26`: `φ_∞(y) := lim_n φ_{0,n}(y)` exists almost surely for each
`y` and is jointly measurable; its distance to `y` and to `φ_{0,t}(y)` has Gaussian moments.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {γ : ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private theorem sqrt_scale_le {s : ℝ} (hs : 0 < s) (hγ : 0 < γ) {t t' : ℝ≥0} :
    Real.sqrt (1 / 2 * γ * s * (Real.exp (-2 * t) - Real.exp (-2 * t'))) ≤
      Real.sqrt (γ * s) * Real.exp (-t) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  have h1 := Real.exp_pos (-2 * (t' : ℝ))
  have h2 : 0 < Real.exp (-2 * (t : ℝ)) := Real.exp_pos _
  have h3 : 0 < γ * s := by positivity
  rw [show ((2 : ℕ) : ℝ) * -(t : ℝ) = -2 * t by push_cast; ring]
  nlinarith

/-- The `p`-th moments of increments of `t ↦ φ_{0,t}(y)` and of its displacement from `y`. -/
theorem IsCompFlow.exists_lintegral_enorm_pow_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) (p : ℕ) :
    ∃ K : ℝ≥0, (∀ {t t' : ℝ≥0}, t ≤ t' → ∀ y, ∫⁻ ω, ‖φ 0 t' ω y - φ 0 t ω y‖ₑ ^ p ∂P ≤
        K * ENNReal.ofReal (Real.sqrt (γ * compSigma0Sq Q) * Real.exp (-t)) ^ p) ∧
      ∀ t y, ∫⁻ ω, ‖φ 0 t ω y - y‖ₑ ^ p ∂P ≤
        K * ENNReal.ofReal (Real.sqrt (γ * compSigma0Sq Q)) ^ p := by
  obtain ⟨K, hK⟩ := exists_lintegral_enorm_pow_hasLaw d p
  have hs := (IsIsotropicDivFreeCov.apply_zero hd hQ).2
  refine ⟨K, fun {t t'} htt y => ?_, fun t y => ?_⟩
  · exact (hK (Real.sqrt_nonneg _) (hφ.hasLaw_flow_sub_flow hd hQ hW hγ htt y)).trans
      (by gcongr; exact sqrt_scale_le hs hγ)
  · have := hφ.hasLaw_sub hd hQ hW (IsIsotropicDivFreeCov.apply_zero hd hQ) hγ
      (zero_le : (0 : ℝ≥0) ≤ t) y
    refine (hK (Real.sqrt_nonneg _) this).trans ?_
    have h0 := sqrt_scale_le hs hγ (t := 0) (t' := t)
    exact mul_le_mul_right (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (h0.trans_eq (by simp))) p) _

private theorem flow_tendsto_ae (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ)
    (y : EuclideanSpace ℝ (Fin d)) : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => φ 0 n ω y) atTop
      (𝓝 (limUnder atTop (fun n : ℕ => φ 0 n ω y))) := by
  obtain ⟨K, hK, -⟩ := hφ.exists_lintegral_enorm_pow_le hd hQ hW hγ 1
  set κ := Real.sqrt (γ * compSigma0Sq Q)
  let D (n : ℕ) (ω : Ω) : ℝ≥0∞ := ‖φ 0 ((n + 1 : ℕ) : ℝ≥0) ω y - φ 0 (n : ℝ≥0) ω y‖ₑ
  have hDm : ∀ n, Measurable (D n) := fun n =>
    ((hφ.measurable 0 _ y).sub (hφ.measurable 0 _ y)).enorm
  have hb : ∀ n : ℕ, ∫⁻ ω, D n ω ∂P ≤ K * ENNReal.ofReal κ * ENNReal.ofReal (Real.exp (-1)) ^ n := by
    intro n
    have := hK (t := (n : ℝ≥0)) (t' := ((n + 1 : ℕ) : ℝ≥0)) (by simp) y
    simp only [pow_one] at this
    refine this.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    congr 2
    rw [NNReal.coe_natCast, show -(n : ℝ) = n * -1 by ring, Real.exp_nat_mul,
      ENNReal.ofReal_pow (by positivity)]
  have hsum : ∫⁻ ω, ∑' n, D n ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun n => (hDm n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) ?_
    refine ENNReal.inv_ne_top.2 ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
    simp
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n => (hDm n).aemeasurable) hsum] with ω hω
  have hs : Summable fun n : ℕ => ‖φ 0 ((n + 1 : ℕ) : ℝ≥0) ω y - φ 0 (n : ℝ≥0) ω y‖ := by
    simpa [D] using ENNReal.summable_toReal hω.ne
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
    (f := fun n : ℕ => φ 0 n ω y) (by simpa [dist_eq_norm, norm_sub_rev] using hs))
  rwa [hz.limUnder_eq]

/-- **The limit field.** `φ_∞(ω, y) := lim_n φ_{0,n}(ω, y)` is jointly measurable, is almost surely
the limit for each `y`, and has Gaussian moments around `y` and around `φ_{0,t}(y)`. -/
theorem IsCompFlow.exists_flowLimit (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) :
    ∃ L : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Measurable (Function.uncurry L) ∧
      (∀ y, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => φ 0 n ω y) atTop (𝓝 (L ω y))) ∧
      ∀ p : ℕ, ∃ K : ℝ≥0,
        (∀ (t : ℝ≥0) y, ∫⁻ ω, ‖L ω y - φ 0 t ω y‖ₑ ^ p ∂P ≤
          K * ENNReal.ofReal (Real.sqrt (γ * compSigma0Sq Q) * Real.exp (-t)) ^ p) ∧
        ∀ y, ∫⁻ ω, ‖L ω y - y‖ₑ ^ p ∂P ≤ K * ENNReal.ofReal (Real.sqrt (γ * compSigma0Sq Q)) ^ p := by
  have hc : ∀ (n : ℕ) ω, Continuous (φ 0 n ω) := fun n ω => (hφ.diffeo 0 n zero_le ω).1.continuous
  have hFm : ∀ n : ℕ, Measurable (Function.uncurry fun ω y => φ 0 n ω y) := fun n =>
    (measurable_uncurry_of_continuous_of_measurable (u := fun y ω => φ 0 n ω y) (hc n)
      (hφ.measurable 0 n)).comp measurable_swap
  have hmeas : ∀ (n : ℕ) y, Measurable fun ω => φ 0 n ω y := fun n => hφ.measurable 0 n
  have hlim := flow_tendsto_ae hd hQ hW hγ hφ
  refine ⟨fun ω y => limUnder atTop (fun n : ℕ => φ 0 n ω y),
    (StronglyMeasurable.limUnder (l := atTop) fun n => (hFm n).stronglyMeasurable).measurable,
    hlim, fun p => ?_⟩
  obtain ⟨K, hK1, hK2⟩ := hφ.exists_lintegral_enorm_pow_le hd hQ hW hγ p
  refine ⟨K, fun t y => ?_, fun y => ?_⟩
  · refine lintegral_enorm_pow_le_of_tendsto p (X := fun n ω => φ 0 n ω y - φ 0 t ω y)
      (fun n => ((hmeas n y).sub (hφ.measurable 0 t y)).aemeasurable) ((hlim y).mono fun ω h => h.sub_const _) ?_
    filter_upwards [eventually_ge_atTop ⌈t⌉₊] with n hn
    exact hK1 ((Nat.le_ceil t).trans (by exact_mod_cast hn)) y
  · exact lintegral_enorm_pow_le_of_tendsto p (X := fun n ω => φ 0 n ω y - y)
      (fun n => ((hmeas n y).sub measurable_const).aemeasurable)
      ((hlim y).mono fun ω h => h.sub_const _) (.of_forall fun n => hK2 n y)

end MatrixChaos
