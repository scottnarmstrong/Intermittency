module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Tactic.Linarith

/-! # Spatial integrals of sectionwise adapted random variables -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MatrixChaos.Triadic

variable {Ω A : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace A]
  {P : Measure Ω} {μ : Measure A} [IsFiniteMeasure P] [IsFiniteMeasure μ]

private theorem sq_integral_le (u : A → ℝ) (hu : MemLp u 2 μ) :
    (∫ x, u x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, u x ^ 2 ∂μ := by
  have hh : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have hu' : MemLp u (ENNReal.ofReal 2) μ := by simpa only [ENNReal.ofReal_ofNat] using hu
  have hc : MemLp (fun _ : A => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const _
  have h := integral_mul_norm_le_Lp_mul_Lq hh hu' hc
  have h₁ : |∫ x, u x ∂μ| ≤ Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (μ.real Set.univ) := by
    refine abs_integral_le_integral_abs.trans ?_
    simpa only [Real.norm_eq_abs, abs_one, mul_one, Real.rpow_two, sq_abs, Real.one_rpow,
      integral_const, smul_eq_mul, one_pow, ← Real.sqrt_eq_rpow] using h
  have h₂ : (|∫ x, u x ∂μ|) ^ 2 ≤
      (Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (μ.real Set.univ)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (by positivity), mul_comm] at h₂
  exact h₂

/-- Integrating a square-integrable function in the spatial variable preserves square integrability
under a finite spatial measure. -/
theorem memLp_two_integral_spatial {u : Ω × A → ℝ} (hm : Measurable u)
    (hu : MemLp u 2 (P.prod μ)) :
    MemLp (fun ω => ∫ x, u (ω, x) ∂μ) 2 P := by
  have hi : Integrable (fun p => u p ^ 2) (P.prod μ) :=
    (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu
  have hmeas := hm.stronglyMeasurable.integral_prod_right' (ν := μ)
  refine (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 ?_
  refine (hi.integral_prod_left.const_mul (μ.real Set.univ)).mono' (hmeas.measurable.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hi.prod_right_ae] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_integral_le _ ((memLp_two_iff_integrable_sq
    (hm.comp measurable_prodMk_left).aestronglyMeasurable).2 hω)

/-- Conditional expectation fixes a spatial integral if it fixes each spatial section.
Joint measurability here is with respect to the original sample σ-algebra. -/
theorem integral_spatial_ae_eq_condExp {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    {u : Ω × A → ℝ} (hm : Measurable[@Prod.instMeasurableSpace Ω A mΩ _] u)
    (hu : MemLp u 2 (@Measure.prod Ω A mΩ _ P μ))
    (hsec : ∀ x, StronglyMeasurable[𝒢] (fun ω => u (ω, x))) :
    (fun ω => ∫ x, u (ω, x) ∂μ) =ᵐ[P] P[(fun ω => ∫ x, u (ω, x) ∂μ) | 𝒢] := by
  let _ : MeasurableSpace Ω := mΩ
  let v := fun ω => ∫ x, u (ω, x) ∂μ
  have hv : MemLp v 2 P := memLp_two_integral_spatial hm hu
  let e := P[v | 𝒢]
  let r := v - e
  have he : MemLp e 2 P := hv.condExp one_le_two
  have hr : MemLp r 2 P := hv.sub he
  have hzero : P[r | 𝒢] =ᵐ[P] (0 : Ω → ℝ) := by
    refine (condExp_sub (hv.integrable one_le_two) (he.integrable one_le_two) 𝒢).trans ?_
    rw [condExp_of_stronglyMeasurable h𝒢 stronglyMeasurable_condExp (he.integrable one_le_two)]
    exact Filter.Eventually.of_forall fun ω => sub_self (e ω)
  have horth {g : Ω → ℝ} (hg : StronglyMeasurable[𝒢] g) (hg₂ : MemLp g 2 P) :
      ∫ ω, g ω * r ω ∂P = 0 := by
    change (∫ ω, (g * r) ω ∂P) = 0
    rw [← integral_condExp h𝒢 (f := g * r)]
    refine (integral_congr_ae ((condExp_mul_of_stronglyMeasurable_left hg (hg₂.integrable_mul hr)
      (hr.integrable one_le_two)).trans ?_)).trans (integral_zero Ω ℝ)
    exact hzero.mono fun ω hω => by simp only [Pi.mul_apply, hω, Pi.zero_apply, mul_zero]
  have hint : Integrable (fun p : Ω × A => u p * r p.1) (@Measure.prod Ω A mΩ _ P μ) :=
    hu.integrable_mul (hr.comp_fst μ)
  have hvr : ∫ ω, v ω * r ω ∂P = 0 := by
    calc
      _ = ∫ ω, ∫ x, u (ω, x) * r ω ∂μ ∂P := by simp only [integral_mul_const, v]
      _ = ∫ x, ∫ ω, u (ω, x) * r ω ∂P ∂μ := integral_integral_swap hint
      _ = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu).prod_left_ae]
          with x hx
        exact horth (hsec x) ((memLp_two_iff_integrable_sq
          ((hsec x).mono h𝒢).aestronglyMeasurable).2 hx)
  have her : ∫ ω, e ω * r ω ∂P = 0 := horth stronglyMeasurable_condExp he
  have hrsq : (∫ ω, r ω ^ 2 ∂P) = 0 := by
    simp_rw [pow_two, show ∀ ω, r ω * r ω = v ω * r ω - e ω * r ω from fun ω => sub_mul _ _ _]
    have h₁ : Integrable (fun ω => v ω * r ω) P := hv.integrable_mul hr
    have h₂ : Integrable (fun ω => e ω * r ω) P := he.integrable_mul hr
    rw [integral_sub h₁ h₂, hvr, her, sub_zero]
  have hz := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (r ω))
    ((memLp_two_iff_integrable_sq hr.aestronglyMeasurable).1 hr)).1 hrsq
  filter_upwards [hz] with ω hω
  have hh : r ω = 0 := by simpa only [Pi.zero_apply, pow_two, mul_self_eq_zero] using hω
  change v ω = e ω
  exact sub_eq_zero.1 (show v ω - e ω = 0 from hh)

end MatrixChaos.Triadic
