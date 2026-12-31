module

public import QuenchedIntermittency.Ext.UpdB.Strain.Moments
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Moments.Tilted

/-! # The strain log-moment profile

The derivatives of the cumulant-generating function are expressed using the
exponentially tilted shell law. Equivalence of the tilt and the original law
gives strict positivity of the tilted variance.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

private theorem qiStrain_integral_neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) (hs : μ.map X = μ.map (fun ω ↦ -X ω))
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (-X ω) ∂μ = ∫ ω, f (X ω) ∂μ := by
  rw [← integral_map (show Measurable (fun ω ↦ -X ω) from hX.neg).aemeasurable
    hf.aestronglyMeasurable, ← hs, integral_map hX.aemeasurable hf.aestronglyMeasurable]

/-- Every exponential moment of the axial strain is integrable. -/
theorem axialStrain_exp_integrable (cstar : ℝ) (ρ : ProbabilityMeasure (ShellField d))
    (hρ : IsModelZeroShellLaw cstar ρ) (t : ℝ) :
    Integrable (fun j ↦ Real.exp (t * axialStrain cstar hρ.1.1 j)) ρ.toMeasure := by
  obtain ⟨hcstar, M, hM, _, rfl⟩ := hρ
  obtain ⟨C, hC, h⟩ := exists_axialStrain_exp_sq_bound d cstar hcstar.1
  obtain ⟨h, -⟩ := h M M.gamma hM
  let X := axialStrain (d := d) cstar hcstar.1
  refine (h.const_mul (Real.exp (C * t ^ 2 / 4))).mono'
    (((measurable_axialStrain (d := d) cstar hcstar.1).const_mul t).exp.aestronglyMeasurable)
    (.of_forall fun j ↦ ?_)
  change ‖Real.exp (t * X j)‖ ≤ Real.exp (C * t ^ 2 / 4) * Real.exp (X j ^ 2 / C)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add, Real.exp_le_exp]
  apply (mul_le_mul_iff_left₀ hC).mp
  rw [add_mul, div_mul_cancel₀ _ hC.ne']
  nlinarith only [sq_nonneg (X j - C * t / 2)]

/-- The non-Gaussian clauses about the profile itself in Section 11, Step 1(i). -/
theorem strainProfile_analytic_properties (cstar : ℝ) (ρ : ProbabilityMeasure (ShellField d))
    (hρ : IsModelZeroShellLaw cstar ρ) :
    let Υ := strainProfile cstar ρ hρ
    Υ 0 = 0 ∧
    (∀ t : ℝ, 0 < deriv (deriv Υ) t) ∧
    (∀ t : ℝ, Υ (-t) = Υ t) ∧
    ContDiff ℝ (⊤ : ℕ∞) Υ ∧ StrictConvexOn ℝ Set.univ Υ ∧
    ∀ t : ℝ, Real.logb 3 (1 + Real.log 3 / (2 * (d + 2)) * t ^ 2) ≤ Υ t := by
  obtain ⟨hcstar, M, hM, hRot, rfl⟩ := hρ
  let ρ := ShellField.zeroShellLaw M.P
  let X := axialStrain (d := d) cstar hcstar.1
  let Υ := strainProfile cstar ρ (show IsModelZeroShellLaw cstar ρ from ⟨hcstar, M, hM, hRot, rfl⟩)
  show Υ 0 = 0 ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have hX : Measurable X := measurable_axialStrain cstar hcstar.1
  have hsym := map_axialStrain_neg M M.gamma cstar hcstar.1 hM
  have hLp := memLp_axialStrain M M.gamma cstar hcstar.1 hM
  have hsq := integral_axialStrain_sq M M.gamma cstar hcstar.1 hM hRot
  have hexp (t : ℝ) : Integrable (fun j ↦ Real.exp (t * X j)) ρ.toMeasure :=
    axialStrain_exp_integrable cstar ρ ⟨hcstar, M, hM, hRot, rfl⟩ t
  have hset : integrableExpSet X ρ.toMeasure = Set.univ := Set.eq_univ_of_forall hexp
  have hinterior (t : ℝ) : t ∈ interior (integrableExpSet X ρ.toMeasure) := by
    rw [hset, interior_univ]
    trivial
  have hform : Υ = fun t ↦ cgf X ρ.toMeasure t / Real.log 3 := rfl
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have heven (t : ℝ) : mgf X ρ.toMeasure (-t) = mgf X ρ.toMeasure t := by
    simp only [mgf, neg_mul, ← mul_neg]
    exact qiStrain_integral_neg hX hsym (show Measurable (fun x : ℝ ↦ Real.exp (t * x)) from by fun_prop)
  have hmean : ∫ j, X j ∂ρ.toMeasure = 0 := by
    have h := qiStrain_integral_neg hX hsym (measurable_id (α := ℝ))
    simp only [id_eq, integral_neg] at h
    linarith
  have hdiff : ContDiff ℝ (⊤ : ℕ∞) Υ := by
    rw [hform]
    exact (contDiff_iff_contDiffAt.2 fun t ↦ (analyticAt_cgf (hinterior t)).contDiffAt).div_const _
  have hpos (t : ℝ) : 0 < deriv (deriv Υ) t := by
    let ν := ρ.toMeasure.tilted (fun j ↦ t * X j)
    have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (hexp t)
    have hV : 0 < variance X ν := by
      refine lt_of_le_of_ne (variance_nonneg _ _) fun he ↦ ?_
      have hae := ae_eq_integral_of_variance_eq_zero (memLp_tilted_mul (hinterior t) 2) he.symm
      have hac : ρ.toMeasure ≪ ν := absolutelyContinuous_tilted (hexp t)
      have hconst : X =ᵐ[ρ.toMeasure] (fun _ ↦ ∫ j, X j ∂ν) := hac.ae_le hae
      have hz : ∫ j, X j ∂ν = 0 := by
        simpa [hmean] using (integral_congr_ae hconst : (∫ j, X j ∂ρ.toMeasure) = _).symm
      have heq : (fun j ↦ X j ^ 2) =ᵐ[ρ.toMeasure] (fun _ ↦ 0) :=
        hconst.mono fun j hj ↦ by
          change X j = (∫ j, X j ∂ν) at hj
          simp [hj, hz]
      have hzero : (∫ j, X j ^ 2 ∂ρ.toMeasure) = 0 :=
        (integral_congr_ae heq).trans (integral_zero _ _)
      exact (div_pos hlog (by positivity)).ne' (hsq.symm.trans hzero)
    have hfirst : deriv Υ = fun u ↦ deriv (cgf X ρ.toMeasure) u / Real.log 3 := by
      rw [hform]
      exact funext fun _ ↦ deriv_div_const _
    rw [hfirst, deriv_div_const, ← iteratedDeriv_one, ← iteratedDeriv_succ',
      ← variance_tilted_mul (hinterior t)]
    exact div_pos hV hlog
  refine ⟨?_, hpos, fun t ↦ ?_, hdiff,
    strictConvexOn_of_deriv2_pos' convex_univ hdiff.continuous.continuousOn (fun t _ ↦ hpos t),
    fun t ↦ ?_⟩
  · rw [hform]
    simp only [cgf_zero, zero_div]
  · change Υ (-t) = Υ t
    rw [hform]
    exact congrArg (fun r ↦ Real.log r / Real.log 3) (heven t)
  · have hlower (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
      rw [← Real.cosh_abs, show |x| = 2 * (|x| / 2) from by ring,
        Real.cosh_two_mul, Real.cosh_sq]
      have h := (Real.self_le_sinh_iff).2 (show 0 ≤ |x| / 2 by positivity)
      have hsq' := pow_le_pow_left₀ (show 0 ≤ |x| / 2 by positivity) h 2
      rw [div_pow, sq_abs] at hsq'
      linarith
    have hneg : Integrable (fun j ↦ Real.exp (-(t * X j))) ρ.toMeasure := by
      simpa only [neg_mul] using hexp (-t)
    have havg : Integrable (fun j ↦ Real.cosh (t * X j)) ρ.toMeasure := by
      simpa only [Real.cosh_eq, Pi.add_apply] using ((hexp t).add hneg).div_const 2
    have hl : Integrable (fun j ↦ 1 + t ^ 2 / 2 * X j ^ 2) ρ.toMeasure :=
      (integrable_const _).add (hLp.integrable_sq.const_mul _)
    have h := integral_mono hl havg (fun j ↦ by
      convert hlower (t * X j) using 1
      ring)
    rw [integral_add (integrable_const _) (hLp.integrable_sq.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hsq] at h
    simp only [Real.cosh_eq] at h
    rw [integral_div, integral_add (hexp t) hneg] at h
    simp only [← neg_mul] at h
    change 1 + t ^ 2 / 2 * (Real.log 3 / (d + 2)) ≤
      (mgf X ρ.toMeasure t + mgf X ρ.toMeasure (-t)) / 2 at h
    rw [heven] at h
    change Real.logb 3 (1 + Real.log 3 / (2 * (d + 2)) * t ^ 2) ≤
      Real.logb 3 (mgf X ρ.toMeasure t)
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    linarith only [h, show t ^ 2 / 2 * (Real.log 3 / (d + 2)) =
      Real.log 3 / (2 * (d + 2)) * t ^ 2 by rw [← div_div]; ring]

end QuenchedIntermittency
