module

public import SpontaneousStochasticity.DisplacementMoments.Quenched
import SpontaneousStochasticity.AnnealedMoments.Displacement
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # The three displacement bounds of the viscous transfer -/

public section

namespace SpontaneousStochasticity.DisplacementMoments

open Algsuperdiff.Section5.Support Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal

/-- The quenched mean and directional second moment are measurable on every
regular carrier of a supplied viscous family. -/
theorem viscous_displacement_observables_measurable {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (nu : {v : ℝ // 0 < v})
    {A : Set (ShellSequence d)} (hAreg : A ⊆ OmegaReg d gamma)
    (negative : Bool) (F : A → Vec d → PathLaw d)
    (hF : ∀ j : A, IsViscousPathFamily hg
      (if negative then Gauge.negateOmegaReg ⟨j.1, hAreg j.2⟩ else ⟨j.1, hAreg j.2⟩) nu (F j))
    (t : NNReal) (e : Vec d) :
    Measurable (fun j : A => ∫ w, w t ∂(F j 0).toMeasure) ∧
    Measurable (fun j : A => ∫ w, (vecDot e (w t)) ^ (2 : ℕ) ∂(F j 0).toMeasure) := by
  let J (j : A) : OmegaReg d gamma :=
    if negative then Gauge.negateOmegaReg ⟨j.1, hAreg j.2⟩ else ⟨j.1, hAreg j.2⟩
  have hJ : Measurable J := by
    have hpos : Measurable (fun j : A => (⟨j.1, hAreg j.2⟩ : OmegaReg d gamma)) :=
      measurable_subtype_coe.subtype_mk
    have hneg : Measurable (Gauge.negateOmegaReg (d := d) (gamma := gamma)) :=
      (Algsuperdiff.Frozen.Assumptions.ShellField.measurable_negateSequence.comp
        measurable_subtype_coe).subtype_mk
    cases negative
    · exact hpos
    · exact hneg.comp hpos
  have hEq : F = fun j => Viscous.livePathLawFor hd hg (J j) nu := by
    funext j
    exact Viscous.isViscousPathFamily_unique hd (hF j)
      (Viscous.livePathLawFor_isViscousPathFamily hd hg (J j) nu)
  have hLaw : @Measurable _ _ inferInstance (borel (PathLaw d)) (fun j : A => F j 0) := by
    rw [hEq]
    exact (Viscous.measurable_uncurry_viscousPathLaw hd hg nu).comp (hJ.prodMk measurable_const)
  have hMeasure : Measurable (fun j : A => (F j 0).toMeasure) := by
    let : ∀ j : A, IsProbabilityMeasure (F j 0).toMeasure := fun j => (F j 0).2
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (BorelSpace.measurable_eq (α := ContinuousPath (Vec d))) isPiSystem_isOpen ?_
    intro U hU
    have hEval : @Measurable _ _ (borel (PathLaw d)) inferInstance
        (fun law : PathLaw d => law.toMeasure U) := by
      let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
      let : BorelSpace (PathLaw d) := ⟨rfl⟩
      apply LowerSemicontinuous.measurable
      apply lowerSemicontinuous_iff_le_liminf.mpr
      intro law
      exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
        (show Filter.Tendsto id (nhds law) (nhds law) from Filter.tendsto_id) hU
    exact hEval.comp hLaw
  let κ : ProbabilityTheory.Kernel A (ContinuousPath (Vec d)) := ⟨_, hMeasure⟩
  have hEval := ContinuousPath.continuous_eval (alpha := Vec d) t
  have hDot : Continuous (fun x : Vec d => vecDot e x) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  exact ⟨(hEval.stronglyMeasurable.integral_kernel (κ := κ)).measurable,
    (((hDot.comp hEval).pow 2).stronglyMeasurable.integral_kernel (κ := κ)).measurable⟩

/-- Part (i) of the displacement transfer in SS §7, for an arbitrary
positive-viscosity family with the killed-resolvent characterization. -/
theorem viscous_displacement_moments (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ c C g0 : ℝ, 0 < c ∧ 0 < C ∧
      ∃ (hg0 : g0 ∈ Ioc (0 : ℝ) (1 / 32)),
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g0)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      ∀ (nu : {v : ℝ // 0 < v}) {A : Set (ShellSequence d)},
        MeasurableSet A → P.toMeasure A = 1 →
        ∀ (hAreg : A ⊆ OmegaReg d gamma)
        (negative : Bool) (F : A → Vec d → PathLaw d),
        (∀ j : A, IsViscousPathFamily ⟨hg.1, hg.2.trans hg0.2⟩
          (if negative then Gauge.negateOmegaReg ⟨j.1, hAreg j.2⟩ else ⟨j.1, hAreg j.2⟩) nu (F j)) →
        ∀ (t : NNReal), 0 < t → ∀ e : Vec d, vecDot e e = 1 → ∀ p : ℝ, 1 ≤ p →
          p ≤ c * gamma⁻¹ * (1 + |Real.log gamma|) ^ (-6 : ℤ) →
          let R := intrinsicScale nu.1 cstar gamma (t : ℝ)
          let Λ := 1 + |Real.log gamma|
          let μ := P.toMeasure.comap ((↑) : A → ShellSequence d)
          (∀ᵐ j ∂μ, Integrable (fun w => w t) (F j 0).toMeasure ∧
            Integrable (fun w => (vecDot e (w t)) ^ (2 : ℕ)) (F j 0).toMeasure) ∧
          (∫⁻ j : A, ENNReal.ofReal
            |(∫ w, (vecDot e (w t)) ^ (2 : ℕ) ∂(F j 0).toMeasure) - 2 * R ^ (2 : ℕ)| ^ p ∂μ) ^ p⁻¹ ≤
              ENNReal.ofReal (C * (Real.sqrt p + Real.sqrt Λ) * Real.sqrt gamma * Λ ^ (4 : ℕ) * R ^ (2 : ℕ)) ∧
          (∫⁻ j : A, ENNReal.ofReal (euclideanNorm (∫ w, w t ∂(F j 0).toMeasure)) ^ (2 * p) ∂μ) ^ (2 * p)⁻¹ ≤
            ENNReal.ofReal (C * Real.sqrt (p + Λ) * Real.sqrt gamma * Λ ^ (7 / 2 : ℝ) * R) ∧
          (∫⁻ j : A, (∫⁻ w, ENNReal.ofReal (euclideanNorm (w t) ^ (2 * p))
            ∂(F j 0).toMeasure) ∂μ) ^ (1 / (2 * p)) ≤
              ENNReal.ofReal (C * Real.sqrt p * R) := by
  obtain ⟨cq, Cq, gq, hcq, hCq, hgq, hquenched⟩ :=
    viscous_quenched_displacement_moments d hd cstar hcstar
  obtain ⟨ca, Ca, ga, hca, hCa, hga, hannealed⟩ :=
    AnnealedMoments.viscous_annealed_displacement_moment d hd cstar hcstar
  let c := min cq ca
  let C := max Cq Ca
  let g0 := min gq ga
  have hg0 : g0 ∈ Ioc (0 : ℝ) (1 / 32) :=
    ⟨lt_min hgq.1 hga.1, (min_le_left _ _).trans hgq.2⟩
  refine ⟨c, C, g0, lt_min hcq hca, hCq.trans_le (le_max_left _ _), hg0, ?_⟩
  intro gamma hg P hP nu A hA hfull hAreg negative F hF t ht e he p hp hpr R Λ μ
  have hgq' : gamma ≤ gq := hg.2.trans (min_le_left _ _)
  have hga' : gamma ≤ ga := hg.2.trans (min_le_right _ _)
  have hgam := hg.1
  have hrate : 0 ≤ gamma⁻¹ * Λ ^ (-6 : ℤ) := by
    dsimp only [Λ]
    positivity
  have hprq : p ≤ cq * gamma⁻¹ * Λ ^ (-6 : ℤ) := by
    simp only [mul_assoc] at hpr ⊢
    exact hpr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hrate)
  have hpra : p ≤ ca * gamma⁻¹ * Λ ^ (-6 : ℤ) := by
    simp only [mul_assoc] at hpr ⊢
    exact hpr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hrate)
  obtain ⟨hi, hq1, hq2⟩ :=
    hquenched gamma ⟨hg.1, hgq'⟩ P hP nu hA hfull hAreg negative F hF t ht e he p hp hprq
  have ha := hannealed gamma ⟨hg.1, hga'⟩ P hP nu hA hfull hAreg negative F hF t ht p hp hpra
  have hR : 0 < R := intrinsicScale_pos nu.2 hcstar hg.1 (show 0 < (t : ℝ) from ht)
  have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity
  refine ⟨hi, hq1.trans (ENNReal.ofReal_le_ofReal ?_), hq2.trans (ENNReal.ofReal_le_ofReal ?_),
    ha.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

end SpontaneousStochasticity.DisplacementMoments
