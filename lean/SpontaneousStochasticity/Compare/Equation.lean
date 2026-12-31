module

public import SpontaneousStochasticity.Compare.Clipping
public import SpontaneousStochasticity.Grad.BoundedSolve
public import SpontaneousStochasticity.Grad.SkewFieldFlux
import SpontaneousStochasticity.Compare.Neumann

/-! # The common carrier for the signed comparison equations -/

public section

namespace SpontaneousStochasticity.Compare

open Grad Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The stationary Riesz projection in its orthogonal projection representation. -/
noncomputable abbrev comparisonProjection (P : ProbabilityMeasure (ShellSequence d)) :
    ShellGradientL2 P →L[ℝ] ShellGradientL2 P :=
  (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection

/-- The variational equation at line 769. Use sign scalars 1 and −1 for the
coefficient (I ± B_tr). All solutions live in the same full potential space. -/
@[expose] def IsComparisonSolution
    (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure)
    (sign : ℝ) (H V : ShellGradientL2 P) : Prop :=
  V ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ ∧
    V + sign • shellBoundedCoefficientOperator K V + H ∈
      (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmoduleᗮ

/-- On the potential space the weak equation is the projected inverse equation. -/
theorem isComparisonSolution_iff_projected
    (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure)
    (sign : ℝ) (H V : ShellGradientL2 P) :
    IsComparisonSolution K sign H V ↔
      V + sign • comparisonProjection P (shellBoundedCoefficientOperator K V) =
        -comparisonProjection P H := by
  let S := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  let R := comparisonProjection P
  have hr {u : ShellGradientL2 P} : R u = 0 ↔ u ∈ Sᗮ := by
    change u ∈ R.toLinearMap.ker ↔ _
    rw [Submodule.ker_starProjection]
  have hsum : R (V + sign • shellBoundedCoefficientOperator K V + H) =
      R V + sign • R (shellBoundedCoefficientOperator K V) + R H := by
    rw [map_add, map_add, map_smul]
  change V ∈ S ∧ V + sign • shellBoundedCoefficientOperator K V + H ∈ Sᗮ ↔ _
  constructor
  · rintro ⟨hV, horth⟩
    have hz := hr.mpr horth
    rw [hsum, S.starProjection_eq_self_iff.mpr hV] at hz
    exact eq_neg_of_add_eq_zero_left hz
  · intro hV
    have hmem : V ∈ S := by
      have hv : V = -R H - sign • R (shellBoundedCoefficientOperator K V) :=
        eq_sub_of_add_eq hV
      rw [hv]
      exact S.sub_mem (S.neg_mem (S.starProjection_apply_mem H))
        (S.smul_mem sign (S.starProjection_apply_mem _))
    refine ⟨hmem, hr.mp ?_⟩
    rw [hsum, S.starProjection_eq_self_iff.mpr hmem, hV, neg_add_cancel]

/-- The signed comparison equations have unique solutions in the common
potential carrier at exponent two. -/
theorem existsUnique_comparison_solution_two
    (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure)
    (hK : ‖K‖ ≤ 1 / 4) (sign : ℝ) (hs : |sign| = 1) (H : ShellGradientL2 P) :
    ∃ V : ShellGradientL2 P, IsComparisonSolution K sign H V ∧
      ‖V‖ ≤ (4 / 3) * ‖comparisonProjection P H‖ ∧
      ∀ V' : ShellGradientL2 P, IsComparisonSolution K sign H V' → V' = V := by
  let R := comparisonProjection P
  let T := sign • R.comp (shellBoundedCoefficientOperator K)
  have hKop : ‖shellBoundedCoefficientOperator K‖ ≤ ‖K‖ := by
    let L := (ContinuousLinearMap.id ℝ (HilbertVec d →L[ℝ] HilbertVec d)).holderL
      P.toMeasure ∞ 2 2
    have he : shellBoundedCoefficientOperator K = L K := by
      ext V : 1
      apply Lp.ext
      exact (ae_shellBoundedCoefficientOperator_apply K V).trans
        ((ContinuousLinearMap.id ℝ (HilbertVec d →L[ℝ] HilbertVec d)).coeFn_holder K V).symm
    rw [he]
    calc
      _ ≤ ‖(ContinuousLinearMap.id ℝ (HilbertVec d →L[ℝ] HilbertVec d)).holderL
          P.toMeasure ∞ 2 2‖ * ‖K‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖K‖ := mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.norm_holderL_le _).trans (ContinuousLinearMap.norm_id_le))
        (norm_nonneg _)
      _ = ‖K‖ := one_mul _
  have hR : ‖R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa only [one_mul] using Submodule.norm_starProjection_apply_le _ v
  have hT : ‖T‖ ≤ 1 / 4 := by
    change ‖sign • R.comp (shellBoundedCoefficientOperator K)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, hs, one_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hR (hKop.trans hK) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  obtain ⟨V, hV, hbound, huniq⟩ := existsUnique_comparison_neumann T hT (-R H)
  exact ⟨V, (isComparisonSolution_iff_projected K sign H V).mpr hV,
    by simpa only [norm_neg] using hbound, fun V' hV' =>
      huniq V' ((isComparisonSolution_iff_projected K sign H V').mp hV')⟩

end SpontaneousStochasticity.Compare
