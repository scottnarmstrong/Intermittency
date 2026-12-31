module

public import SpontaneousStochasticity.Omit.InteriorEllipticity
public import SpontaneousStochasticity.Blocksetup.CutoffEllipticity
import SpontaneousStochasticity.Fixed.Membership
import SpontaneousStochasticity.Defect.Class

/-! # The two ellipticity moments for the interior remainder -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02 MeasureTheory
open Homogenization.Book Interfaces.Blocksetup Blocks Blocksetup CoarseObservables
open scoped ENNReal

/-- Identify the coefficient on every triadic subcube of the centered family. -/
theorem omission_centered_cutoff_apply {d : ℕ} (ν : {v : ℝ // 0 < v}) (m : ℤ)
    (adjoint : Bool) (ω : ShellSequence d) (Q : TriadicCube d) (x : Vec d) :
    ((blockCenteredCoeffFamily ν 0 (retainedShellSum m ∅ ∅ ω)
      (retainedShellSum_skew m ∅ ∅ ω) adjoint).coeffOn Q).toCoeffField x =
      ν.1 • (1 : Mat d) + (if adjoint then -1 else 1 : ℝ) • retainedShellSum m ∅ ∅ ω x := by
  cases adjoint
  · rw [block_centeredCoeff_apply, add_zero]
    simp
  · simp only [blockCenteredCoeffFamily, ite_true, Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField,
      Ch04.coeffOnOfAEEllipticOn_toCoeffField]
    change ν.1 • (1 : Mat d) + (retainedShellSum m ∅ ∅ ω (x + 0)).transpose =
      ν.1 • (1 : Mat d) + (-1 : ℝ) • retainedShellSum m ∅ ∅ ω x
    rw [add_zero, retainedShellSum_skew, neg_one_smul]

/-- At the center zero both the inverse lower ellipticity and the
harmonic ellipticity majorant hold with the same signed carrier. -/
theorem exists_omission_interior_cutoff (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ A B : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < A ∧ 0 < B ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m j : ℤ), m ≤ j → ∀ adjoint : Bool,
      let Q := originCube d j
      let σ := effectiveDiffusivity P hP m ν
      let a := fun ω => blockCenteredCoeffFamily ν 0 (retainedShellSum m ∅ ∅ ω)
        (retainedShellSum_skew m ∅ ∅ ω) adjoint
      let L := fun ω => σ.1 * (Homogenization.Book.Ch02.lambdaSq Q (1 / 4) (.finite 2) (a ω))⁻¹
      MemLp L 12 P.toMeasure ∧ eLpNorm L 12 P.toMeasure ≤ ENNReal.ofReal A ∧
      ∃ Z : ShellSequence d → ℝ, MemLp Z 24 P.toMeasure ∧ eLpNorm Z 24 P.toMeasure ≤ ENNReal.ofReal B ∧
        ∀ ω, 0 ≤ Z ω ∧ LambdaS Q (1 / 4) (a ω) / σ.1 + σ.1 / lambdaS Q (1 / 4) (a ω) ≤ Z ω := by
  obtain ⟨gL, hgL, hgL32, HL⟩ :=
    block_cutoff_inverse_ellipticity_moments_cond Fixed.fixedCutoffIStmt_holds d cstar hcstar
  obtain ⟨A, hA, HL⟩ := HL 12 (by norm_num)
  obtain ⟨gZ, hgZ, _, HZ⟩ := exists_omission_interior_ellipticity d cstar hcstar
  obtain ⟨B, hB, HZ⟩ := HZ 24 (by norm_num)
  refine ⟨min gL gZ, A, B, lt_min hgL hgZ, (min_le_left _ _).trans hgL32, hA, hB, ?_⟩
  intro γ hγ hsmall P hP ν m j hm adjoint Q σ a L
  have H := HL γ hγ (hsmall.trans (min_le_left _ _)) P hP ν m j hm 0 adjoint
  rw [ENNReal.ofReal_ofNat] at H
  refine ⟨H.1, H.2, ?_⟩
  let hk := retainedShellSum_cutoff_isStationarySkewField hP m
  let F := fun ω => Defect.finiteRangeCoeffFamily hk ν (ShellField.translateSequence 0 ω)
  let Ft := fun ω => Defect.finiteRangeCoeffFamily (Grad.stationarySkewField_neg hk) ν
    (ShellField.translateSequence 0 ω)
  let Z := fun ω => relativeCoarseEllipticity Q (F ω) (1 / 32) σ
  have HH := HZ γ hγ (hsmall.trans (min_le_right _ _)) P hP ν m j hm 0
  rw [ENNReal.ofReal_ofNat] at HH
  refine ⟨Z, HH.1, HH.2.1, fun ω => ?_⟩
  have he (ω' : ShellSequence d) : ShellField.translateSequence (0 : Vec d) ω' = ω' :=
    funext fun n => ShellField.translate_zero _
  let f := if adjoint then Ft ω else F ω
  have hEq (R : TriadicCube d) : CoeffOn.AEEq ((a ω).coeffOn R) (f.coeffOn R) := by
    refine Filter.Eventually.of_forall fun x => ?_
    rw [omission_centered_cutoff_apply]
    cases adjoint
    · simp only [f, F, Bool.false_eq_true, ite_false, he, one_smul]
      rfl
    · simp only [f, Ft, ite_true, he, neg_one_smul]
      rfl
  have hZ : 0 ≤ Z ω := by
    change 0 ≤ σ.1⁻¹ * Ch02.LambdaSq Q (1 / 32) (.finite 1) (F ω) +
      σ.1 * (Ch02.lambdaSq Q (1 / 32) (.finite 1) (F ω))⁻¹
    exact add_nonneg
      (mul_nonneg (inv_nonneg.mpr σ.2.le) (LambdaSq_finite_nonneg Q (F ω) (by norm_num) (by norm_num)))
      (mul_nonneg σ.2.le (inv_nonneg.mpr (lambdaSq_finite_nonneg Q (F ω) (by norm_num) (by norm_num))))
  refine ⟨hZ, ?_⟩
  rw [LambdaS_eq_ofAEEq hEq Q (1 / 4), lambdaS_eq_ofAEEq hEq Q (1 / 4)]
  cases adjoint
  · exact (HH.2.2 ω).1
  · exact (HH.2.2 ω).2

end SpontaneousStochasticity.Omit
