module

public import SpontaneousStochasticity.Grad.AffineRealization
public import SpontaneousStochasticity.Grad.StationaryEnergy
public import SpontaneousStochasticity.Grad.AdjointField

/-! # The unique stationary gradient and its adjoint counterpart -/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization Algsuperdiff.Frozen.Assumptions MeasureTheory
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem shellLp_norm_eq_sqrt (V : ShellGradientL2 P) :
    ‖V‖ = Real.sqrt (∫ ω, ‖V ω‖ ^ 2 ∂P.toMeasure) := by
  calc
    ‖V‖ = Real.sqrt (‖V‖ ^ 2) := (Real.sqrt_sq (norm_nonneg V)).symm
    _ = _ := by
      rw [← real_inner_self_eq_norm_sq V, L2.inner_def]
      simp_rw [real_inner_self_eq_norm_sq]

/-- Existence and uniqueness in the full potential space. The unique
solution has an almost-everywhere representative measurable with respect
to the invariant sub-σ-algebra, satisfies the energy bound, and has a
harmonic realization on the common triadic exhaustion. -/
theorem existsUnique_shell_stationary_gradient (hP : ShellLaw d gamma cstar P)
    (m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi})
    (hshift : ∀ y : Vec d, @Measurable _ _ m.1 m.1 (ShellField.translateSequence y))
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (hκm : @Measurable _ _ m.1 _ (fun ω => κ ω 0))
    (ν : ℝ) (hν : 0 < ν) (e : Vec d) :
    let a (ω : ShellSequence d) := ν • (1 : Mat d) + κ ω 0
    ∃ F : ShellGradientL2 P,
      IsShellStationaryGradient P a e F ∧
      (∀ F' : ShellGradientL2 P, IsShellStationaryGradient P a e F' → F' = F) ∧
      @AEStronglyMeasurable _ _ _ m.1 _ (F : ShellSequence d → HilbertVec d) P.toMeasure ∧
      ν * Real.sqrt (∫ ω, ‖F ω‖ ^ 2 ∂P.toMeasure) ≤
        Real.sqrt (∫ ω, vecNormSq (matVecMul (κ ω 0) e) ∂P.toMeasure) ∧
      ∀ᵐ ω ∂P.toMeasure, ∃ u : Vec d → ℝ, ∀ M : ℕ+,
        let U : Set (Vec d) := triadicCube d M
        let g := fun x => e + (shellRealization F ω x).toVec
        MemScalarL2 U u ∧ GradMemL2On U g ∧ HasWeakGradientOn U u g ∧
          IsAHarmonicGradient (fun x => ν • (1 : Mat d) + κ ω x) U g := by
  obtain ⟨F, he, hFm, hF, hFbound⟩ := exists_shell_stationary_gradient hP m hshift hκ hκm ν hν e
  refine ⟨F, hF, fun F' hF' => shell_stationary_gradient_unique hP hκ ν hν e hF' hF,
    mem_lpMeas_iff_aestronglyMeasurable.mp (shellPotentialSpace_le_lpMeas m hshift hFm), ?_,
    ae_stationary_gradient_harmonic hP hκ ν e F hF⟩
  rw [← shellLp_norm_eq_sqrt F]
  refine hFbound.trans_eq ?_
  rw [shellLp_norm_eq_sqrt]
  congr 1
  apply integral_congr_ae
  refine (he.coeFn_toLp).mono fun ω hω => ?_
  change ‖he.toLp _ ω‖ ^ 2 = vecNormSq (matVecMul (κ ω 0) e)
  rw [hω, HilbertVec.norm_sq_eq_sum_sq]
  simp only [vecNormSq, vecDot, pow_two]
  rfl

/-- The adjoint coefficient has a unique stationary gradient at the same
slope, with the corresponding harmonic realization. -/
theorem existsUnique_shell_adjoint_stationary_gradient (hP : ShellLaw d gamma cstar P)
    (m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi})
    (hshift : ∀ y : Vec d, @Measurable _ _ m.1 m.1 (ShellField.translateSequence y))
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (hκm : @Measurable _ _ m.1 _ (fun ω => κ ω 0))
    (ν : ℝ) (hν : 0 < ν) (e : Vec d) :
    let a (ω : ShellSequence d) := (ν • (1 : Mat d) + κ ω 0).transpose
    ∃ F : ShellGradientL2 P,
      IsShellStationaryGradient P a e F ∧
      (∀ F' : ShellGradientL2 P, IsShellStationaryGradient P a e F' → F' = F) ∧
      @AEStronglyMeasurable _ _ _ m.1 _ (F : ShellSequence d → HilbertVec d) P.toMeasure ∧
      ν * Real.sqrt (∫ ω, ‖F ω‖ ^ 2 ∂P.toMeasure) ≤
        Real.sqrt (∫ ω, vecNormSq (matVecMul ((κ ω 0).transpose) e) ∂P.toMeasure) ∧
      ∀ᵐ ω ∂P.toMeasure, ∃ u : Vec d → ℝ, ∀ M : ℕ+,
        let U : Set (Vec d) := triadicCube d M
        let g := fun x => e + (shellRealization F ω x).toVec
        MemScalarL2 U u ∧ GradMemL2On U g ∧ HasWeakGradientOn U u g ∧
          IsAHarmonicGradient (fun x => (ν • (1 : Mat d) + κ ω x).transpose) U g := by
  have he (ω : ShellSequence d) (x : Vec d) :
      (ν • (1 : Mat d) + κ ω x).transpose = ν • (1 : Mat d) + -κ ω x := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hκ.2.2.1]
  simpa only [he, hκ.2.2.1] using existsUnique_shell_stationary_gradient hP m hshift
    (stationarySkewField_neg hκ) hκm.neg ν hν e

end SpontaneousStochasticity.Grad
