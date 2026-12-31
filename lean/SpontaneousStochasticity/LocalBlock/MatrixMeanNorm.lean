module

public import SpontaneousStochasticity.LocalBlock.MatrixMean
import Algsuperdiff.Section3.Provider.Stream.CutoffSecondMoment
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm

/-! # The matrix mean estimate in the operator norm -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3.Provider.Stream
open Interfaces.Dirmean Interfaces.Contract

private theorem localBlock_matrixOperatorNorm_of_entryBound {d : ℕ} (A : Mat d) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i j, |A i j| ≤ C) : matrixOperatorNorm A ≤ d * C := by
  refine (matrixOperatorNorm_le_matrixFrobeniusNorm A).trans ?_
  have hsq := matrixFrobeniusNormSq_le_of_abs_entry_le h
  change Real.sqrt (matrixFrobeniusNormSq A) ≤ _
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, hsq.trans_eq (mul_pow _ _ _).symm⟩

/-- An entrywise discrepancy of size (E) from a scalar matrix
costs (dE) in the operator norm, preserving the scalar term exactly. -/
theorem localBlock_matrixOperatorNorm_le_scalar_add {d : ℕ} [NeZero d] (A : Mat d)
    (s E : ℝ) (hE : 0 ≤ E) (h : ∀ i j, |A i j - scalarMatrix s i j| ≤ E) :
    matrixOperatorNorm A ≤ |s| + d * E := by
  refine (matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub A (scalarMatrix s)).trans ?_
  rw [scalarMatrix, matrixOperatorNorm_smul_one_eq_abs]
  exact add_le_add le_rfl (localBlock_matrixOperatorNorm_of_entryBound (A - scalarMatrix s) hE h)

/-- The untruncated expectation has operator norm bounded by the
viscosity sensitivity with coefficient (3^{-d}) and the matrix mean
error with coefficient (d), as in line 549. -/
theorem localBlock_cellMatrix_mean_operatorNorm (d : ℕ) (cstar Cψ : ℝ) (hd : 2 ≤ d)
    (hcs : 0 < cstar) (hCψ : 0 < Cψ) (Creg : ℝ) :
    letI : NeZero d := ⟨by omega⟩
    Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∃ α C4 γ₀ : ℝ, 0 < α ∧ α ≤ 1 / 4 ∧ 0 < C4 ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      Creg * Real.sqrt γ₀ ≤ 1 / 4 ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m k : ℤ), dirichletCellMinScale d ≤ k →
      ∀ ψ : Vec d → ℝ, ∀ hψ : isDirichletCellBump (m + k) Cψ ψ,
      let σ := effectiveDiffusivity P hP m ν
      let S := fun v : ℝ => if hv : 0 < v then
        (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
      let M : Mat d := fun i j => ∫ ω, localBlock_cellMatrix m k ν σ Cψ ψ hψ ω i j ∂P.toMeasure
      matrixOperatorNorm
          (M - scalarMatrix ((3 : ℝ) ^ (-(d : ℤ)) * (ν.1 * derivWithin S (Set.Ioi 0) ν.1 / σ.1))) ≤
        d * C4 * (3 : ℝ) ^ (-α * (k : ℝ)) * (Pairing.localPairingFourthMoment hP Creg m ν).toReal ∧
      matrixOperatorNorm M ≤
        (3 : ℝ) ^ (-(d : ℤ)) * cutoffSensitivity P hP m ν +
          d * C4 * (3 : ℝ) ^ (-α * (k : ℝ)) * (Pairing.localPairingFourthMoment hP Creg m ν).toReal := by
  let : NeZero d := ⟨by omega⟩
  intro hreg
  obtain ⟨α, C4, γ₀, hα, hα₁, hC4, hγ₀, hγ₀le, hβ, HM⟩ :=
    localBlock_cellMatrix_mean d cstar Cψ hd hcs hCψ Creg hreg
  refine ⟨α, C4, γ₀, hα, hα₁, hC4, hγ₀, hγ₀le, hβ, ?_⟩
  intro γ hγ hsmall P hP ν m k hk ψ hψ σ S M
  let t := (3 : ℝ) ^ (-(d : ℤ)) * (ν.1 * derivWithin S (Set.Ioi 0) ν.1 / σ.1)
  let E := C4 * (3 : ℝ) ^ (-α * (k : ℝ)) * (Pairing.localPairingFourthMoment hP Creg m ν).toReal
  have he (i j : Fin d) : |M i j - scalarMatrix t i j| ≤ E := by
    have hh := (HM hγ hsmall hP ν m k hk ψ hψ i j).2
    have hδ : vecDot (basisVec i) (basisVec j) = if i = j then 1 else 0 := by
      rw [vecDot_basisVec_left, basisVec_apply]
    have hentry : scalarMatrix t i j =
        (3 : ℝ) ^ (-(d : ℤ)) * vecDot (basisVec i) (basisVec j) * (ν.1 * derivWithin S (Set.Ioi 0) ν.1 / σ.1) := by
      rw [hδ, scalarMatrix, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst j
        simp [t]
      · simp [hij, Matrix.one_apply_ne hij]
    rw [hentry]
    exact hh
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have h₁ := localBlock_matrixOperatorNorm_of_entryBound (M - scalarMatrix t) hE he
  have h₂ := localBlock_matrixOperatorNorm_le_scalar_add M t E hE he
  have hnorm : |t| = (3 : ℝ) ^ (-(d : ℤ)) * cutoffSensitivity P hP m ν := by
    dsimp only [t, cutoffSensitivity, S]
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ (-(d : ℤ))),
      abs_of_nonneg ν.2.le, abs_of_nonneg σ.2.le]
  rw [hnorm] at h₂
  exact ⟨h₁.trans_eq (by dsimp only [E]; ring), h₂.trans_eq (by dsimp only [E]; ring)⟩

end SpontaneousStochasticity.LocalBlock
