module

public import SpontaneousStochasticity.Interfaces.Energygood
import SpontaneousStochasticity.Compare.Radius
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Basic

/-! # Clipping drops out on the good event and is bounded on its complement -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Interfaces.Compare Interfaces.Energygood
open scoped Matrix.Norms.Frobenius

private theorem energy_frobenius_eq_norm {d : ℕ} (B : Mat d) : matrixFrobeniusNorm B = ‖B‖ := by
  rw [matrixFrobeniusNorm_eq_matNorm]
  exact matNorm_eq_norm B

/-- At the origin, the clipping test of the common good event makes the
signed clipping error exactly zero (sections/06-rate.tex:214 and :225). -/
theorem block_clipping_eq_on_good {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {ψ : ℝ → ℝ}
    (hψ : IsComparisonBump ψ) {η : ℝ} {ω : ShellSequence d}
    (hω : ω ∈ blockGoodEvent P hP ν m h h0 (comparisonRadius hd) η) (adjoint : Bool) :
    let B := Blocks.normalizedUpperBlock P hP ν m h h0
    comparisonOrient adjoint (clippedComparisonSkew hd ψ B ω 0) =
      comparisonOrient adjoint (B ω 0) := by
  intro B
  have hρ : 0 < comparisonRadius hd := Compare.comparisonRadius_pos_of_dimension hd
  have hb : matrixFrobeniusNorm (B ω 0) ≤ comparisonRadius hd / 2 := hω.2.2
  have hsmall : matrixFrobeniusNorm (B ω 0) / comparisonRadius hd ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨div_nonneg (matrixFrobeniusNorm_nonneg _) hρ.le, (div_le_iff₀ hρ).mpr
      (by simpa only [div_eq_mul_inv, one_mul, mul_comm] using hb)⟩
  apply congrArg (comparisonOrient adjoint)
  rw [clippedComparisonSkew, hψ.2.2.1 _ hsmall, one_smul]

/-- Radial clipping contracts the Frobenius size of the error relative to
the unclipped skew matrix, as used in sections/06-rate.tex:228. -/
theorem block_clipping_error_frobenius {d : ℕ} (hd : 2 ≤ d) {ψ : ℝ → ℝ}
    (hψ : IsComparisonBump ψ) (B : ShellSequence d → Vec d → Mat d)
    (ω : ShellSequence d) (x : Vec d) (adjoint : Bool) :
    matrixFrobeniusNorm (comparisonOrient adjoint (B ω x) -
      comparisonOrient adjoint (clippedComparisonSkew hd ψ B ω x)) ≤
      matrixFrobeniusNorm (comparisonOrient adjoint (B ω x)) := by
  let t := matrixFrobeniusNorm (B ω x) / comparisonRadius hd
  have hρ : 0 < comparisonRadius hd := Compare.comparisonRadius_pos_of_dimension hd
  have ht : 0 ≤ t := div_nonneg (matrixFrobeniusNorm_nonneg _) hρ.le
  have hψt := hψ.2.1 t ht
  have he : comparisonOrient adjoint (clippedComparisonSkew hd ψ B ω x) =
      ψ t • comparisonOrient adjoint (B ω x) := by
    cases adjoint
    · rfl
    · exact Matrix.transpose_smul _ _
  rw [he, show comparisonOrient adjoint (B ω x) - ψ t • comparisonOrient adjoint (B ω x) =
    (1 - ψ t) • comparisonOrient adjoint (B ω x) by rw [sub_smul, one_smul],
    energy_frobenius_eq_norm, norm_smul, energy_frobenius_eq_norm,
    Real.norm_of_nonneg (sub_nonneg.mpr hψt.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hψt.1)

end SpontaneousStochasticity.Energy
