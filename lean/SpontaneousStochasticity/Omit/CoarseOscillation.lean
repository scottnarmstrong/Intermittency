module

public import SpontaneousStochasticity.Omit.ForcedMoment
public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Blocksetup.Gauges
import SpontaneousStochasticity.Blocksetup.BlockHarmonic

/-! # The common coarse Poincaré estimate on the padded moving tiles -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section4.Support Interfaces.Blocksetup Interfaces.Energy Blocksetup
open scoped ENNReal

/-- The on-tile oscillation bound uses the normalized inverse ellipticity
of the signed coefficient itself, at the padded tile scale. -/
theorem exists_omission_coarse_oscillation (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (ℓ : ℤ) (z : Vec d) (ν σ : {v : ℝ // 0 < v})
        (k : C(Vec d, Mat d)) (hskew : ∀ x, (k x).transpose = -k x) (adjoint : Bool),
      let Q := openCube z ((3 : ℝ) ^ ℓ)
      let A := fun x => Interfaces.Compare.comparisonOrient adjoint (ν.1 • (1 : Mat d) + k x)
      ∀ u : H1Function Q, IsDivFormWeakSolutionOn A Q u 0 →
      let L := blockInverseEllipticity ℓ σ (blockCenteredCoeffFamily ν z k hskew adjoint)
      let D := blockNormalizedEnergy ν σ Q u.grad
      (3 : ℝ) ^ (-ℓ) * normalizedL2On Q (fun x => u.toFun x - volumeAverage Q u.toFun) ≤
        C * Real.sqrt L * D := by
  obtain ⟨C, hC, HC⟩ := Blocksetup.exists_blocksetup_coarse_oscillation d
  refine ⟨C, hC, ?_⟩
  intro ℓ z ν σ k hskew adjoint Q A u hu L D
  cases adjoint
  · exact HC ℓ z ν σ k hskew u hu
  · let kt : C(Vec d, Mat d) := ⟨fun x => (k x).transpose, k.continuous.matrix_transpose⟩
    have hkt (x : Vec d) : (kt x).transpose = -kt x := by
      change (k x).transpose.transpose = -(k x).transpose
      rw [Matrix.transpose_transpose, hskew, neg_neg]
    have he (x : Vec d) : A x = ν.1 • (1 : Mat d) + kt x := by
      change (ν.1 • (1 : Mat d) + k x).transpose = ν.1 • (1 : Mat d) + (k x).transpose
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
    rw [show A = _ from funext he] at hu
    exact HC ℓ z ν σ kt hkt u hu

end SpontaneousStochasticity.Omit
