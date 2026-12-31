module

public import SpontaneousStochasticity.Interfaces.Compare
public import SpontaneousStochasticity.Diffstat.Gradients
public import SpontaneousStochasticity.Interfaces.Energy
public import Algsuperdiff.Section4.Support.Dirichlet
import SpontaneousStochasticity.Blocksetup.BlockHarmonic

/-! # The common orientation of the retained and base fields -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Diffstat Blocks
open Interfaces.Compare Interfaces.Energy Algsuperdiff.Section4.Support
open scoped Matrix.Norms.Elementwise

/-- Transposition only changes the sign of the retained skew. -/
theorem omission_orientation_eq {d : ℕ} (adjoint : Bool) (ν : ℝ)
    (k : Mat d) (hk : k.transpose = -k) :
    comparisonOrient adjoint (ν • (1 : Mat d) + k) =
      ν • (1 : Mat d) + (if adjoint then -1 else 1 : ℝ) • k := by
  cases adjoint <;> simp [comparisonOrient, Matrix.transpose_add, Matrix.transpose_smul, hk]

/-- Both signs of any stationary skew satisfy the stationary skew
interface with the same range. -/
theorem omission_signed_stationary_skew {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hk : IsStationarySkewField P κ ρ)
    (adjoint : Bool) :
    IsStationarySkewField P (fun ω x => (if adjoint then -1 else 1 : ℝ) • κ ω x) ρ := by
  cases adjoint
  · simpa only [Bool.false_eq_true, ite_false, one_smul] using hk
  · simpa only [ite_true, neg_one_smul] using stationarySkewField_neg hk

/-- For either sign, all translated local H¹ representatives of the
stationary gradient solve the oriented coefficient equation. -/
theorem ae_omission_signed_potential {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hk : IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v}) (e : Vec d) (adjoint : Bool)
    (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P
      (fun ω => comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ ω 0)) e F) :
    ∀ᵐ ω ∂P.toMeasure, ∀ (z : Vec d) (j : ℤ),
      let Q := openCube z ((3 : ℝ) ^ j)
      let A : CoeffField d := fun x => comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ ω x)
      (∃ u : H1Function Q, isBlockPotentialOn e F ω u) ∧
        ∀ u : H1Function Q, isBlockPotentialOn e F ω u → IsDivFormWeakSolutionOn A Q u 0 := by
  let k := fun ω x => (if adjoint then -1 else 1 : ℝ) • κ ω x
  have he (ω : ShellSequence d) (x : Vec d) :
      comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ ω x) = ν.1 • (1 : Mat d) + k ω x :=
    omission_orientation_eq adjoint ν _ (hk.2.2.1 ω x)
  have hF' : IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + k ω 0) e F :=
    (funext fun ω => he ω 0) ▸ hF
  filter_upwards [Blocksetup.blocksetup_ae_harmonic_potential hP (omission_signed_stationary_skew hk adjoint) ν e F hF']
    with ω hω
  intro z j Q A
  refine ⟨(hω z j).1, fun u hu => ?_⟩
  change IsDivFormWeakSolutionOn (fun x => comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ ω x)) Q u 0
  rw [funext (he ω)]
  exact (hω z j).2 u hu

end SpontaneousStochasticity.Omit
