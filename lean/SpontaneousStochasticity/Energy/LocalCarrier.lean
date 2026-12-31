module

public import SpontaneousStochasticity.Fixed.StationaryRealization
public import SpontaneousStochasticity.Interfaces.Energy
public import SpontaneousStochasticity.Interfaces.Compare
public import SpontaneousStochasticity.Grad.BoundedSolve
import SpontaneousStochasticity.Fixed.PhysicalCarrier

/-! # A common physical carrier for the signed block equations -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open Interfaces.Energy Interfaces.Compare Blocks Grad
open scoped Matrix.Norms.Elementwise

/-- The two orientations of a stationary block field have local H¹
representatives on every cube, with one common event for each pair of
stationary gradients and values inherited from global potentials. -/
theorem block_signed_potentials {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (e : Vec d) (F : Bool → ShellGradientL2 P)
    (hF : ∀ adjoint, IsShellStationaryGradient P
      (fun ω => comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ ω 0)) e (F adjoint)) :
    ∀ᵐ ω ∂P.toMeasure, ∀ adjoint : Bool, ∃ u : Vec d → ℝ,
      ∀ (z : Vec d) (j : ℤ),
      let Q := openCube z ((3 : ℝ) ^ j)
      ∃ w : H1Function Q, w.toFun = u ∧ w.grad = blockGradientRealization e (F adjoint) ω ∧
        IsDivFormWeakSolutionOn (fun x => comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ ω x)) Q w 0 := by
  rw [Filter.eventually_all]
  intro adjoint
  let κs (ω : ShellSequence d) (x : Vec d) := if adjoint then -κ ω x else κ ω x
  have hκs : IsStationarySkewField P κs ρ := by
    cases adjoint
    · exact hκ
    · exact stationarySkewField_neg hκ
  have he (ω : ShellSequence d) (x : Vec d) :
      comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ ω x) = ν.1 • (1 : Mat d) + κs ω x := by
    cases adjoint
    · rfl
    · change (ν.1 • (1 : Mat d) + κ ω x).transpose = ν.1 • (1 : Mat d) + -κ ω x
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hκ.2.2.1]
  have hF' : IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κs ω 0) e (F adjoint) := by
    simpa only [he] using hF adjoint
  filter_upwards [Fixed.ae_fixed_stationary_harmonic_sublinear hP hκs ν.1 e (F adjoint) hF']
    with ω hω
  obtain ⟨u, hu, _, _⟩ := hω
  refine ⟨u, fun z j => ?_⟩
  obtain ⟨L, _, hL⟩ := Fixed.exists_fixed_skew_elliptic_on_openCube ν (κs ω)
    (hκs.2.1 ω) (hκs.2.2.1 ω) z j
  simpa only [he] using hu z j hL

end SpontaneousStochasticity.Energy
