module

public import SpontaneousStochasticity.Diffstat.Gradients
public import SpontaneousStochasticity.Grad.AffineRealization
import SpontaneousStochasticity.Grad.SkewCoefficientLaw
import SpontaneousStochasticity.Tiling.CubeCoordinates
import Algsuperdiff.Section3.Cutoff.CoefficientFamily
import Algsuperdiff.Section4.Provider.ExcessDecay.CaccioppoliInteriorGeometry

/-! # Restricting the stationary harmonic realization to the omission boxes -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open MeasureTheory Grad Diffstat

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem omission_openCubeSet_subset_exhaustion (Q : Homogenization.TriadicCube d) :
    ∃ M : ℕ+, openCubeSet Q ⊆ triadicCube d M := by
  obtain ⟨n, hn⟩ := Algsuperdiff.Section3.Cutoff.exists_nat_openOriginCube_of_isCompact
    ((isBounded_openCubeSet Q).isCompact_closure)
  let M : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  refine ⟨M, ?_⟩
  rw [← Tiling.tiling_cubeDomain_origin_eq_triadicCube d M, cubeDomain_coe]
  refine subset_closure.trans (hn.trans ?_)
  apply Algsuperdiff.Section4.Provider.ExcessDecay.openCubeSet_originCube_subset_of_le
  change (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ)
  omega

/-- On one probability-one event, every triadic subbox admits the restriction
of the same global stationary potential, with the original coefficient.
The applied skew may be the neutral, base, or transposed skew. -/
theorem ae_omission_stationary_gradient_on_boxes (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v}) (e : Vec d) :
    let F := stationaryCorrection hP hκ ν e
    ∀ᵐ ω ∂P.toMeasure, ∃ u : Vec d → ℝ, ∀ Q : Homogenization.TriadicCube d,
      ∃ v : H1Function (openCubeSet Q), v.toFun = u ∧
        v.grad = (fun x => e + (shellRealization F ω x).toVec) ∧
        IsAHarmonicGradient (fun x => ν.1 • (1 : Mat d) + κ ω x) (openCubeSet Q) v.grad := by
  intro F
  filter_upwards [ae_stationary_gradient_harmonic hP hκ ν.1 e F
    (stationaryCorrection_spec hP hκ ν e)] with ω hω
  obtain ⟨u, hu⟩ := hω
  refine ⟨u, fun Q => ?_⟩
  obtain ⟨M, hQM⟩ := omission_openCubeSet_subset_exhaustion Q
  let U : Set (Vec d) := triadicCube d M
  have hU : IsOpen U := by
    change IsOpen (triadicCube d M : Set (Vec d))
    rw [← Tiling.tiling_cubeDomain_origin_eq_triadicCube d M, cubeDomain_coe]
    exact isOpen_openCubeSet _
  let g := fun x => e + (shellRealization F ω x).toVec
  have h := hu M
  let v : H1Function U := ⟨u, g, h.1, h.2.1, h.2.2.1⟩
  let V := openCubeSet Q
  let : IsFiniteMeasure (volumeMeasureOn V) :=
    (isOpenBoundedConvexDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  let w := v.restrict (isOpen_openCubeSet Q) hQM
  refine ⟨w, rfl, rfl, ?_⟩
  let k : C(Vec d, Mat d) := ⟨κ ω, hκ.2.1 ω⟩
  obtain ⟨lam, upper, _, _, hEll⟩ :=
    skewRegCoeff_locallyUniformlyElliptic ν.1 ν.2 k (hκ.2.2.1 ω) Q
  exact h.2.2.2.restrict_of_isOpen_of_memVectorL2 hU (isOpen_openCubeSet Q) hQM
    (hEll.memVectorL2_matVecMul w.grad_memVectorL2)

end SpontaneousStochasticity.Omit
