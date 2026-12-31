module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.cube
public import AZCondensed.Frozen.Defs.coeffField
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
public import AZCondensed.Frozen.Defs.homogenizationAtom
public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
public import Homogenization.Sobolev.Foundations.AxisCube
public import Mathlib.LinearAlgebra.UnitaryGroup
import AZCondensed.Homogenization.Inputs.Diffusivity
import AZCondensed.Local.Iteration.Assembly
import AZCondensed.Local.Localized.Regularity
import AZCondensed.Local.OneCube.Caccioppoli
import AZCondensed.Local.OneCube.PartitionComparison
import AZCondensed.Local.OneCube.RotatedChain
import AZCondensed.Maximal.Elementary2.AffineInputs
import AZCondensed.Model.Basic.Domains
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.Necas3.DualOsc
import AZCondensed.Prelim.Necas32.DescendantError

/-! # Localized regularity from countable atom subadditivity -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Assembly

/-- Proposition 5.1, with the partition premise of `forced_partition_comparison_of_inputs` (equation
(3.5)). -/
theorem localized_regularity_of_inputs
    (e_atom_partition : ∀ (d : ℕ) [NeZero d], ∀ (z : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z n) a → ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (I : Type) [Countable I] (P : I → Set (Vec d)),
        (∀ i, ∃ (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (r : ℝ),
          0 < r ∧ P i = matVecMul R.1 '' axisCube x r) →
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) →
        (⋃ i, P i) =ᵐ[volume] cube z n →
        homogenizationAtom (cube z n) a σ ≤ ∑' i,
          (volume (P i)).toReal / (volume (cube z n)).toReal * homogenizationAtom (P i) a σ)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (K : ℤ),
    let W := cube z (K + 1)
    ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
      Measurable D ∧
      (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ)) ∂M.P.toMeasure.completion) ≤ 2 ∧
      ∀ᵐ ω ∂M.P.toMeasure.completion,
        1 ≤ D ω ∧
        ∀ L : ℤ, K ≤ L →
        ∀ (u : H1Function W) (g : VectorL2 W),
          IsNormalizedPair M (K + 1) W (coeffField M.nu L ω) u g →
          let uCont := shrinkingAverageLimit u.toFun
          ContinuousOn uCont W ∧ uCont =ᵐ[volume.restrict W] u.toFun ∧
          ∀ x ∈ cube z K, ∀ y ∈ cube z K, ∀ i : ℤ, i ≤ K →
            oscillationScaled i (cube x i) u.toFun ≤
              C * (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) * D ω ∧
            (‖x - y‖ ≤ (3 : ℝ) ^ i →
              (3 : ℝ) ^ (-(i : ℝ) / 2) * |uCont x - uCont y| ≤
                C * ‖x - y‖ ^ (1 / 2 : ℝ) *
                  (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) * D ω) := by
  refine AZCondensed.localized_regularity_of_inputs sigmaBar_approximation
    sizeDelta_le_of_cube_subset ?_ d hd cstar hcstar
  intro dimension _
  refine oscillation_iteration_le_of_inputs dimension
    (forced_caccioppoli_on_cube dimension) homogenizationError_subcube_bounds ?_
    (nested_rotCube_oscillation_excess_le dimension)
  refine forced_partition_comparison_of_inputs (d := dimension) ?_
    Maximal.affine_homogenization_error_hasSum (Necas.exists_abs_poisson_pairing_le dimension)
    (e_atom_partition dimension) homogenizationError_subcube_bounds
    (Necas.exists_poisson_l2_le_besov dimension)
  intro z n a ha ν σ hν hσ hsym b hb f
  let Q : Domain dimension :=
    ⟨cube z n, by rw [Prelim.cube_eq_axisCube]; exact isOpenBoundedConvexDomain_axisCube _ _,
      (Model.cube_isDomain z n).2.2⟩
  exact Maximal.affine_flux_response_bound Q a ha ν σ hν hσ hsym b hb f

end AZCondensed.Assembly
