module

public import AZCondensed.Local.OneCube.Partition
public import AZCondensed.Frozen.Defs.solutionGrad
public import AZCondensed.Model.Basic.Domains
public import AZCondensed.Prelim.Fractional.Norms
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import AZCondensed.Local.OneCube.Comparison
import AZCondensed.Maximal.Elementary.Maximum
import AZCondensed.Maximal.Elementary2.AffineInputs
import AZCondensed.Prelim.DeGiorgi.AtomPartition
import AZCondensed.Prelim.Necas3.Pairing
import AZCondensed.Prelim.Necas3.DualOsc
import AZCondensed.Prelim.Necas32.DescendantError

/-! Caccioppoli, harmonic replacement, affine cell energy and partition comparison on one cube. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed

/-- Lemma 3.6. A single dimensional constant controls the Caccioppoli and both Laplace comparison
estimates. The affine cell-energy estimate has an explicit coefficient. -/
theorem comparison_on_one_cube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
    ∀ a : CoeffField d,
    (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
    (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
    (∀ (w : H1Function (cube y n)) (g : VectorL2 (cube y n)),
      Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
      IsDivFormWeakSolutionOn a (cube y n) w g →
      Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y (n - 2)) w.grad ≤
        C * (1 + homogenizationError y n (1 / 16) a σ) ^ 4 *
          (oscillationScaled n (cube y n) w.toFun +
            (3 : ℝ) ^ ((n : ℝ) / 4) / σ * (Prelim.fracSeminorm (1 / 4) (cube y n) g).toReal)) ∧
    (∀ (u v : H1Function (cube y n)),
      IsDivFormWeakSolutionOn a (cube y n) u 0 →
      IsWeaklyHarmonicOn (cube y n) v →
      HasZeroTraceDifferenceOn (cube y n) u v →
      (3 : ℝ) ^ (-n) * normalizedL2On (cube y n) (fun x ↦ u x - v x) ≤
        C * homogenizationError y n (1 / 16) a σ *
          Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n) u.grad) ∧
    (∀ ξ : Vec d,
      ∃ ha : IsUniformlyElliptic (cube y n) a,
      Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n)
        (solutionGrad (cube y n) ⟨(Model.cube_isDomain y n).1, (Model.cube_isDomain y n).2.1⟩ a ha ξ 0) ≤
        (1 + Real.sqrt (2 * homogenizationAtom (cube y n) a σ)) * Book.Ch02.vecNorm ξ) ∧
    (∀ (u v : H1Function (cube y n)) (g g' : VectorL2 (cube y n)) (c : ℤ) (hc : c ≤ n),
      Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
      IsDivFormWeakSolutionOn a (cube y n) u g →
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube y n) v g' →
      HasZeroTraceDifferenceOn (cube y n) u v →
      let B := partitionErrorMax y n c hc a σ
      (3 : ℝ) ^ (-n) * normalizedL2On (cube y n) (fun x ↦ u x - v x) ≤
        C * homogenizationError y n (1 / 16) a σ *
          Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n) u.grad +
        C * σ⁻¹ * (B * (1 + B) *
          (Prelim.fracFullNorm c (cube y n) (fun x ↦ g x - volumeAverageVec (cube y n) g)).toReal +
          vectorNormalizedL2On (cube y n) (fun x ↦ g x - g' x))) := by
  let Q (z : Vec d) (n : ℤ) : Book.Ch02.Domain d :=
    ⟨cube z n, Maximal.affine_cube_domain z n, (Model.cube_isDomain z n).2.2⟩
  exact comparison_on_one_cube_of_inputs d
    (fun z n ↦ Maximal.affine_flux_response_bound (Q z n))
    Maximal.affine_homogenization_error_hasSum
    (Necas.exists_abs_poisson_pairing_le d)
    (fun z n a ha ν σ hν hσ hsym I _ P hgeom hdisj hcover ↦
      (Prelim.homogenizationAtom_partition_le z n a ha ν σ hν hσ hsym I P hgeom hdisj hcover).1)
    homogenizationError_subcube_bounds
    (Necas.exists_poisson_l2_le_besov d)

end AZCondensed
