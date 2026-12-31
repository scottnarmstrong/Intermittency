module

public import AZCondensed.Local.OneCube.Partition
public import AZCondensed.Prelim.Fractional.Norms
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
import AZCondensed.Local.OneCube.PartitionComparison
import AZCondensed.Maximal.Elementary.Maximum
import AZCondensed.Model.Basic.Domains
import AZCondensed.Maximal.Elementary2.AffineInputs
import AZCondensed.Prelim.DeGiorgi.AtomPartition
import AZCondensed.Prelim.Necas3.Pairing
import AZCondensed.Prelim.Necas3.DualOsc
import AZCondensed.Prelim.Necas32.DescendantError

/-! The partition comparison used by the startup iteration. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Assembly

theorem startup_forced_partition_comparison (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
    ∀ a : CoeffField d,
    (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
    (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
    ∀ (u v : H1Function (cube y n)) (g g' : VectorL2 (cube y n)) (c : ℤ) (hc : c ≤ n),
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
          vectorNormalizedL2On (cube y n) (fun x ↦ g x - g' x)) := by
  let Q (z : Vec d) (n : ℤ) : Book.Ch02.Domain d :=
    ⟨cube z n, Maximal.affine_cube_domain z n, (Model.cube_isDomain z n).2.2⟩
  exact forced_partition_comparison_of_inputs
    (fun z n ↦ Maximal.affine_flux_response_bound (Q z n))
    Maximal.affine_homogenization_error_hasSum
    (Necas.exists_abs_poisson_pairing_le d)
    (fun z n a ha ν σ hν hσ hs I _ P hgeom hdisj hcover ↦
      (Prelim.homogenizationAtom_partition_le z n a ha ν σ hν hσ hs I P hgeom hdisj hcover).1)
    homogenizationError_subcube_bounds
    (Necas.exists_poisson_l2_le_besov d)

end AZCondensed.Assembly
