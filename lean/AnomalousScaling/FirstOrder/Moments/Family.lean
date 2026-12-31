module

public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Prelim.Shared.CubeFamily
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Perturb.Weighted

/-!
# The change of the comparator of the error of one cube

Lemma `l.pre.perturb`(a) for the family of the triadic subcubes of a cube
(`AnomalousScaling.FirstOrder.foFamily_isWeighted`), as used in `sections/13-first-order.tex:244`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- **The change of the comparator** (`13:244`): Lemma `l.pre.perturb`(a) with `H = 0`. -/
theorem foHomogErrorS_comparator_le [NeZero d] {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube x l) a) {s σ σ' ϑ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    (hσ' : 0 < σ') (hϑ : |σ' / σ - 1| ≤ ϑ) (hϑ' : ϑ ≤ 1 / 4) :
    homogErrorS s 1 x l a σ' ≤ Real.sqrt 5 * homogErrorS s 1 x l a σ + 2 * ϑ := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have ha' : IsUniformlyElliptic (rotCube 1 x l) a := by rwa [compare_rotCube_one]
  have hsub : ∀ k, ∀ Q ∈ subcubeFamily (1 : Mat d) x l k, Q ⊆ cube x l := by
    intro k Q hQ
    unfold subcubeFamily at hQ
    split_ifs at hQ with hk
    · obtain ⟨z, hz, rfl⟩ := hQ
      rw [← compare_rotCube_one x l]
      exact perturb_subcube_subset 1 x hk hz
    · exact absurd hQ (Set.notMem_empty _)
  have h0 : matTranspose (0 : Mat d) = -0 := by
    rw [neg_zero]
    exact Matrix.transpose_zero
  have h := familyError_add_constant_skew ha (foFamily_isWeighted hs x l) hsub h0 hσ hσ' hϑ hϑ'
  have hz : matrixOperatorNorm (0 : Mat d) = 0 := by simp [matrixOperatorNorm]
  have hb : (fun y ↦ a y + (0 : Mat d)) = a := funext fun y ↦ add_zero _
  rw [(foScaleWeight_hasSum hs l).tsum_eq, hz, hb, ← homogErrorS_eq_familyError h1 ha' hs hσ,
    ← homogErrorS_eq_familyError h1 ha' hs hσ'] at h
  simpa only [mul_zero, add_zero, mul_one, Real.sqrt_one, one_mul, zero_add] using h

end AnomalousScaling.FirstOrder
