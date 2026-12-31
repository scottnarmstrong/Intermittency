module

public import MatrixChaos.Common.RandDist.Test
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Countable families determining a continuous functional on a set of matrix tests

For every set `Z` of matrix test functions there is a countable `B ⊆ Z` such that a continuous
functional vanishing on `B` vanishes on `Z` (density in each `𝓓_K`). Adapted from
`MatrixChaos/Common/RandDist/Test.lean` (`exists_countable_sobolev_tests`, whose second
countability lemma is `RandDist.secondCountable_supported`).
-/

public section

open Set TopologicalSpace Topology
open scoped BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

private abbrev Supported (K : Compacts (EuclideanSpace ℝ (Fin d))) :=
  ContDiffMapSupportedIn (EuclideanSpace ℝ (Fin d)) ℝ ⊤ K

/-- A countable subset of `Z` determines every continuous functional on `Z`. -/
theorem exists_countable_tests_determine
    (Z : Set (Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)) :
    ∃ B ⊆ Z, B.Countable ∧
      ∀ L : (Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ,
        Continuous L → (∀ Φ ∈ B, L Φ = 0) → ∀ Φ ∈ Z, L Φ = 0 := by
  classical
  let K n := RandDist.supportBall d n
  let lift n (f : Fin d → Fin d → Supported (K n)) :
      Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
    fun i j => TestFunction.ofSupportedIn (subset_univ _) (f i j)
  have hlift n : Continuous (lift n) :=
    continuous_pi fun i => continuous_pi fun j =>
      TestFunction.continuous_ofSupportedIn (subset_univ _) |>.comp
        ((continuous_apply j).comp (continuous_apply i))
  let U n : Set (Fin d → Fin d → Supported (K n)) := {f | lift n f ∈ Z}
  have hcount n : ∃ A : Set (U n), A.Countable ∧ Dense A := by
    let := RandDist.secondCountable_supported (K n)
    exact exists_countable_dense _
  choose A hA hAd using hcount
  refine ⟨⋃ n, (fun f : U n => lift n f.val) '' A n, ?_, countable_iUnion fun n => (hA n).image _,
    fun L hL h0 Φ hΦ => ?_⟩
  · rintro _ hΦ
    obtain ⟨n, f, _, rfl⟩ := mem_iUnion.mp hΦ
    exact f.property
  · obtain ⟨n, hn⟩ := RandDist.matrix_test_supportBall Φ
    let f : Fin d → Fin d → Supported (K n) := fun i j =>
      ⟨Φ i j, (Φ i j).contDiff, fun _ hx => image_eq_zero_of_notMem_tsupport (fun hy => hx (hn i j hy))⟩
    have hf : lift n f = Φ := rfl
    have hclosed : IsClosed {q : U n | L (lift n q.val) = 0} :=
      isClosed_eq (hL.comp ((hlift n).comp continuous_subtype_val)) continuous_const
    have hsub : A n ⊆ {q : U n | L (lift n q.val) = 0} := fun q hq =>
      h0 _ (mem_iUnion_of_mem n ⟨q, hq, rfl⟩)
    have := closure_minimal hsub hclosed (hAd n (⟨f, by simpa only [U, mem_ofPred_eq, hf] using hΦ⟩ : U n))
    simpa [hf] using this

end MatrixChaos
