module

public import MatrixChaos.Separable.Radon2.Positive
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact

/-! # Countable detection of local variation

On a compact support the unit tests have a countable dense family in the smooth topology.
-/

public section

open Set TopologicalSpace Topology
open scoped BoundedContinuousFunction

namespace MatrixChaos.Separable

variable {d : ℕ}

private abbrev RadonSupported (K : Compacts (EuclideanSpace ℝ (Fin d))) :=
  ContDiffMapSupportedIn (EuclideanSpace ℝ (Fin d)) ℝ ⊤ K

private theorem radon_supported_induced (K : Compacts (EuclideanSpace ℝ (Fin d))) (i : ℕ) :
    let D := (EuclideanSpace ℝ (Fin d)) [×i]→L[ℝ] ℝ
  let : NormedAddCommGroup D := inferInstanceAs
    (NormedAddCommGroup ((EuclideanSpace ℝ (Fin d)) [×i]→L[ℝ] ℝ))
    let R : RadonSupported K → C(K, D) := fun f =>
      (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i f).toContinuousMap.restrict K
    induced (ContDiffMapSupportedIn.structureMapLM ℝ ⊤ i :
      RadonSupported K → (EuclideanSpace ℝ (Fin d) →ᵇ D)) inferInstance = induced R inferInstance := by
  dsimp only
  let D := (EuclideanSpace ℝ (Fin d)) [×i]→L[ℝ] ℝ
  let : NormedAddCommGroup D := inferInstanceAs
    (NormedAddCommGroup ((EuclideanSpace ℝ (Fin d)) [×i]→L[ℝ] ℝ))
  let : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact
  let S : RadonSupported K → (EuclideanSpace ℝ (Fin d) →ᵇ D) :=
    ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i
  let A : Set (EuclideanSpace ℝ (Fin d) →ᵇ D) := {f | ∀ x ∉ (K : Set _), f x = 0}
  let T (f : A) : C(K, D) := f.val.toContinuousMap.restrict K
  have hT : Isometry T := by
    apply Isometry.of_dist_eq
    intro f g
    change dist (T f) (T g) = dist f.val g.val
    rw [show dist (T f) (T g) = ‖T f - T g‖ from dist_eq_norm _ _,
      show dist f.val g.val = ‖f.val - g.val‖ from dist_eq_norm _ _]
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x =>
        BoundedContinuousFunction.norm_coe_le_norm (f.val - g.val) x
    · refine (BoundedContinuousFunction.norm_le (norm_nonneg (T f - T g))).2 fun x => ?_
      by_cases hx : x ∈ (K : Set _)
      · exact ContinuousMap.norm_coe_le_norm (T f - T g) ⟨x, hx⟩
      · change ‖f.val x - g.val x‖ ≤ _
        rw [f.prop x hx, g.prop x hx, sub_zero, norm_zero]
        exact norm_nonneg _
  let S' (f : RadonSupported K) : A := ⟨S f, fun x hx => by
    change ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i f x = 0
    rw [ContDiffMapSupportedIn.structureMapCLM_top_apply]
    exact f.iteratedFDeriv_zero_on_compl (i := i) hx⟩
  change induced (Subtype.val ∘ S') _ = induced (T ∘ S') _
  rw [← induced_compose, ← induced_compose]
  exact congrArg (induced S') hT.isUniformInducing.isInducing.eq_induced

/-- Countably many unit tests give the same supremum for every continuous pairing. -/
theorem exists_countable_radonUnitTests (K : Compacts (EuclideanSpace ℝ (Fin d))) :
    ∃ B : Set (radonUnitTests (K : Set (EuclideanSpace ℝ (Fin d)))), B.Countable ∧
      ∀ L : (Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ,
        Continuous L →
        (⨆ Ψ : radonUnitTests (K : Set (EuclideanSpace ℝ (Fin d))), ‖L Ψ.val‖ₑ) =
          ⨆ Ψ : B, ‖L Ψ.val.val‖ₑ := by
  classical
  let : SecondCountableTopology (RadonSupported K) := by
    let (i : ℕ) : FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin d)) [×i]→L[ℝ] ℝ) :=
      FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
        ContinuousMultilinearMap.toMultilinearMap_injective
    let R (i : ℕ) (f : RadonSupported K) :
        C(K, (EuclideanSpace ℝ (Fin d)) [×i]→L[ℝ] ℝ) :=
      (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i f).toContinuousMap.restrict K
    have hTopo : (inferInstance : TopologicalSpace (RadonSupported K)) =
        ⨅ i, induced (R i) inferInstance := iInf_congr (radon_supported_induced K)
    have hsc : @SecondCountableTopology (RadonSupported K) (⨅ i, induced (R i) inferInstance) :=
      secondCountableTopology_iInf (fun i => secondCountableTopology_induced _ _ (R i))
    rwa [← hTopo] at hsc
  let lift (f : Fin d → Fin d → RadonSupported K) : Fin d → Fin d →
      TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ := fun i j => TestFunction.ofSupportedIn (subset_univ _) (f i j)
  let U : Set (Fin d → Fin d → RadonSupported K) :=
    {f | ∀ x, frobNorm (testMatrix (lift f) x) ≤ 1}
  let toTest (f : U) : radonUnitTests (K : Set _) :=
    ⟨lift f.val, fun i j => (f.val i j).tsupport_subset, f.property⟩
  have hsurj : Function.Surjective toTest := by
    intro Φ
    exact ⟨⟨fun i j => ⟨Φ.val i j, (Φ.val i j).contDiff, fun _ hx =>
      image_eq_zero_of_notMem_tsupport (fun hy => hx (Φ.prop.1 i j hy))⟩, Φ.prop.2⟩, rfl⟩
  have hc : Continuous (fun f : U => (toTest f).val) :=
    continuous_pi fun i => continuous_pi fun j =>
      (TestFunction.continuous_ofSupportedIn (subset_univ _)).comp
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
  obtain ⟨A, hA, hAd⟩ := exists_countable_dense U
  refine ⟨toTest '' A, hA.image _, fun L hL => le_antisymm ?_ ?_⟩
  · let V := ⨆ Ψ : toTest '' A, ‖L Ψ.val.val‖ₑ
    have hclosed : IsClosed {f : U | ‖L (toTest f).val‖ₑ ≤ V} :=
      isClosed_le (hL.comp hc).enorm continuous_const
    have hsub : A ⊆ {f : U | ‖L (toTest f).val‖ₑ ≤ V} :=
      fun f hf => le_iSup (fun b : toTest '' A => ‖L b.val.val‖ₑ) ⟨toTest f, mem_image_of_mem _ hf⟩
    refine iSup_le fun Φ => ?_
    obtain ⟨f, rfl⟩ := hsurj Φ
    exact closure_minimal hsub hclosed (hAd f)
  · exact iSup_le fun Φ => le_iSup_of_le Φ.val le_rfl

end MatrixChaos.Separable
