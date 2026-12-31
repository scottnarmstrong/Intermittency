module

public import MatrixChaos.Composition.NvNoise.Smooth
import MatrixChaos.Common.Isonormal.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Module.Span

/-! # Gaussian realization of a family of profiles

A family of profiles `G a u x` in a complete real inner product space, with the Hölder bound and
the segment identity of `exists_smooth_time_version`, is realized by a centred Gaussian family
`Z a u x` with covariance `⟪G a u x, G b v y⟫`, continuous in `u`, smooth in `x`, with
`∂_j (Z a) = Z (next j a)`. The isonormal process lives on the closed span of the profiles, which is
separable by the Hölder continuity.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff

namespace MatrixChaos.NvNoise

variable {d : ℕ} {ι : Type*} [Countable ι] {L : Type} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] [CompleteSpace L]

omit [CompleteSpace L] in
theorem isSeparable_closure_span_profiles {G : ι → ℝ≥0 → EuclideanSpace ℝ (Fin d) → L}
    (hG : ∀ a, ∀ Λ : ℝ≥0, ∃ C : ℝ≥0, ∀ u u' x x', u ≤ Λ → u' ≤ Λ → ‖x‖ ≤ Λ → ‖x'‖ ≤ Λ →
      ‖G a u x - G a u' x'‖ ^ 2 ≤ C * (|(u : ℝ) - u'| + ‖x - x'‖)) :
    IsSeparable (closure (Submodule.span ℝ
      (Set.range fun p : ι × ℝ≥0 × EuclideanSpace ℝ (Fin d) => G p.1 p.2.1 p.2.2) : Set L)) := by
  have : (Set.range fun p : ι × ℝ≥0 × EuclideanSpace ℝ (Fin d) => G p.1 p.2.1 p.2.2) =
      ⋃ a, Set.range fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => G a q.1 q.2 := by
    ext z; simp
  rw [this]
  exact (IsSeparable.span (IsSeparable.iUnion fun a =>
    isSeparable_range (continuous_of_holder (hG a)))).closure

omit [Countable ι] in
theorem segment_submodule (next : Fin d → ι → ι) {K : Submodule ℝ L} (hK : IsClosed (K : Set L))
    {G : ι → ℝ≥0 → EuclideanSpace ℝ (Fin d) → L} {G' : ι → ℝ≥0 → EuclideanSpace ℝ (Fin d) → K}
    (hGG : ∀ a u x, (G' a u x : L) = G a u x)
    (hc : ∀ a (u : ℝ≥0), Continuous fun x => G' a u x)
    (hseg : ∀ a u x v, G a u (x + v) - G a u x =
      ∫ t in (0 : ℝ)..1, ∑ j, v j • G (next j a) u (x + t • v)) (a : ι) (u : ℝ≥0)
    (x v : EuclideanSpace ℝ (Fin d)) :
    G' a u (x + v) - G' a u x = ∫ t in (0 : ℝ)..1, ∑ j, v j • G' (next j a) u (x + t • v) := by
  have hl : Continuous fun t : ℝ => x + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hj (j : Fin d) : Continuous fun t : ℝ => v j • G' (next j a) u (x + t • v) :=
    ((hc (next j a) u).comp hl).const_smul (v j)
  have hi : IntervalIntegrable (fun t : ℝ => ∑ j, v j • G' (next j a) u (x + t • v)) volume 0 1 :=
    (continuous_finsetSum _ fun j _ => hj j).intervalIntegrable 0 1
  have := hK.completeSpace_coe
  refine Subtype.ext ?_
  have h := K.subtypeL.intervalIntegral_comp_comm hi
  simp only [Submodule.subtypeL_apply, map_sum, map_smul, hGG] at h
  rw [Submodule.coe_sub, hGG, hGG, hseg]
  exact h

/-- Gaussian realization of a family of profiles with the Hölder bound and the segment identity. -/
theorem exists_gaussian_profiles (next : Fin d → ι → ι)
    {G : ι → ℝ≥0 → EuclideanSpace ℝ (Fin d) → L}
    (hG : ∀ a, ∀ Λ : ℝ≥0, ∃ C : ℝ≥0, ∀ u u' x x', u ≤ Λ → u' ≤ Λ → ‖x‖ ≤ Λ → ‖x'‖ ≤ Λ →
      ‖G a u x - G a u' x'‖ ^ 2 ≤ C * (|(u : ℝ) - u'| + ‖x - x'‖))
    (hseg : ∀ a u x v, G a u (x + v) - G a u x =
      ∫ t in (0 : ℝ)..1, ∑ j, v j • G (next j a) u (x + t • v)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Z : ι → ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ), IsProbabilityMeasure P ∧
      (∀ a u x, Measurable (Z a u x)) ∧
      IsGaussianProcess (fun p : ι × ℝ≥0 × EuclideanSpace ℝ (Fin d) => Z p.1 p.2.1 p.2.2) P ∧
      (∀ a u x, ∫ w, Z a u x w ∂P = 0) ∧
      (∀ a u x b v y, ∫ w, Z a u x w * Z b v y w ∂P = ⟪G a u x, G b v y⟫_ℝ) ∧
      (∀ a w x, Continuous fun u => Z a u x w) ∧
      (∀ a u w, ContDiff ℝ ∞ fun x => Z a u x w) ∧
      ∀ a u w x j, fderiv ℝ (fun y => Z a u y w) x (EuclideanSpace.single j 1) =
        Z (next j a) u x w := by
  let K : Submodule ℝ L := (Submodule.span ℝ
    (Set.range fun p : ι × ℝ≥0 × EuclideanSpace ℝ (Fin d) => G p.1 p.2.1 p.2.2)).topologicalClosure
  have hK : ∀ a u x, G a u x ∈ K := fun a u x =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(a, u, x), rfl⟩)
  have hKc : IsClosed (K : Set L) := Submodule.isClosed_topologicalClosure _
  have := hKc.completeSpace_coe
  have : SeparableSpace K := (isSeparable_closure_span_profiles hG).separableSpace
  obtain ⟨Ω, m, P, W, hP, hm, hW, hmean, hcov, hlin⟩ := exists_isonormal K
  let G' (a : ι) (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : K := ⟨G a u x, hK a u x⟩
  have hGG (a : ι) (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : (G' a u x : L) = G a u x := rfl
  have hc (a : ι) : Continuous fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => G' a q.1 q.2 :=
    (continuous_of_holder (hG a)).subtype_mk _
  have hG' (a : ι) (Λ : ℝ≥0) : ∃ C : ℝ≥0, ∀ u u' x x', u ≤ Λ → u' ≤ Λ → ‖x‖ ≤ Λ → ‖x'‖ ≤ Λ →
      ‖G' a u x - G' a u' x'‖ ^ 2 ≤ C * (|(u : ℝ) - u'| + ‖x - x'‖) := hG a Λ
  obtain ⟨Z, hZm, hZ, hZu, hZx, hZd⟩ := exists_smooth_time_version (P := P) (W := W) hm hW hmean
    hcov hlin next hG' (segment_submodule next hKc hGG
      (fun a u => (hc a).comp (continuous_const.prodMk continuous_id)) hseg)
  refine ⟨Ω, m, P, Z, hP, hZm, ?_, fun a u x => ?_, fun a u x b v y => ?_, hZu, hZx, hZd⟩
  · refine (hW.comp_right fun p : ι × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      G' p.1 p.2.1 p.2.2).congr fun p => (hZ p.1 p.2.1 p.2.2).symm
  · rw [integral_congr_ae (hZ a u x), hmean]
  · calc ∫ w, Z a u x w * Z b v y w ∂P = ∫ w, W (G' a u x) w * W (G' b v y) w ∂P :=
        integral_congr_ae ((hZ a u x).mul (hZ b v y))
      _ = ⟪G a u x, G b v y⟫_ℝ := hcov _ _

end MatrixChaos.NvNoise
