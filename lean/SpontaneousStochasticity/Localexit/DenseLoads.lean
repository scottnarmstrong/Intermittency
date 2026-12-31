module

public import Algsuperdiff.Section5.Support.LocalizedFinite
import Algsuperdiff.Section5.Support.ZeroTraceSupNorm
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! # A countable uniformly dense family of normalized loads -/

public section

namespace SpontaneousStochasticity.Localexit

open Homogenization Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support Topology

variable {d : ℕ}

private theorem localexitLoad_uniformContinuous (y : Vec d) {g : Vec d → Vec d}
    (hg : NormalizedForceAt y 0 g) :
    UniformContinuous (fun x : cubeSetAt y 0 => g x.1) := by
  apply Metric.uniformContinuous_iff.mpr
  intro δ hδ
  refine ⟨δ ^ 2, sq_pos_of_pos hδ, ?_⟩
  intro x z hxz
  have hh := hg x.1 x.2 z.1 z.2
  have hscale : Real.rpow 3 (-((0 : ℤ) : ℝ) / 2) = 1 := by
    rw [Int.cast_zero, neg_zero, zero_div]
    exact Real.rpow_zero _
  rw [hscale, one_mul, ← Real.sqrt_eq_rpow] at hh
  change dist (g x.1) (g z.1) < δ
  rw [dist_eq_norm]
  exact hh.trans_lt ((Real.sqrt_lt' hδ).mpr (by rwa [← dist_eq_norm]))

private theorem localexitLoad_extension (y : Vec d) {g : Vec d → Vec d}
    (hg : NormalizedForceAt y 0 g) :
    ∃ G : C(closure (cubeSetAt y 0), Vec d), ∀ x : cubeSetAt y 0,
      G ⟨x.1, subset_closure x.2⟩ = g x.1 := by
  let Q := cubeSetAt y 0
  let Qc : Set (Vec d) := closure Q
  let ι : Q → Qc := Set.inclusion subset_closure
  have hi : IsUniformInducing ι := (isUniformEmbedding_set_inclusion subset_closure).isUniformInducing
  have hiD : DenseRange ι := (denseRange_inclusion_iff subset_closure).mpr Set.Subset.rfl
  have hU := localexitLoad_uniformContinuous y hg
  let G := (hi.isDenseInducing hiD).extend (fun x : Q => g x.1)
  have hc : UniformContinuous G := uniformContinuous_uniformly_extend hi hiD hU
  refine ⟨⟨G, hc.continuous⟩, fun x => ?_⟩
  exact uniformly_extend_of_ind hi hiD hU x

/-- Uniform approximation on the cube by a countable family of half-Hölder
loads in the same seminorm unit ball. -/
theorem localexit_denseNormalizedLoads (y : Vec d) :
    ∃ T : Set {g : Vec d → Vec d // NormalizedForceAt y 0 g}, T.Countable ∧
      ∀ (g : {g : Vec d → Vec d // NormalizedForceAt y 0 g}) (δ : ℝ), 0 < δ →
        ∃ g' ∈ T, ∀ x ∈ cubeSetAt y 0, ‖g.1 x - g'.1 x‖ < δ := by
  classical
  let Q := cubeSetAt y 0
  let I := {g : Vec d → Vec d // NormalizedForceAt y 0 g}
  let : CompactSpace (closure Q) := by
    rw [show Q = cubeSetAt y 0 from rfl, closure_cubeSetAt]
    exact isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  choose G hG using fun g : I => localexitLoad_extension y g.2
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (Set.range G)
  choose f hf using fun t : Set.range G => t.2
  refine ⟨f '' D, hDc.image _, ?_⟩
  intro g δ hδ
  obtain ⟨t, htD, hdist⟩ := Metric.mem_closure_iff.mp
    (hD (⟨G g, Set.mem_range_self g⟩ : Set.range G)) δ hδ
  refine ⟨f t, Set.mem_image_of_mem f htD, fun x hx => ?_⟩
  have hh := ContinuousMap.dist_apply_le_dist (f := G g) (g := G (f t))
    (⟨x, subset_closure hx⟩ : closure Q)
  rw [hG g ⟨x, hx⟩, hG (f t) ⟨x, hx⟩, hf t] at hh
  rw [← dist_eq_norm]
  exact hh.trans_lt (by simpa only [dist_comm, Subtype.dist_eq] using hdist)

end SpontaneousStochasticity.Localexit
