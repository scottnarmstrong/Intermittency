module

public import IntermittentField.Inviscid.MeasureProps.Pos.Fixed
import IntermittentField.Inviscid.Measure.Test
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Test functions: radii, cutoffs and countable dense families

`ivpos_radius m = 1/2 - 1/(m+3)` exhausts `D = B(0,1/2)`. For each `m` there is a cutoff `ψ_m ∈ C_c^∞(D)`,
`0 ≤ ψ_m ≤ 1`, equal to `1` on `B̄(0, ivpos_radius m)` (`ivpos_cutoff`), and a countable family of test
functions supported in `B̄(0, ivpos_radius m)` which is dense there in the sup norm (`ivpos_family`),
by separability of `C(K, ℝ)`.
-/

public section

open MeasureTheory Homogenization Metric Set Filter Topology Function AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ}

/-- The radii `1/2 - 1/(m+5)`, increasing to `1/2`. -/
@[expose] noncomputable def ivpos_radius (m : ℕ) : ℝ := 1 / 2 - 1 / ((m : ℝ) + 5)

/-- A test function has its support in some `B̄(0, r_m)`. -/
theorem ivpos_exists_radius {χ : Vec d → ℝ} (h : IvposTest χ) :
    ∃ m, tsupport χ ⊆ closedBall (0 : Vec d) (ivpos_radius m) := by
  have hK : IsCompact (tsupport χ) := h.2.1
  obtain ⟨r, hr, hsub⟩ : ∃ r < (1 / 2 : ℝ), tsupport χ ⊆ closedBall (0 : Vec d) r := by
    rcases (tsupport χ).eq_empty_or_nonempty with he | hne
    · exact ⟨0, by norm_num, by simp [he]⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      refine ⟨‖x₀‖, ?_, fun x hx ↦ by simpa using hmax hx⟩
      have := h.2.2 hx₀
      rwa [ivmeasA_cube_zero, mem_ball_zero_iff] at this
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < 1 / 2 - r by linarith)
  refine ⟨m, hsub.trans (closedBall_subset_closedBall ?_)⟩
  unfold ivpos_radius
  have : 1 / ((m : ℝ) + 5) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

/-- The cutoff `ψ_m ∈ C_c^∞(D)`, `0 ≤ ψ_m ≤ 1`, `ψ_m = 1` on `B̄(0, r_m)`. -/
theorem ivpos_cutoff (m : ℕ) : ∃ ψ : Vec d → ℝ, IvposTest ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
    ∀ x ∈ closedBall (0 : Vec d) (ivpos_radius m), ψ x = 1 := by
  obtain ⟨ψ, ⟨h1, h2, h3⟩, h4, h5⟩ := ivmeasA_cutoff (d := d) (δ := 1 / ((m : ℝ) + 5)) (by positivity)
    (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  exact ⟨ψ, ⟨h1, h2, by rwa [ivmeasA_cube_zero]⟩, h4, h5⟩

/-- A countable family of test functions supported in `B̄(0, r_m)`, dense there in the sup norm. -/
theorem ivpos_family (m : ℕ) : ∃ F : Set (Vec d → ℝ), F.Countable ∧
    (∀ f ∈ F, IvposTest f ∧ tsupport f ⊆ closedBall (0 : Vec d) (ivpos_radius m)) ∧
    ∀ χ : Vec d → ℝ, IvposTest χ → tsupport χ ⊆ closedBall (0 : Vec d) (ivpos_radius m) →
      ∀ ε > 0, ∃ f ∈ F, ∀ x, |χ x - f x| ≤ ε := by
  set K : Set (Vec d) := closedBall 0 (ivpos_radius m)
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let S := {χ : Vec d → ℝ // IvposTest χ ∧ tsupport χ ⊆ K}
  have : Nonempty S := ⟨⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, by simp⟩⟩
  let R : S → C(K, ℝ) := fun s ↦ ContinuousMap.restrict K ⟨s.1, s.2.1.1.continuous⟩
  obtain ⟨t, htT, htc, hcl⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    (Set.range R)).exists_countable_dense_subset
  choose! sel hsel using fun g (hg : g ∈ t) ↦ htT hg
  refine ⟨(fun g ↦ (sel g).1) '' t, htc.image _, ?_, fun χ hχ hK ε hε ↦ ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact (sel g).2
  · obtain ⟨g', hg', hd⟩ := Metric.mem_closure_iff.1 (hcl ⟨⟨χ, hχ, hK⟩, rfl⟩) ε hε
    refine ⟨_, ⟨g', hg', rfl⟩, fun x ↦ ?_⟩
    by_cases hx : x ∈ K
    · have h2 := (ContinuousMap.dist_apply_le_dist (f := R ⟨χ, hχ, hK⟩) (g := g') ⟨x, hx⟩).trans_lt hd
      rw [← hsel g' hg', Real.dist_eq] at h2
      exact h2.le
    · show |χ x - (sel g').1 x| ≤ ε
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hK h)),
        image_eq_zero_of_notMem_tsupport (fun h ↦ hx ((sel g').2.2 h))]
      simpa using hε.le

end IntermittentField
