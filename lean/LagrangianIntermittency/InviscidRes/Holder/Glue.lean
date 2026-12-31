module

public import AnomalousScaling.Model.Core.Rotation
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
import LagrangianIntermittency.InviscidRes.HolderLimit.Basic
import SpontaneousStochasticity.Viscous.Data.Freezing
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Snowflaking

/-! # Gluing local Hölder representatives (SS10:514, "These cubes cover `G`")

Deterministic tools for the passage from Hölder representatives on grid cubes to one continuous
representative on a domain:

* `lrhold_grid_cube`: every point of an open `G` lies in a grid cube `y + □_{m-1}`,
  `y = 3^{m-2} n`, with `closure (y + □_m) ⊆ G`;
* `lrhold_glue`: a function with a Hölder representative on each member of a countable open cover
  of `G` has a continuous representative on `G` which is Hölder on every compact subset of `G`.

The step from local to compact is Mathlib's `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`
in the snowflaked metric `|x - y|^α`. -/

public section

open MeasureTheory Filter Set Homogenization Metric Topology SpontaneousStochasticity

namespace LagrangianIntermittency.InviscidRes

variable {d : ℕ}

/-- Every point of an open set `G` lies in a grid cube `y + □_{m-1}`, `y = 3^{m-2} n`, whose
parent `y + □_m` has its closure in `G`. -/
theorem lrhold_grid_cube {G : Set (Vec d)} (hG : IsOpen G) {x : Vec d} (hx : x ∈ G) :
    ∃ (m : ℤ) (n : Fin d → ℤ),
      closure (openCube (fun i ↦ (3 : ℝ) ^ (m - 2) * (n i : ℝ)) ((3 : ℝ) ^ m)) ⊆ G ∧
      x ∈ openCube (fun i ↦ (3 : ℝ) ^ (m - 2) * (n i : ℝ)) ((3 : ℝ) ^ (m - 1)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG x hx
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (1 / 3 : ℝ) < 1 by norm_num)
  set m : ℤ := -(k : ℤ)
  set h : ℝ := (3 : ℝ) ^ (m - 2) with hh
  have hh0 : 0 < h := zpow_pos (by norm_num) _
  have h1 : (3 : ℝ) ^ (m - 1) = 3 * h := by
    rw [hh, show m - 1 = m - 2 + 1 by ring, zpow_add_one₀ (by norm_num), mul_comm]
  have h2 : (3 : ℝ) ^ m = 9 * h := by
    rw [show m = m - 1 + 1 by ring, zpow_add_one₀ (by norm_num), h1]
    ring
  have h9 : 9 * h < ε := by
    rw [← h2]
    simpa [m, zpow_neg, div_pow] using hk
  set n : Fin d → ℤ := fun i ↦ round (x i / h)
  have hn : ∀ i, |x i - h * (n i : ℝ)| ≤ h / 2 := fun i ↦ by
    have e : x i - h * (n i : ℝ) = h * (x i / h - round (x i / h)) := by
      rw [mul_sub, mul_div_cancel₀ _ hh0.ne']
    rw [e, abs_mul, abs_of_pos hh0]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round _) hh0.le).trans_eq (by ring)
  refine ⟨m, n, ?_, ?_⟩
  · have hsub : openCube (fun i ↦ h * (n i : ℝ)) ((3 : ℝ) ^ m) ⊆
        closedBall (fun i ↦ h * (n i : ℝ)) (9 * h / 2) := by
      intro z hz
      refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
      have := hz i (mem_univ i)
      rw [h2, mem_Ioo] at this
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    refine (closure_minimal hsub isClosed_closedBall).trans fun z hz ↦ hball ?_
    have hxy : dist (fun i ↦ h * (n i : ℝ)) x ≤ h / 2 := by
      refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
      rw [dist_comm, Real.dist_eq]
      exact hn i
    exact mem_ball.2 (((dist_triangle _ _ _).trans (add_le_add (mem_closedBall.1 hz) hxy)).trans_lt
      (by linarith))
  · intro i _
    have := abs_le.1 (hn i)
    rw [h1, mem_Ioo]
    exact ⟨by linarith [this.2], by linarith [this.1]⟩

/-- A function with a local `α`-Hölder bound near every point of a compact set `K` is `α`-Hölder
on `K` (Euclidean distance). -/
private theorem lrhold_compact {K : Set (Vec d)} (hK : IsCompact K) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {w : Vec d → ℝ}
    (hloc : ∀ x ∈ K, ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ a ∈ V, ∀ b ∈ V, |w a - w b| ≤ C * Book.Ch02.vecNorm (a - b) ^ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, |w x - w y| ≤ C * Book.Ch02.vecNorm (x - y) ^ α := by
  set E := HilbertVec.continuousLinearEquivVec d
  let e : Vec d → Snowflaking (HilbertVec d) α hα0 hα1 :=
    fun x ↦ Snowflaking.toSnowflaking (E.symm x)
  let p : Snowflaking (HilbertVec d) α hα0 hα1 → Vec d := fun s ↦ E s.ofSnowflaking
  have he : Continuous e := Snowflaking.continuous_toSnowflaking.comp E.symm.continuous
  have hp : Continuous p := E.continuous.comp Snowflaking.continuous_ofSnowflaking
  have hdist : ∀ a b, dist a b = Book.Ch02.vecNorm (p a - p b) ^ α := fun a b ↦ by
    change dist a.ofSnowflaking b.ofSnowflaking ^ α = _
    have h : HilbertVec.ofVec (p a - p b) = a.ofSnowflaking - b.ofSnowflaking := by
      rw [← HilbertVec.continuousLinearEquivVec_symm_apply, map_sub]
      simp [p, E]
    rw [dist_eq_norm, Viscous.viscous_vecNorm_eq_euclideanNorm, euclideanNorm_eq_norm_ofVec, h]
  have hlip : LocallyLipschitzOn (e '' K) (w ∘ p) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨V, hV, hxV, C, hC, hb⟩ := hloc x hx
    refine ⟨⟨C, hC⟩, p ⁻¹' V, mem_nhdsWithin_of_mem_nhds ((hV.preimage hp).mem_nhds hxV),
      LipschitzOnWith.of_dist_le_mul fun a ha b hb' ↦ ?_⟩
    rw [hdist, Real.dist_eq]
    exact hb _ ha _ hb'
  obtain ⟨C, hC⟩ := hlip.exists_lipschitzOnWith_of_compact (hK.image he)
  refine ⟨C, C.2, fun x hx y hy ↦ ?_⟩
  have := hC.dist_le_mul _ (mem_image_of_mem e hx) _ (mem_image_of_mem e hy)
  rwa [hdist, Real.dist_eq] at this

/-- **Gluing.** Let `U i` be a countable family of open sets covering `G`, and `u` a function with
an `α`-Hölder representative on each `U i`. Then `u` has a representative `w` on `G` which is
continuous on `G` and `α`-Hölder on every compact subset of `G`. -/
theorem lrhold_glue {ι : Type*} [Countable ι] {G : Set (Vec d)} {U : ι → Set (Vec d)}
    (hU : ∀ i, IsOpen (U i)) (hcov : G ⊆ ⋃ i, U i)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {u : Vec d → ℝ}
    (hloc : ∀ i, ∃ w : Vec d → ℝ, w =ᵐ[volume.restrict (U i)] u ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ U i, ∀ y ∈ U i, |w x - w y| ≤ C * Book.Ch02.vecNorm (x - y) ^ α) :
    ∃ w : Vec d → ℝ, ContinuousOn w G ∧ w =ᵐ[volume.restrict G] u ∧
      ∀ K : Set (Vec d), IsCompact K → K ⊆ G → ∃ C : ℝ, 0 ≤ C ∧
        ∀ x ∈ K, ∀ y ∈ K, |w x - w y| ≤ C * Book.Ch02.vecNorm (x - y) ^ α := by
  choose v hvu C hC hv using hloc
  have hcont : ∀ i, ContinuousOn (v i) (U i) := fun i a ha ↦ by
    have hn : Continuous fun x : Vec d ↦ Book.Ch02.vecNorm (x - a) := by
      simp only [Viscous.viscous_vecNorm_eq_euclideanNorm, euclideanNorm_eq_norm_ofVec,
        ← HilbertVec.continuousLinearEquivVec_symm_apply]
      exact ((HilbertVec.continuousLinearEquivVec d).symm.continuous.comp
        (continuous_id.sub continuous_const)).norm
    have h0 : Tendsto (fun x ↦ C i * Book.Ch02.vecNorm (x - a) ^ α) (𝓝[U i] a) (𝓝 0) := by
      have := ((hn.rpow_const fun _ ↦ Or.inr hα0.le).const_mul (C i)).tendsto a
      rw [sub_self, show Book.Ch02.vecNorm (0 : Vec d) = 0 by
        rw [Viscous.viscous_vecNorm_eq_euclideanNorm, euclideanNorm_eq_norm_ofVec,
          ← HilbertVec.continuousLinearEquivVec_symm_apply, map_zero, norm_zero],
        Real.zero_rpow hα0.ne', mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ h0)
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.norm_eq_abs]
    exact hv i x hx a ha
  -- the local representatives agree on overlaps
  have hagree : ∀ i j, EqOn (v i) (v j) (U i ∩ U j) := fun i j ↦
    lrlim_eqOn ((hU i).inter (hU j)) ((hcont i).mono inter_subset_left)
      ((hcont j).mono inter_subset_right)
      (by
        have h1 : v i =ᵐ[volume.restrict (U i ∩ U j)] u :=
          ae_restrict_of_ae_restrict_of_subset inter_subset_left (hvu i)
        have h2 : v j =ᵐ[volume.restrict (U i ∩ U j)] u :=
          ae_restrict_of_ae_restrict_of_subset inter_subset_right (hvu j)
        exact h1.trans h2.symm)
  have hex : ∀ x ∈ G, ∃ i, x ∈ U i := fun x hx ↦ mem_iUnion.1 (hcov hx)
  classical
  let w : Vec d → ℝ := fun x ↦ if h : ∃ i, x ∈ U i then v h.choose x else 0
  have hw : ∀ i, EqOn w (v i) (U i) := fun i x hx ↦ by
    have h : ∃ i, x ∈ U i := ⟨i, hx⟩
    simp only [w, dite_eq_left h]
    exact hagree _ _ ⟨h.choose_spec, hx⟩
  refine ⟨w, fun x hx ↦ ?_, ?_, fun K hK hKG ↦ lrhold_compact hK hα0 hα1 fun x hx ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hex x hx
    have hn := (hU i).mem_nhds hi
    exact (((hcont i).continuousAt hn).congr
      ((hw i).eventuallyEq_of_mem hn).symm).continuousWithinAt
  · refine ae_restrict_of_ae_restrict_of_subset hcov ((ae_restrict_iUnion_iff _ _).2 fun i ↦ ?_)
    filter_upwards [hvu i, ae_restrict_mem (hU i).measurableSet] with x hx hxU
    rw [hw i hxU, hx]
  · obtain ⟨i, hi⟩ := hex x (hKG hx)
    refine ⟨U i, hU i, hi, C i, hC i, fun a ha b hb ↦ ?_⟩
    rw [hw i ha, hw i hb]
    exact hv i a ha b hb

end LagrangianIntermittency.InviscidRes
