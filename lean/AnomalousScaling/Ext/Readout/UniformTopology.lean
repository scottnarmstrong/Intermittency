module

public import AnomalousScaling.Prelim.Pullback.Field
public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Prelim.Pullback.Measurable
import Mathlib.Topology.Order.Lattice
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Weighted.Defs.Window
import Mathlib.Topology.Semicontinuity.Basic

/-! # The homogenization error under uniform limits at fixed viscosity -/

public section

open MeasureTheory Homogenization Filter
open scoped Matrix.Norms.Elementwise Topology

namespace AnomalousScaling.Readout

variable {d : ℕ} [NeZero d]

private theorem continuous_subcube_response {ν : ℝ} (hν : 0 < ν)
    {U : Set (Vec d)} [CompactSpace (closure U)]
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (y : Vec d) (k : ℤ)
    (hsub : rotCube R y k ⊆ U) (σ : ℝ) :
    Continuous fun b : SkewField ν (closure U) ↦ coarseJ (rotCube R y k) (skewExt b) σ := by
  let Q := rotCube R y k
  have hQ := rotCube_isDomain hR y k
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.mp hQ.2.1.isCompact_closure
  let i : C(closure Q, closure U) :=
    ⟨Set.inclusion (closure_mono hsub), continuous_subtype_val.subtype_mk _⟩
  let res (b : SkewField ν (closure U)) : SkewField ν (closure Q) :=
    ⟨b.1.comp i, fun x a c ↦ b.2 (i x) a c⟩
  have hr : Continuous res :=
    ((ContinuousMap.continuous_precomp i).comp continuous_subtype_val).subtype_mk _
  have he (b : SkewField ν (closure U)) :
      coarseJ Q (skewExt b) σ = coarseJ Q (skewExt (res b)) σ := by
    refine coarseJ_congr_ae ((ae_restrict_iff' hQ.1.measurableSet).2
      (ae_of_all _ fun z hz ↦ ?_)) σ
    have hzQ : z ∈ closure Q := subset_closure hz
    simp only [skewExt, dite_eq_left (subset_closure (hsub hz)), dite_eq_left hzQ]
    rfl
  change Continuous fun b : SkewField ν (closure U) ↦ coarseJ Q (skewExt b) σ
  simp only [he]
  exact (continuous_coarseJ_skewExt (isOpenBoundedConvexDomain_rotCube hR y k)
    hQ.2.2 hν σ).comp hr

private theorem continuous_subcube_response_sup {ν : ℝ} (hν : 0 < ν)
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) {l k : ℤ}
    (hk : k ≤ l) [CompactSpace (closure (rotCube R x l))] (σ : ℝ) :
    Continuous fun b : SkewField ν (closure (rotCube R x l)) ↦
      sSup ((fun Q ↦ coarseJ Q (skewExt b) σ) '' triadicSubcubes R x l k) := by
  classical
  let Q (z : Fin d → ℤ) := rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k
  let Z := (finite_cellIndex d k l).toFinset
  have himage : triadicSubcubes R x l k = Q '' (Z : Set (Fin d → ℤ)) := by
    ext V
    simp only [triadicSubcubes, Set.mem_ofPred_eq, Set.mem_image, Z, Set.Finite.coe_toFinset, Q,
      eq_comm]
  rw [himage]
  by_cases hZ : Z.Nonempty
  · have he (b : SkewField ν (closure (rotCube R x l))) :
        sSup ((fun V ↦ coarseJ V (skewExt b) σ) '' (Q '' (Z : Set (Fin d → ℤ)))) =
          Z.sup' hZ (fun z ↦ coarseJ (Q z) (skewExt b) σ) := by
      rw [Finset.sup'_eq_csSup_image, Set.image_image]
    simp only [he]
    refine Continuous.finset_sup'_apply hZ fun z hz ↦ continuous_subcube_response hν hR _ _ ?_ σ
    exact Weighted.subset_of_mem_triadicSubcubes hk (himage ▸ Set.mem_image_of_mem Q hz)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hZ]
    simpa only [Finset.coe_empty, Set.image_empty] using (continuous_const (y := sSup (∅ : Set ℝ)))

/-- At fixed positive viscosity, the homogenization error is lower
semicontinuous in the uniform topology on the closed cube. -/
theorem lowerSemicontinuous_homogErrorS {ν : ℝ} (hν : 0 < ν)
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (l : ℤ)
    {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    LowerSemicontinuous fun b : SkewField ν (closure (rotCube R x l)) ↦
      homogErrorS s R x l (skewExt b) σ := by
  let U := rotCube R x l
  let : CompactSpace (closure U) :=
    isCompact_iff_compactSpace.mp (rotCube_isDomain hR x l).2.1.isCompact_closure
  let w (n : ℕ) := (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * (n : ℝ))
  have hw (n : ℕ) : 0 ≤ w n :=
    mul_nonneg (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)))
      (Real.rpow_nonneg three_pos.le _)
  let f (n : ℕ) (b : SkewField ν (closure U)) :=
    w n * sSup ((fun Q ↦ coarseJ Q (skewExt b) σ) '' triadicSubcubes R x l (l - n))
  have hf0 (n : ℕ) (b : SkewField ν (closure U)) : 0 ≤ f n b :=
    mul_nonneg (hw n) (Real.sSup_nonneg fun _ ⟨Q, _, he⟩ ↦ he ▸ coarseJ_nonneg Q _ σ)
  have hc (n : ℕ) : Continuous (f n) :=
    continuous_const.mul (continuous_subcube_response_sup hν hR x (l := l) (k := l - n) (by omega) σ)
  have hsum (b : SkewField ν (closure U)) :
      HasSum (fun n ↦ f n b) (homogErrorS s R x l (skewExt b) σ ^ 2) :=
    hasSum_homogErrorS_sq hR (isUniformlyElliptic_skewExt hν isClosed_closure.measurableSet b
      (rotCube_isDomain hR x l).2.1) hs hσ
  intro b a hab
  by_cases ha : 0 ≤ a
  swap
  · exact Filter.Eventually.of_forall fun c ↦ (lt_of_not_ge ha).trans_le
      (homogErrorS_nonneg hs R x l (skewExt c) σ)
  have he (c : SkewField ν (closure U)) := homogErrorS_nonneg hs R x l (skewExt c) σ
  have hab' := (sq_lt_sq₀ ha (he b)).2 hab
  obtain ⟨n, hn⟩ := (hsum b).tendsto_sum_nat.eventually_const_lt hab' |>.exists
  have hopen : IsOpen {c : SkewField ν (closure U) | a ^ 2 < ∑ j ∈ Finset.range n, f j c} :=
    isOpen_lt continuous_const (continuous_finsetSum _ fun j _ ↦ hc j)
  refine Filter.mem_of_superset (hopen.mem_nhds hn) fun c hc ↦ ?_
  exact (sq_lt_sq₀ ha (he c)).1 (lt_of_lt_of_le hc ((hsum c).summable.sum_le_tsum _ (fun j _ ↦ hf0 j c)
    |>.trans_eq (hsum c).tsum_eq))

end AnomalousScaling.Readout
