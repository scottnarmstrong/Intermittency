module

public import LagrangianIntermittency.Tree.Gauss.Cells
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Weighted.Defs.Window
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Translated.Cell
import IntermittentField.Inviscid.Cells.Diff
import IntermittentField.Inviscid.Cells.Structure

/-! # Lemma 16.2, Step 4: the means over the cells

`sections/13-tree.tex:63`. `[f]_l` (`lltree3_cellMean l k f`) is the function equal on each cell of
`𝒞_l(□_k)` to the mean of `f` over it, and to zero elsewhere. Every cell of a smaller scale `n ≤ l`
lies in a cell of scale `l`, so `[f]_l` is constant on the cells of `𝒞_n(□_k)`, and the means of
`[f]_n` and of `f` over the cells of `𝒞_l(□_k)` agree. -/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d : ℕ}

/-- `[f]_l`: on each cell of `𝒞_l(□_k)` the mean of `f` over it, and `0` off the cells. -/
@[expose] def lltree3_cellMean (l k : ℤ) (f : Vec d → ℝ) : Vec d → ℝ :=
  (treeCellSet d l (k + 2)).indicator fun x ↦ volumeAverage (cube (latticePt l (cellOf l x)) l) f

private theorem lltree3_mem_cellSet {l k : ℤ} {x : Vec d} :
    x ∈ treeCellSet d l (k + 2) ↔
      x ∈ cube (latticePt l (cellOf l x)) l ∧ cellOf l x ∈ cellIndex d l k := by
  simp only [treeCellSet, Set.mem_ofPred_eq, add_sub_cancel_right]

/-- `[f]_l` on a cell of `𝒞_l(□_k)`. -/
theorem lltree3_cellMean_of_mem {l k : ℤ} {z : Fin d → ℤ} (hz : z ∈ cellIndex d l k) {x : Vec d}
    (hx : x ∈ cube (latticePt l z) l) (f : Vec d → ℝ) :
    lltree3_cellMean l k f x = volumeAverage (cube (latticePt l z) l) f := by
  have e := cellOf_eq_of_mem hx
  have h : x ∈ treeCellSet d l (k + 2) := by rw [lltree3_mem_cellSet, e]; exact ⟨hx, hz⟩
  rw [lltree3_cellMean, Set.indicator_of_mem h, e]

/-- `[f]_l` vanishes off the cells. -/
theorem lltree3_cellMean_of_notMem {l k : ℤ} {x : Vec d}
    (hx : ∀ z ∈ cellIndex d l k, x ∉ cube (latticePt l z) l) (f : Vec d → ℝ) :
    lltree3_cellMean l k f x = 0 := by
  refine Set.indicator_of_notMem (fun h ↦ ?_) _
  rw [lltree3_mem_cellSet] at h
  exact hx _ h.2 h.1

/-- `[f]_l` vanishes outside `□_k`. -/
theorem lltree3_cellMean_eq_zero {l k : ℤ} (hlk : l ≤ k) (f : Vec d → ℝ) {x : Vec d}
    (hx : x ∉ cube (0 : Vec d) k) : lltree3_cellMean l k f x = 0 :=
  lltree3_cellMean_of_notMem (fun _ hz h ↦ hx (gncells_cube_sub hlk hz h)) f

/-- `|[f]_l| ≤ B` when `|f| ≤ B`. -/
theorem lltree3_abs_cellMean_le (l k : ℤ) {f : Vec d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ y, |f y| ≤ B) (x : Vec d) : |lltree3_cellMean l k f x| ≤ B := by
  by_cases h : x ∈ treeCellSet d l (k + 2)
  · rw [lltree3_cellMean, Set.indicator_of_mem h]
    exact ivcells_abs_volumeAverage_le (cube_isDomain _ _).2.1 hB fun y _ ↦ hf y
  · rw [lltree3_cellMean, Set.indicator_of_notMem h, abs_zero]
    exact hB

/-- `[f]_l` is Borel, for every `f`. -/
theorem lltree3_measurable_cellMean_apply (l k : ℤ) (f : Vec d → ℝ) :
    Measurable (lltree3_cellMean l k f) :=
  ((measurable_of_countable fun z : Fin d → ℤ ↦ volumeAverage (cube (latticePt l z) l) f).comp
    (gndesc_measurable_cellOf l)).indicator (measurableSet_treeCellSet l (k + 2))

/-- `(a, x) ↦ [F(a, ·)]_l(x)` is Borel for Borel `F`. -/
theorem lltree3_measurable_cellMean (l k : ℤ) {α : Type*} [MeasurableSpace α]
    {F : α × Vec d → ℝ} (hF : Measurable F) :
    Measurable fun p : α × Vec d ↦ lltree3_cellMean l k (fun y ↦ F (p.1, y)) p.2 := by
  have h1 (z : Fin d → ℤ) :
      Measurable fun a ↦ volumeAverage (cube (latticePt l z) l) fun y ↦ F (a, y) := by
    simp only [volumeAverage]
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (cube (latticePt l z) l))).measurable.const_mul _
  set H : (Fin d → ℤ) × α → ℝ := fun q ↦
    volumeAverage (cube (latticePt l q.1) l) fun y ↦ F (q.2, y) with hH
  have h2 : Measurable fun p : α × Vec d ↦ H (cellOf l p.2, p.1) :=
    (measurable_from_prod_countable_right (f := H) h1).comp
      (((gndesc_measurable_cellOf l).comp measurable_snd).prodMk measurable_fst)
  have e : (fun p : α × Vec d ↦ lltree3_cellMean l k (fun y ↦ F (p.1, y)) p.2) =
      (Prod.snd ⁻¹' treeCellSet d l (k + 2)).indicator fun p ↦ H (cellOf l p.2, p.1) := by
    funext p
    by_cases h : p.2 ∈ treeCellSet d l (k + 2)
    · rw [lltree3_cellMean, Set.indicator_of_mem h,
        Set.indicator_of_mem (show p ∈ Prod.snd ⁻¹' treeCellSet d l (k + 2) from h)]
    · rw [lltree3_cellMean, Set.indicator_of_notMem h,
        Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' treeCellSet d l (k + 2) from h)]
  rw [e]
  exact h2.indicator (measurable_snd (measurableSet_treeCellSet l (k + 2)))

/-- `∫_Q [f]_l = ∫_Q f` for a cell `Q ∈ 𝒞_l(□_k)`. -/
theorem lltree3_setIntegral_cellMean {l k : ℤ} {z : Fin d → ℤ} (hz : z ∈ cellIndex d l k)
    (f : Vec d → ℝ) :
    ∫ x in cube (latticePt l z) l, lltree3_cellMean l k f x =
      ∫ x in cube (latticePt l z) l, f x := by
  have h0 : volume.real (cube (latticePt l z) l) ≠ 0 := by
    have e : volume.real (cube (latticePt l z) l) = ((3 : ℝ) ^ l) ^ d :=
      TwoLevel.chain_volume_cube _ _
    rw [e]
    positivity
  rw [setIntegral_congr_fun (measurableSet_cube _ _) fun x hx ↦ lltree3_cellMean_of_mem hz hx f,
    setIntegral_const, volumeAverage, ← measureReal_def, smul_eq_mul, mul_inv_cancel_left₀ h0]

private theorem lltree3_latticePt_add {n l : ℤ} (hnl : n ≤ l) (y v : Fin d → ℤ) :
    latticePt l y + (3 : ℝ) ^ n • (fun i ↦ (v i : ℝ)) =
      latticePt n ((3 : ℤ) ^ (l - n).toNat • y + v) := by
  have e : (3 : ℝ) ^ l = (3 : ℝ) ^ n * (3 : ℝ) ^ (l - n).toNat := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  ext i
  simp only [latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [e]
  ring

/-- A cell of scale `n` of a cell of `𝒞_l(□_k)` is a cell of `𝒞_n(□_k)`. -/
private theorem lltree3_subcell {n l k : ℤ} (hnl : n ≤ l) (hlk : l ≤ k) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d l k) {v : Fin d → ℤ} (hv : v ∈ cellIndex d n l) :
    (3 : ℤ) ^ (l - n).toNat • y + v ∈ cellIndex d n k := by
  rw [ivcells_mem_cellIndex, ← lltree3_latticePt_add hnl]
  refine gncells_cube_sub hlk hy ((cube_cellPartition hnl (latticePt l y)).2.1 v hv ?_)
  rw [Dimension.cube_eq_ball]
  exact Metric.mem_ball_self (by positivity)

/-- A cell of `𝒞_n(□_k)` lies in a cell of `𝒞_l(□_k)`, for `n ≤ l`. -/
theorem lltree3_exists_parent {n l k : ℤ} (hnl : n ≤ l) (hlk : l ≤ k) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d n k) :
    ∃ y ∈ cellIndex d l k, cube (latticePt n z) n ⊆ cube (latticePt l y) l := by
  have hsub (y v : Fin d → ℤ) (hv : v ∈ cellIndex d n l) :
      cube (latticePt n ((3 : ℤ) ^ (l - n).toNat • y + v)) n ⊆ cube (latticePt l y) l := by
    rw [← lltree3_latticePt_add hnl]
    exact (cube_cellPartition hnl (latticePt l y)).2.1 v hv
  have h1 : ∀ᵐ x : Vec d, x ∈ cube (0 : Vec d) k →
      ∃ y ∈ cellIndex d l k, x ∈ cube (latticePt l y) l := by
    filter_upwards [(cube_cellPartition hlk (0 : Vec d)).2.2.mem_iff] with x hx h
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hx.1 h)
    rw [zero_add] at hxy
    exact ⟨y, hy, hxy⟩
  have h2 : ∀ᵐ x : Vec d, ∀ y : Fin d → ℤ, x ∈ cube (latticePt l y) l →
      ∃ v ∈ cellIndex d n l, x ∈ cube (latticePt n ((3 : ℤ) ^ (l - n).toNat • y + v)) n := by
    refine ae_all_iff.2 fun y ↦ ?_
    filter_upwards [(cube_cellPartition hnl (latticePt l y)).2.2.mem_iff] with x hx h
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.1 (hx.1 h)
    rw [lltree3_latticePt_add hnl] at hxv
    exact ⟨v, hv, hxv⟩
  obtain ⟨x, hxQ, hx1, hx2⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (volume_cube_pos (latticePt n z) n).ne' (ae_restrict_of_ae (h1.and h2))
  obtain ⟨y, hy, hxy⟩ := hx1 (gncells_cube_sub (hnl.trans hlk) hz hxQ)
  obtain ⟨v, hv, hxv⟩ := hx2 y hxy
  have e : (3 : ℤ) ^ (l - n).toNat • y + v = z :=
    (cellOf_eq_of_mem hxv).symm.trans (cellOf_eq_of_mem hxQ)
  exact ⟨y, hy, e ▸ hsub y v hv⟩

/-- `[f]_l` is constant on the cells of `𝒞_n(□_k)`, for `n ≤ l`. -/
theorem lltree3_cellMean_const {n l k : ℤ} (hnl : n ≤ l) (hlk : l ≤ k) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d n k) {x x' : Vec d} (hx : x ∈ cube (latticePt n z) n)
    (hx' : x' ∈ cube (latticePt n z) n) (f : Vec d → ℝ) :
    lltree3_cellMean l k f x = lltree3_cellMean l k f x' := by
  obtain ⟨y, hy, h⟩ := lltree3_exists_parent hnl hlk hz
  rw [lltree3_cellMean_of_mem hy (h hx), lltree3_cellMean_of_mem hy (h hx')]

/-- `∫_Q [f]_n = ∫_Q f` for a cell `Q ∈ 𝒞_l(□_k)` of a larger scale `l`. -/
theorem lltree3_setIntegral_cellMean_coarse {n l k : ℤ} (hnl : n ≤ l) (hlk : l ≤ k)
    {y : Fin d → ℤ} (hy : y ∈ cellIndex d l k) {f : Vec d → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ x, |f x| ≤ B) :
    ∫ x in cube (latticePt l y) l, lltree3_cellMean n k f x =
      ∫ x in cube (latticePt l y) l, f x := by
  obtain ⟨hdisj, hsub, hae⟩ := cube_cellPartition hnl (latticePt l y)
  have : Fintype (cellIndex d n l) := (Weighted.finite_cellIndex_window hnl).fintype
  have hsplit {g : Vec d → ℝ} (hg : IntegrableOn g (cube (latticePt l y) l)) :
      ∫ x in cube (latticePt l y) l, g x = ∑ v : cellIndex d n l,
        ∫ x in cube (latticePt l y + (3 : ℝ) ^ n • fun i ↦ (v.1 i : ℝ)) n, g x := by
    rw [setIntegral_congr_set hae, Set.biUnion_eq_iUnion]
    exact integral_iUnion_fintype (fun v : cellIndex d n l ↦ measurableSet_cube _ _)
      (fun v w h ↦ hdisj v.2 w.2 (Subtype.coe_ne_coe.2 h)) fun v ↦ hg.mono_set (hsub v.1 v.2)
  have hint {g : Vec d → ℝ} (hg : Measurable g) (hgB : ∀ x, |g x| ≤ B) :
      IntegrableOn g (cube (latticePt l y) l) :=
    IntegrableOn.of_bound (volume_cube_lt_top _ _) hg.aestronglyMeasurable B
      (ae_of_all _ fun x ↦ by simpa using hgB x)
  rw [hsplit (hint (lltree3_measurable_cellMean_apply n k f)
    (lltree3_abs_cellMean_le n k hB hfB)), hsplit (hint hf hfB)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [lltree3_latticePt_add hnl]
  exact lltree3_setIntegral_cellMean (lltree3_subcell hnl hlk hy v.2) f

end

end LagrangianIntermittency.Tree
