module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-! # Scalar duality on a compact interval

Supporting secants give the interior slopes. At an endpoint, upper semicontinuity
controls the adjacent levels, while a large signed slope controls the others.
-/

public section

open Set Filter Topology

namespace MatrixChaos.Spectra

private theorem exists_supporting_slope {a b α : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (ha : a < α) (hb : α < b) :
    ∃ q : ℝ, ∀ x ∈ Icc a b, f x - f α ≤ q * (x - α) := by
  let S := (fun x => (f x - f α) / (x - α)) '' Ioc α b
  have hbdd : BddAbove S := by
    refine ⟨(f α - f a) / (α - a), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hf.slope_anti_adjacent ⟨le_rfl, (ha.trans hb).le⟩
      ⟨ha.le.trans hx.1.le, hx.2⟩ ha hx.1
  have hne : S.Nonempty := ⟨_, b, ⟨hb, le_rfl⟩, rfl⟩
  refine ⟨sSup S, fun x hx => ?_⟩
  rcases lt_trichotomy x α with h | rfl | h
  · have hs : sSup S ≤ (f α - f x) / (α - x) := by
      refine csSup_le hne ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hf.slope_anti_adjacent hx ⟨ha.le.trans hy.1.le, hy.2⟩ h hy.1
    have := (le_div_iff₀ (sub_pos.2 h)).1 hs
    linarith only [this]
  · simp
  · have hs : (f x - f α) / (x - α) ≤ sSup S := le_csSup hbdd ⟨x, ⟨h, hx.2⟩, rfl⟩
    exact (div_le_iff₀ (sub_pos.2 h)).1 hs

private theorem exists_endpoint_slope {a b α y : ℝ} {f : ℝ → ℝ}
    (hf : UpperSemicontinuousOn f (Icc a b)) (hα : α ∈ Icc a b)
    (hend : α = a ∨ α = b) (hy : f α < y) :
    ∃ q : ℝ, q ≠ 0 ∧ ∀ x ∈ Icc a b, f x - y ≤ q * (x - α) := by
  obtain ⟨M, hM⟩ := hf.bddAbove_of_isCompact isCompact_Icc
  have hnear := hf α hα y hy
  obtain ⟨δ, hδ, hδnear⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  let C := (max (M - y) 0 + 1) / δ
  have hC : 0 < C := div_pos (by linarith [le_max_right (M - y) 0]) hδ
  have hbnd (x : ℝ) (hx : x ∈ Icc a b) : f x - y ≤ C * |x - α| := by
    by_cases h : |x - α| < δ
    · have hxy : f x < y := hδnear ⟨by rwa [Metric.mem_ball, Real.dist_eq], hx⟩
      exact (sub_nonpos.2 hxy.le).trans (mul_nonneg hC.le (abs_nonneg _))
    · have hMx : f x ≤ M := hM ⟨x, hx, rfl⟩
      have hCδ : C * δ = max (M - y) 0 + 1 := div_mul_cancel₀ _ hδ.ne'
      calc
        f x - y ≤ M - y := sub_le_sub_right hMx _
        _ ≤ C * δ := by rw [hCδ]; linarith [le_max_left (M - y) 0]
        _ ≤ C * |x - α| := mul_le_mul_of_nonneg_left (le_of_not_gt h) hC.le
  rcases hend with rfl | rfl
  · exact ⟨C, hC.ne', fun x hx => by
      simpa only [abs_of_nonneg (sub_nonneg.2 hx.1)] using hbnd x hx⟩
  · exact ⟨-C, (neg_neg_of_pos hC).ne, fun x hx => by
      simpa only [abs_of_nonpos (sub_nonpos.2 hx.2), neg_mul, mul_neg] using hbnd x hx⟩

private theorem dual_le_of_affine_bound {a b α y q : ℝ} {f : ℝ → ℝ} (hq : q ≠ 0)
    (h : ∀ x ∈ Icc a b, f x - y ≤ q * (x - α)) :
    (⨅ (p : ℝ) (_ : p ≠ 0), ((p * α : ℝ) : EReal) -
      ⨅ x : Icc a b, ((p * x.val - f x : ℝ) : EReal)) ≤ (y : EReal) := by
  have hT : ((q * α - y : ℝ) : EReal) ≤
      ⨅ x : Icc a b, ((q * x.val - f x : ℝ) : EReal) := by
    refine le_iInf fun x => EReal.coe_le_coe_iff.2 ?_
    have := h x x.property
    linarith only [this]
  refine (iInf_le_of_le q (iInf_le_of_le hq (EReal.sub_le_sub le_rfl hT))).trans ?_
  rw [← EReal.coe_sub]
  exact EReal.coe_le_coe_iff.2 (by ring_nf; rfl)

theorem iInf_sub_iInf_concaveOn_Icc {a b α : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (husc : UpperSemicontinuousOn f (Icc a b))
    (hα : α ∈ Icc a b) :
    (⨅ (q : ℝ) (_ : q ≠ 0), ((q * α : ℝ) : EReal) -
      ⨅ x : Icc a b, ((q * x.val - f x : ℝ) : EReal)) = (f α : EReal) := by
  refine le_antisymm ?_ ?_
  · by_contra! h
    obtain ⟨y, hfy, hy⟩ := EReal.exists_between_coe_real h
    have hfy' := EReal.coe_lt_coe_iff.1 hfy
    apply hy.not_ge
    by_cases hend : α = a ∨ α = b
    · obtain ⟨q, hq, h⟩ := exists_endpoint_slope husc hα hend hfy'
      exact dual_le_of_affine_bound hq h
    · push Not at hend
      have ha := lt_of_le_of_ne hα.1 (Ne.symm hend.1)
      have hb := lt_of_le_of_ne hα.2 hend.2
      obtain ⟨q, hq⟩ := exists_supporting_slope hf ha hb
      by_cases hz : q = 0
      · let p := (y - f α) / (b - a + 1)
        have hspan : 0 ≤ b - a := sub_nonneg.2 (ha.trans hb).le
        have hp : 0 < p := div_pos (sub_pos.2 hfy') (by linarith)
        have hbnd : p * (b - a + 1) = y - f α := div_mul_cancel₀ _ (by linarith)
        refine dual_le_of_affine_bound hp.ne' fun x hx => ?_
        have hfx : f x ≤ f α := by simpa [hz, sub_nonpos] using hq x hx
        have hh := mul_le_mul_of_nonneg_left
          (show -(b - a + 1) ≤ x - α by linarith only [hx.1, hα.2]) hp.le
        rw [mul_neg, hbnd] at hh
        linarith only [hfx, hh]
      · refine dual_le_of_affine_bound hz fun x hx => ?_
        linarith only [hq x hx, hfy']
  · refine le_iInf fun q => le_iInf fun _ => ?_
    have hT := iInf_le (fun x : Icc a b => ((q * x.val - f x : ℝ) : EReal)) ⟨α, hα⟩
    calc
      (f α : EReal) = ((q * α : ℝ) : EReal) - ((q * α - f α : ℝ) : EReal) := by
        rw [← EReal.coe_sub, sub_sub_cancel]
      _ ≤ _ := EReal.sub_le_sub le_rfl hT

theorem iInf_sub_iInf_eq_bot_outside_Icc {a b α : ℝ} {f : ℝ → ℝ}
    (hf : UpperSemicontinuousOn f (Icc a b)) (hα : α ∉ Icc a b) :
    (⨅ (q : ℝ) (_ : q ≠ 0), ((q * α : ℝ) : EReal) -
      ⨅ x : Icc a b, ((q * x.val - f x : ℝ) : EReal)) = ⊥ := by
  by_contra! h
  obtain ⟨y, _, hy⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 h)
  obtain ⟨M, hM⟩ := hf.bddAbove_of_isCompact isCompact_Icc
  have hside : α < a ∨ b < α := by
    simpa only [mem_Icc, not_and_or, not_le] using hα
  have bound (x : ℝ) (hx : x ∈ Icc a b) : f x - y ≤ max (M - y) 0 + 1 := by
    have hMx : f x ≤ M := hM ⟨x, hx, rfl⟩
    linarith [le_max_left (M - y) 0]
  have hnum : 0 < max (M - y) 0 + 1 := by linarith [le_max_right (M - y) 0]
  apply hy.not_ge
  rcases hside with ha | hb
  · let q := (max (M - y) 0 + 1) / (a - α)
    have hq : 0 < q := div_pos hnum (sub_pos.2 ha)
    refine dual_le_of_affine_bound hq.ne' fun x hx => (bound x hx).trans ?_
    rw [← div_mul_cancel₀ (max (M - y) 0 + 1) (sub_pos.2 ha).ne']
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hx.1 _) hq.le
  · let q := (max (M - y) 0 + 1) / (α - b)
    have hq : 0 < q := div_pos hnum (sub_pos.2 hb)
    refine dual_le_of_affine_bound (neg_neg_of_pos hq).ne fun x hx => (bound x hx).trans ?_
    rw [← div_mul_cancel₀ (max (M - y) 0 + 1) (sub_pos.2 hb).ne', neg_mul, ← mul_neg, neg_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2 _) hq.le

end MatrixChaos.Spectra
