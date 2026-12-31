module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.cubeAverage
public import AnomalousScaling.Frozen.Defs.latticePt
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Zero.Dissipation.ProdClose
import ScalarMultifractal.WeightedRecursion.Averages

/-! # One step of a weighted recursion with a source (Proposition 13.6(c))

Source: `sections/14-forced.tex:249-253`. Let `y_Q = ⨍_Q f` for `f ≥ 0` on the root cube `c + □_k`,
and let `m ≤ r ≤ l ≤ k` be scales. The cells `I = x + □_l` of the root have weights `θ(x)` and the
cells `Q` of scale `m` new weights `θ'`. On a cell `I' = x' + □_r` of `I` either the weights do not
change, or the energies contract, up to a source `a`, from the cube `x' + □_l` to the cells `Q`, and
the new weights are at most `R θ`. Then the average of `θ' y_Q^q` is at most `1 + 3^d R μ` times the
average of `θ y_I^q`, plus the source. -/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
  ScalarMultifractal.WeightedRecursion

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- **One step with a source.** `T` bounds the new weights where the source enters. -/
theorem average_weight_step_le {m r l k : ℤ} (hmr : m ≤ r) (hrl : r ≤ l) (hlk : l ≤ k) {c : Vec d}
    {f : Vec d → ℝ}
    (hf : ∀ y, 0 ≤ f y) (hint : IntegrableOn f (cube c k)) {q μ a R T : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hμ : 0 ≤ μ)
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hT : 0 ≤ T) {θ θ' : Vec d → ℝ} (hθ : ∀ x, 0 ≤ θ x)
    (h : ∀ x x', x ∈ cube c k → cube x l ⊆ cube c k → (∃ i, x = c + latticePt l i) →
      (∃ v ∈ cellIndex d r l, x' = x + latticePt r v) →
      (∀ y ∈ cellIndex d m r, θ' (x' + latticePt m y) = θ x) ∨
      (cube x (l + 1) ⊆ cube c k ∧ (∀ s ∈ cellIndex d l (l + 1), θ (x + latticePt l s) = θ x) ∧
        (∀ y ∈ cellIndex d m r, θ' (x' + latticePt m y) = R * θ x) ∧ R * θ x ≤ T ∧
        (cellAvg (cellIndex d m r) fun y ↦ volumeAverage (cube (x' + latticePt m y) m) f ^ q) ≤
          μ * volumeAverage (cube x' l) f ^ q + a)) :
    (cellAvg (cellIndex d m k) fun y ↦
      θ' (c + latticePt m y) * volumeAverage (cube (c + latticePt m y) m) f ^ q) ≤
      (1 + 3 ^ d * (R * μ)) * (cellAvg (cellIndex d l k) fun i ↦
        θ (c + latticePt l i) * volumeAverage (cube (c + latticePt l i) l) f ^ q) + T * a := by
  have hy (x : Vec d) (s : ℤ) : 0 ≤ volumeAverage (cube x s) f ^ q :=
    Real.rpow_nonneg (compare_average_nonneg hf) q
  let H (x : Vec d) : ℝ := θ x * volumeAverage (cube x l) f ^ q
  have hH (x : Vec d) : 0 ≤ H x := mul_nonneg (hθ x) (hy x l)
  let N (x : Vec d) : ℝ := cellAvg (cellIndex d l (l + 1)) fun s ↦
    (cube c k).indicator H (x + latticePt l s)
  have hN (x : Vec d) : 0 ≤ N x := dpair_cellAvg_nonneg (finite_cellIndex d l (l + 1))
    fun s ↦ Set.indicator_nonneg (fun y _ ↦ hH y) _
  set B := 3 ^ d * (R * μ) with hB
  have hB0 : 0 ≤ B := by positivity
  -- the cells `Q` of one cell `I'`
  have hcell (i : cellIndex d l k) (v : cellIndex d r l) :
      (cellAvg (cellIndex d m r) fun y ↦ θ' (c + latticePt l i + latticePt r v + latticePt m y) *
        volumeAverage (cube (c + latticePt l i + latticePt r v + latticePt m y) m) f ^ q) ≤
      (B * N (c + latticePt l i) + T * a) + θ (c + latticePt l i) *
        volumeAverage (cube (c + latticePt l i + latticePt r v) r) f ^ q := by
    have hxl : cube (c + latticePt l i) l ⊆ cube c k := (cube_cellPartition hlk c).2.1 i.1 i.2
    have hx'r : cube (c + latticePt l i + latticePt r v) r ⊆ cube (c + latticePt l i) l :=
      (cube_cellPartition hrl _).2.1 v.1 v.2
    have hx' : c + latticePt l i + latticePt r v ∈ cube (c + latticePt l i) l :=
      TwoLevel.two_window_grid_centre_mem_iff.2 v.2
    have hx : c + latticePt l i ∈ cube c k := TwoLevel.two_window_grid_centre_mem_iff.2 i.2
    have hh := h _ (c + latticePt l i + latticePt r v) hx hxl ⟨i, rfl⟩ ⟨v, v.2, rfl⟩
    generalize c + latticePt l i + latticePt r v = x' at *
    generalize c + latticePt l i = x at *
    rcases hh with h₁ | ⟨hsub, hs, h₁, hT', hc⟩
    · simp only [fun y : cellIndex d m r ↦ h₁ y y.2]
      rw [dpair_cellAvg_const_mul (finite_cellIndex d m r)]
      exact (mul_le_mul_of_nonneg_left (cellAvg_volumeAverage_rpow_le hmr hq hf x'
        (hint.mono_set (hx'r.trans hxl)))
        (hθ x)).trans (le_add_of_nonneg_left
          (add_nonneg (mul_nonneg hB0 (hN x)) (mul_nonneg hT ha)))
    · simp only [fun y : cellIndex d m r ↦ h₁ y y.2]
      rw [dpair_cellAvg_const_mul (finite_cellIndex d m r)]
      have hnb := volumeAverage_rpow_le_neighbours hq hf (cube_subset_cube_succ hx')
        (hint.mono_set hsub)
      have hNe : N x = θ x * cellAvg (cellIndex d l (l + 1)) fun s ↦
          volumeAverage (cube (x + latticePt l s) l) f ^ q := by
        rw [← dpair_cellAvg_const_mul (finite_cellIndex d l (l + 1))]
        refine congrArg (cellAvg _) (funext fun s ↦ ?_)
        have hmem : x + latticePt l s ∈ cube c k :=
          hsub (TwoLevel.two_window_grid_centre_mem_iff.2 s.2)
        rw [Set.indicator_of_mem hmem, ← hs s s.2]
      have h₂ := mul_le_mul_of_nonneg_left hc (mul_nonneg hR (hθ x))
      have h₃ := mul_le_mul_of_nonneg_left hnb (mul_nonneg (mul_nonneg hR (hθ x)) hμ)
      have h₄ := mul_le_mul_of_nonneg_right hT' ha
      have h₅ := mul_nonneg (hθ x) (hy x' r)
      rw [hNe, hB]
      linarith only [h₂, h₃, h₄, h₅]
  -- the cells `I'` of one cell `I`
  have hbig (i : cellIndex d l k) :
      (cellAvg (cellIndex d m l) fun y ↦ θ' (c + latticePt l i + latticePt m y) *
        volumeAverage (cube (c + latticePt l i + latticePt m y) m) f ^ q) ≤
      B * N (c + latticePt l i) + (T * a + H (c + latticePt l i)) := by
    rw [cellAvg_nested hmr hrl fun x ↦ θ' x * volumeAverage (cube x m) f ^ q]
    have hfin := finite_cellIndex d r l
    refine (dpair_cellAvg_mono hfin (hcell i)).trans ?_
    rw [gndesc_cellAvg_add hfin, dpair_cellAvg_const_mul hfin, ← add_assoc]
    exact add_le_add
      (zdiss_cellAvg_const_le hfin (add_nonneg (mul_nonneg hB0 (hN _)) (mul_nonneg hT ha)))
      (mul_le_mul_of_nonneg_left (cellAvg_volumeAverage_rpow_le hrl hq hf _
        (hint.mono_set ((cube_cellPartition hlk c).2.1 i.1 i.2))) (hθ _))
  have hfin := finite_cellIndex d l k
  rw [cellAvg_nested (hmr.trans hrl) hlk fun x ↦ θ' x * volumeAverage (cube x m) f ^ q]
  refine (dpair_cellAvg_mono hfin hbig).trans ?_
  rw [gndesc_cellAvg_add hfin, gndesc_cellAvg_add hfin, dpair_cellAvg_const_mul hfin]
  have h₁ := mul_le_mul_of_nonneg_left (cellAvg_neighbours_le (n := l) (k := k) (m := l + 1) c hH)
    hB0
  have h₂ := zdiss_cellAvg_const_le hfin (mul_nonneg hT ha)
  change B * _ ≤ B * cellAvg (cellIndex d l k) (fun i ↦ H (c + latticePt l i)) at h₁
  change _ ≤ (1 + B) * cellAvg (cellIndex d l k) (fun i ↦ H (c + latticePt l i)) + _
  linarith only [h₁, h₂]

end ScalarMultifractal.Forced
