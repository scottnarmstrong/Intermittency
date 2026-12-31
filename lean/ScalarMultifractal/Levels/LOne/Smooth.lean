module

public import ScalarMultifractal.Levels.LOne.Neighbours
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Block.Decoupling.Reindex
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Inviscid.Cells.Bound
import IntermittentField.Corollaries.LLN.Single
import AnomalousScaling.Fresh.Inner.Cells
import IntermittentField.Genealogy.Descent.Startup
import ScalarMultifractal.WeightedRecursion.Averages

/-!
# The Poincaré inequality in `L¹` for smooth functions (Lemma 7.4(b))

One step replaces the oscillation over a cube by the average of the oscillations over its `3^d`
subcubes, plus the differences of the means over the subcubes, which are joined by adjacent
subcubes. Iterating, the scale `i - j` of the gradient is used at `j` steps at most, which is the
factor `j + 1` in the inequality.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField

namespace ScalarMultifractal.Levels.LOne

variable {d : ℕ}

/-- The indices of the subcubes of the next scale. -/
private theorem mem_children_iff {k : ℤ} {v : Fin d → ℤ} :
    v ∈ cellIndex d (k - 1) k ↔ ∀ i, |v i| ≤ 1 := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos k
  change (3 : ℝ) ^ (k - 1) • (fun i ↦ (v i : ℝ)) ∈ openCubeSet (originCube d k) ↔ _
  rw [mem_openCubeSet_originCube_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, zpow_sub_one₀ (three_ne_zero' ℝ), abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    have h4 : (-2 : ℝ) < v i := by nlinarith
    have h5 : (v i : ℝ) < 2 := by nlinarith
    have h4' : (-2 : ℤ) < v i := by exact_mod_cast h4
    have h5' : v i < 2 := by exact_mod_cast h5
    omega
  · rintro ⟨h1, h2⟩
    have h1' : (-1 : ℝ) ≤ v i := by exact_mod_cast h1
    have h2' : (v i : ℝ) ≤ 1 := by exact_mod_cast h2
    constructor <;> nlinarith

private theorem ncard_children (k : ℤ) : ((cellIndex d (k - 1) k).ncard : ℝ) = 3 ^ d := by
  rw [← Nat.card_coe_set_eq, nat_card_cellIndex (by lia)]
  simp

private theorem cellAvg_const_eq {k : ℤ} (r : ℝ) :
    (cellAvg (cellIndex d (k - 1) k) fun _ ↦ r) = r := by
  rw [quenched_cellAvg_eq (finite_cellIndex d _ _) (fun _ ↦ r), Finset.sum_const,
    ← Set.ncard_eq_toFinset_card _ (finite_cellIndex d _ _), nsmul_eq_mul]
  exact mul_div_cancel_left₀ r (by rw [ncard_children]; positivity)

/-- The means over any two subcubes of the next scale. -/
private theorem abs_children_sub_le {φ S : (Fin d → ℤ) → ℝ} {k : ℤ} (hS : ∀ v, 0 ≤ S v)
    (h : ∀ v a, |φ (v + Pi.single a 1) - φ v| ≤ S v + S (v + Pi.single a 1))
    {v v' : Fin d → ℤ} (hv : v ∈ cellIndex d (k - 1) k) (hv' : v' ∈ cellIndex d (k - 1) k) :
    |φ v' - φ v| ≤ 2 * d * 3 ^ d * cellAvg (cellIndex d (k - 1) k) fun v ↦ S v := by
  classical
  have hfin := finite_cellIndex d (k - 1) k
  set B : ℝ := ∑ v ∈ hfin.toFinset, S v with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun v _ ↦ hS v
  have hBe : 3 ^ d * (cellAvg (cellIndex d (k - 1) k) fun v ↦ S v) = B := by
    rw [quenched_cellAvg_eq hfin S, ncard_children, mul_div_cancel₀ _ (by positivity)]
  rw [mul_assoc (2 * (d : ℝ)), hBe]
  -- one unit step
  have hone (w : Fin d → ℤ) (a : Fin d) (hw : w ∈ cellIndex d (k - 1) k)
      (hw' : w + Pi.single a 1 ∈ cellIndex d (k - 1) k) :
      |φ (w + Pi.single a 1) - φ w| ≤ B := by
    refine (h w a).trans (Finset.add_le_sum (fun v _ ↦ hS v) (hfin.mem_toFinset.2 hw)
      (hfin.mem_toFinset.2 hw') fun e ↦ ?_)
    simpa using congrFun e a
  -- one coordinate, from zero
  have hzero (w : Fin d → ℤ) (a : Fin d) (t : ℤ) (hw : w ∈ cellIndex d (k - 1) k) (ht : |t| ≤ 1) :
      |φ (Function.update w a t) - φ (Function.update w a 0)| ≤ B := by
    have hmem (s : ℤ) (hs : |s| ≤ 1) : Function.update w a s ∈ cellIndex d (k - 1) k := by
      rw [mem_children_iff] at hw ⊢
      intro i
      by_cases hi : i = a
      · subst hi; simpa using hs
      · simpa [Function.update_of_ne hi] using hw i
    have hadd (s : ℤ) : Function.update w a s + Pi.single a 1 = Function.update w a (s + 1) := by
      ext i
      by_cases hi : i = a
      · subst hi; simp
      · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    obtain rfl | rfl | rfl : t = -1 ∨ t = 0 ∨ t = 1 := by rw [abs_le] at ht; omega
    · have h1 := hone _ a (hmem (-1) (by norm_num)) (by rw [hadd]; exact hmem _ (by norm_num))
      rwa [hadd, abs_sub_comm] at h1
    · simpa using hB0
    · have h1 := hone _ a (hmem 0 (by norm_num)) (by rw [hadd]; exact hmem _ (by norm_num))
      rwa [hadd] at h1
  have hS' (T : Finset (Fin d)) : T.piecewise v' v ∈ cellIndex d (k - 1) k ∧
      |φ (T.piecewise v' v) - φ v| ≤ 2 * T.card * B := by
    induction T using Finset.induction_on with
    | empty => simpa using hv
    | insert a T ha ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [mem_children_iff] at hv hv'
      have e : (insert a T).piecewise v' v = Function.update (T.piecewise v' v) a (v' a) :=
        Finset.piecewise_insert ..
      refine ⟨mem_children_iff.2 fun i ↦ ?_, ?_⟩
      · by_cases hi : i ∈ insert a T <;> simp only [Finset.piecewise, hi, ite_true, ite_false]
        exacts [hv' i, hv i]
      · have h3 := hzero _ a (v' a) h1 (hv' a)
        have h4 := hzero _ a (v a) h1 (hv a)
        have e' : Function.update (T.piecewise v' v) a (v a) = T.piecewise v' v := by
          conv_rhs => rw [← Function.update_eq_self a (T.piecewise v' v)]
          rw [Finset.piecewise_eq_of_notMem _ _ _ ha]
        rw [e'] at h4
        rw [e, Finset.card_insert_of_notMem ha]
        push_cast
        rw [abs_le] at h2 h3 h4 ⊢
        constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have hf := (hS' Finset.univ).2
  rw [Finset.piecewise_univ, Finset.card_univ, Fintype.card_fin] at hf
  linarith

/-- The mean oscillation, without the factor `3^{-k}`. -/
private noncomputable def osc (f : Vec d → ℝ) (c : Vec d) (k : ℤ) : ℝ :=
  volumeAverage (cube c k) fun p ↦ |f p - volumeAverage (cube c k) f|

/-- **One step.** -/
private theorem osc_step {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) (c : Vec d) (k : ℤ) (N : ℕ) :
    osc f c k ≤ (cellAvg (cellIndex d (k - 1) k) fun v ↦ osc f (c + latticePt (k - 1) v.1) (k - 1)) +
      2 * d * 3 ^ d * cellAvg (cellIndex d (k - 1) k) fun v ↦
        scaleSum (c + latticePt (k - 1) v.1) (k - 1) (coordGrad f) N := by
  have hfin := finite_cellIndex d (k - 1) k
  set K : ℝ := 2 * d * 3 ^ d * cellAvg (cellIndex d (k - 1) k) fun v ↦
        scaleSum (c + latticePt (k - 1) v.1) (k - 1) (coordGrad f) N with hK
  set φ : (Fin d → ℤ) → ℝ := fun v ↦
    volumeAverage (cube (c + latticePt (k - 1) v) (k - 1)) f with hφ
  have hfi (z : Vec d) (l : ℤ) (r : ℝ) : IntegrableOn (fun p ↦ |f p - r|) (cube z l) :=
    integrableOn_cube (hf.continuous.sub continuous_const).abs
  have hstep (v : Fin d → ℤ) (a : Fin d) : c + latticePt (k - 1) (v + Pi.single a 1) =
      c + latticePt (k - 1) v + (3 : ℝ) ^ (k - 1) • Pi.single a 1 := by
    rw [latticePt_add, add_assoc]
    congr 2
    ext i
    by_cases hi : i = a
    · subst hi; simp [latticePt]
    · simp [latticePt, Pi.single_eq_of_ne hi]
  have hpair {v v' : Fin d → ℤ} (hv : v ∈ cellIndex d (k - 1) k)
      (hv' : v' ∈ cellIndex d (k - 1) k) : |φ v' - φ v| ≤ K :=
    abs_children_sub_le (φ := φ)
      (S := fun v ↦ scaleSum (c + latticePt (k - 1) v) (k - 1) (coordGrad f) N)
      (fun v ↦ scaleSum_nonneg ..) (fun v a ↦ by
        simp only [hφ, hstep]
        exact abs_average_adjacent_le hf _ _ a N) hv hv'
  have hmean : volumeAverage (cube c k) f = cellAvg (cellIndex d (k - 1) k) fun v ↦ φ v.1 :=
    volumeAverage_eq_cellAvg (by lia) c (integrableOn_cube hf.continuous)
  have hdev {v : Fin d → ℤ} (hv : v ∈ cellIndex d (k - 1) k) :
      |φ v - volumeAverage (cube c k) f| ≤ K := by
    have h1 := dpair_cellAvg_mono hfin (g := fun _ ↦ φ v + K)
      fun v' ↦ (by linarith [(abs_le.1 (hpair hv v'.2)).2] : φ v'.1 ≤ φ v + K)
    have h2 := dpair_cellAvg_mono hfin (f := fun _ ↦ φ v - K)
      fun v' ↦ (by linarith [(abs_le.1 (hpair hv v'.2)).1] : φ v - K ≤ φ v'.1)
    rw [cellAvg_const_eq, ← hmean] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  unfold osc
  rw [volumeAverage_eq_cellAvg (by lia : k - 1 ≤ k) c (hfi c k _)]
  nth_rw 1 [← cellAvg_const_eq (d := d) (k := k) K]
  rw [← gndesc_cellAvg_add hfin]
  refine dpair_cellAvg_mono hfin fun v ↦ ?_
  have h0 := volumeAverage_mono_of_le (measurableSet_cube (c + latticePt (k - 1) v.1) (k - 1))
    (hfi _ _ (volumeAverage (cube c k) f)) ((hfi _ _ (φ v.1)).add (integrableOn_cube
      (continuous_const (y := K)))) fun p _ ↦ (by
        have h1 := abs_add_le (f p - φ v.1) (φ v.1 - volumeAverage (cube c k) f)
        rw [sub_add_sub_cancel] at h1
        exact h1.trans (add_le_add_right (hdev v.2) _) :
          |f p - volumeAverage (cube c k) f| ≤ |f p - φ v.1| + K)
  refine h0.trans_eq ((Homogenization.volumeAverage_add (hfi _ _ _) (integrableOn_cube continuous_const)).trans ?_)
  rw [compare_average_const (volume_real_cube_ne_zero _ _)]

/-- The iteration of `osc_step`. -/
private theorem osc_iter {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) (c : Vec d) (k : ℤ) (N M : ℕ) :
    osc f c k ≤ (cellAvg (cellIndex d (k - M) k) fun v ↦ osc f (c + latticePt (k - M) v.1) (k - M)) +
      2 * d * 3 ^ d * ∑ m ∈ Finset.range M, cellAvg (cellIndex d (k - (m + 1 : ℕ)) k) fun v ↦
        scaleSum (c + latticePt (k - (m + 1 : ℕ)) v.1) (k - (m + 1 : ℕ)) (coordGrad f) N := by
  induction M with
  | zero =>
    have h1 (n : ℤ) (hn : n = k) :
        (cellAvg (cellIndex d n k) fun v ↦ osc f (c + latticePt n v.1) n) = osc f c k := by
      subst hn
      rw [Corollaries.LLN.cellAvg_of_eq_singleton (Fresh.cellIndex_self_eq_singleton d n)
        (fun v ↦ osc f (c + latticePt n v) n),
        show latticePt n (0 : Fin d → ℤ) = 0 by ext; simp [latticePt], add_zero]
    simpa using (h1 (k - (0 : ℕ)) (by simp)).ge
  | succ M ih =>
    refine ih.trans ?_
    have hfin := finite_cellIndex d (k - M) k
    have h1 := dpair_cellAvg_mono hfin fun v ↦ osc_step hf (c + latticePt (k - M) v.1) (k - M) N
    rw [gndesc_cellAvg_add hfin, dpair_cellAvg_const_mul hfin,
      ← WeightedRecursion.cellAvg_nested (by lia) (by lia) (fun z ↦ osc f z (k - M - 1)),
      ← WeightedRecursion.cellAvg_nested (by lia) (by lia)
        (fun z ↦ scaleSum z (k - M - 1) (coordGrad f) N)] at h1
    rw [Finset.sum_range_succ, mul_add]
    have e : k - ((M + 1 : ℕ) : ℤ) = k - M - 1 := by push_cast; ring
    rw [e]
    linarith

/-- The triadic sums over the subcubes of depth `m`. -/
private theorem cellAvg_scaleSum (c : Vec d) (k : ℤ) (m N : ℕ) {g : Vec d → Vec d}
    (hg : ∀ a, IntegrableOn (fun p ↦ g p a) (cube c k)) :
    (cellAvg (cellIndex d (k - m) k) fun v ↦ scaleSum (c + latticePt (k - m) v.1) (k - m) g N) =
      3 * ∑ l ∈ Finset.range (N + 1), (3 : ℝ) ^ (k - m - l) * projNorm c k g (l + m) +
        (3 : ℝ) ^ (k - m - N) * coordNorm c k g := by
  have hfin := finite_cellIndex d (k - m) k
  unfold scaleSum
  rw [gndesc_cellAvg_add hfin, dpair_cellAvg_const_mul hfin, dpair_cellAvg_const_mul hfin,
    cellAvg_coordNorm c k m hg]
  have h1 := dpair_cellAvg_finset_sum hfin (Finset.range (N + 1)) (fun l v ↦ (3 : ℝ) ^ (k - m - l) *
      projNorm (c + latticePt (k - m) v.1) (k - m) g l) 1
  simp only [div_one] at h1
  rw [h1]
  congr 3
  exact funext fun l ↦ by rw [dpair_cellAvg_const_mul hfin, cellAvg_projNorm]

private theorem double_sum_le {a : ℕ → ℝ} (h0 : ∀ j, 0 ≤ a j)
    (hs : Summable fun j : ℕ ↦ ((j : ℝ) + 1) * a j) (M N : ℕ) :
    ∑ m ∈ Finset.range M, ∑ l ∈ Finset.range N, a (l + (m + 1)) ≤
      ∑' j : ℕ, ((j : ℝ) + 1) * a j := by
  classical
  rw [← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range M ×ˢ Finset.range N)
    (t := Finset.range (M + N + 1)) (g := fun p ↦ p.2 + (p.1 + 1)) (fun p hp ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_range]
      omega)]
  refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) (hs.sum_le_tsum (Finset.range (M + N + 1))
    fun j _ ↦ mul_nonneg (by positivity) (h0 j))
  rw [Finset.sum_congr rfl fun p hp ↦ congrArg a (Finset.mem_filter.1 hp).2, Finset.sum_const,
    nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (h0 j)
  have hc := Finset.card_le_card_of_injOn (s := (Finset.range M ×ˢ Finset.range N).filter
    fun p ↦ p.2 + (p.1 + 1) = j) (t := Finset.range (j + 1)) Prod.fst (fun p hp ↦ by
      have := (Finset.mem_filter.1 hp).2
      simp only [Finset.coe_range, Set.mem_Iio]
      omega) (fun p hp q hq e ↦ by
      have h1 := (Finset.mem_filter.1 hp).2
      have h2 := (Finset.mem_filter.1 hq).2
      exact Prod.ext e (by omega))
  rw [Finset.card_range] at hc
  exact_mod_cast hc

/-- A `C¹` function has small mean oscillation on small subcubes. -/
private theorem exists_osc_le {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) (c : Vec d) (k : ℤ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (z : Vec d) (l : ℤ), cube z l ⊆ cube c k → osc f z l ≤ L * (3 : ℝ) ^ l := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall c ((3 : ℝ) ^ k)).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  have h3 (l : ℤ) : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos l
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL c (Metric.mem_closedBall_self (h3 k).le))
  have hball : cube c k ⊆ Metric.closedBall c ((3 : ℝ) ^ k) := fun p hp ↦ by
    rw [mem_cube_iff_norm_sub_lt] at hp
    rw [mem_closedBall_iff_norm]
    linarith [h3 k]
  refine ⟨2 * L, by positivity, fun z l hsub ↦ ?_⟩
  have hz : z ∈ cube z l := by
    rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
    exact half_pos (h3 l)
  have hfi : IntegrableOn f (cube z l) := integrableOn_cube hf.continuous
  refine (average_abs_sub_average_le hfi (f z)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  refine (volumeAverage_mono_of_le (measurableSet_cube z l) (integrableOn_abs_sub hfi _)
    (integrableOn_const (volume_cube_lt_top z l).ne) fun p hp ↦ ?_).trans_eq
    (compare_average_const (volume_real_cube_ne_zero z l) (L * (3 : ℝ) ^ l))
  have h1 := (convex_closedBall c ((3 : ℝ) ^ k)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ ↦ hf.differentiable one_ne_zero x) hL (hball (hsub hz)) (hball (hsub hp))
  rw [Real.norm_eq_abs] at h1
  rw [mem_cube_iff_norm_sub_lt] at hp
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [h3 l]) hL0)

/-- **Lemma 7.4(b) for `C¹` functions.** -/
theorem oscillationOne_le_of_contDiff {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) (c : Vec d) (k : ℤ) :
    oscillationOne (cube c k) k f ≤ 6 * d * 3 ^ d *
      ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ)) * projNorm c k (coordGrad f) j := by
  obtain ⟨L, hL0, hL⟩ := exists_osc_le hf c k
  have hG := integrableOn_coordGrad hf c k
  set S := ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ)) * projNorm c k (coordGrad f) j with hS
  set W := coordNorm c k (coordGrad f) with hW
  have hW0 : 0 ≤ W := coordNorm_nonneg ..
  have h3k : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos k
  have h13 (M : ℕ) : (3 : ℝ) ^ (k - M) = (3 : ℝ) ^ k * (1 / 3) ^ M := by
    rw [zpow_sub₀ (three_ne_zero' ℝ), zpow_natCast, div_eq_mul_inv, one_div, inv_pow]
  have key (M : ℕ) : oscillationOne (cube c k) k f ≤ L * (1 / 3) ^ M +
      2 * d * 3 ^ d * (3 * S + (M : ℝ) * (1 / 3) ^ M * W) := by
    have h1 := osc_iter hf c k M M
    have h2 : (cellAvg (cellIndex d (k - M) k) fun v ↦
        osc f (c + latticePt (k - M) v.1) (k - M)) ≤ L * (3 : ℝ) ^ (k - M) :=
      ivcells_cellAvg_le (by positivity) fun v ↦ hL _ _ (cell_subset (by lia) c v.2)
    have h4 : ∑ m ∈ Finset.range M, (cellAvg (cellIndex d (k - (m + 1 : ℕ)) k) fun v ↦
        scaleSum (c + latticePt (k - (m + 1 : ℕ)) v.1) (k - (m + 1 : ℕ)) (coordGrad f) M) ≤
        (3 : ℝ) ^ k * (3 * S + (M : ℝ) * (1 / 3) ^ M * W) := by
      have h5 := double_sum_le (a := fun j ↦ (3 : ℝ) ^ (-(j : ℤ)) * projNorm c k (coordGrad f) j)
        (fun j ↦ mul_nonneg (zpow_nonneg three_pos.le _) (projNorm_nonneg ..))
        (by simpa only [mul_assoc] using summable_projNorm hG) M (M + 1)
      simp only [← mul_assoc] at h5
      rw [← hS] at h5
      have h6 (m : ℕ) : (cellAvg (cellIndex d (k - (m + 1 : ℕ)) k) fun v ↦
          scaleSum (c + latticePt (k - (m + 1 : ℕ)) v.1) (k - (m + 1 : ℕ)) (coordGrad f) M) ≤
          (3 : ℝ) ^ k * (3 * ∑ l ∈ Finset.range (M + 1), (3 : ℝ) ^ (-((l + (m + 1) : ℕ) : ℤ)) *
            projNorm c k (coordGrad f) (l + (m + 1)) + (1 / 3) ^ M * W) := by
        rw [cellAvg_scaleSum c k (m + 1) M hG, mul_add]
        refine add_le_add (le_of_eq ?_) ?_
        · rw [mul_left_comm, Finset.mul_sum (a := (3 : ℝ) ^ k)]
          refine congrArg _ (Finset.sum_congr rfl fun l _ ↦ ?_)
          rw [← mul_assoc, ← zpow_add₀ (three_ne_zero' ℝ)]
          congr 2
          push_cast
          ring
        · rw [← mul_assoc, ← h13]
          refine mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) ?_) hW0
          push_cast
          lia
      refine (Finset.sum_le_sum fun m _ ↦ h6 m).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← mul_assoc (M : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) h3k.le
    have h7 : osc f c k ≤ (3 : ℝ) ^ k * (L * (1 / 3) ^ M +
        2 * d * 3 ^ d * (3 * S + (M : ℝ) * (1 / 3) ^ M * W)) := by
      rw [h13] at h2
      have h8 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * d * 3 ^ d)
      linarith
    change (3 : ℝ) ^ (-k) * osc f c k ≤ _
    rw [zpow_neg]
    exact (inv_mul_le_iff₀ h3k).2 h7
  have hr : ‖(1 / 3 : ℝ)‖ < 1 := by norm_num
  have t1 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr
  have t2 := tendsto_self_mul_const_pow_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  have t3 := (t1.const_mul L).add (((t2.mul_const W).const_add (3 * S)).const_mul (2 * d * 3 ^ d : ℝ))
  refine ge_of_tendsto' (t3.congr' ?_) key |>.trans_eq ?_
  · exact Filter.EventuallyEq.rfl
  · ring

end ScalarMultifractal.Levels.LOne
