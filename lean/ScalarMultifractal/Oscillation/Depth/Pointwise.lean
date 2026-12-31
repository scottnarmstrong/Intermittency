module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeFaceGrad
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Oscillation.Sum.Bridge
import IntermittentField.Exponents.Oscillation.Sum.Count
import IntermittentField.Exponents.Projections.Continuous
import IntermittentField.Ext.IncUpper.Cover
import IntermittentField.Frozen.cellOf_eq_of_mem
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import ScalarMultifractal.Cells.Family

/-!
# The oscillation of a continuous function on a cell and its cell gradients

`sections/06-pressure.tex:113` (Step 1 of the proof of Proposition 6.5(a)): for `u` continuous and a cell `I` of scale
`-m`, `3^m osc_I u ≤ C_d ∑_{j ≥ 0} (j+1) 3^{-j} L_j(I)`, with `L_j(I)` the largest face gradient of `u` over the cells
of scale `-m-j` of `I`. The means over the cells of a point telescope, and Lemma 11.1 of *The intermittent field*
bounds the oscillation on each of them.
-/

public section

open MeasureTheory Algsuperdiff.Section4.Support Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField Filter Topology
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Depth

variable {d : ℕ}

/-- The rounded cells of a point of a lattice cube lie in it. -/
private theorem cube_cellOf_subset {k : ℤ} {z : Fin d → ℤ} {x : Vec d} (hx : x ∈ cube (latticePt k z) k) (i : ℕ) :
    cube (latticePt (k - i) (cellOf (k - i) x)) (k - i) ⊆ cube (latticePt k z) k := by
  induction i with
  | zero => simp [cellOf_eq_of_mem hx]
  | succ i ih =>
    have h := incUpper_child_subset (k - i) x
    rw [show k - (i : ℤ) - 1 = k - ((i + 1 : ℕ) : ℤ) by push_cast; ring] at h
    exact h.trans ih

/-- Lemma 11.1 of *The intermittent field* on a lattice cube contained in the cube `V`, with the largest face
gradients of `V`. -/
private theorem exists_cubeOscillation_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Vec d → ℝ, Continuous u → ∀ (k : ℤ) (z : Fin d → ℤ) (i : ℕ) (w : Fin d → ℤ),
      cube (latticePt (k - i) w) (k - i) ⊆ cube (latticePt k z) k →
      ENNReal.ofReal (cubeOscillation (cube (latticePt (k - i) w) (k - i)) (k - i) u) ≤
        ENNReal.ofReal C * ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℤ))) *
          ⨆ y ∈ cellIndex d (k - (i + n : ℕ)) k, ENNReal.ofReal
            (vecNorm (cubeFaceGrad (latticePt k z + latticePt (k - (i + n : ℕ)) y) (k - (i + n : ℕ)) u)) := by
  obtain ⟨C, hC, H⟩ := exproj_poincare_cont d
  refine ⟨C, hC, fun u hu k z i w hsub ↦ ?_⟩
  set r : ℤ := k - i with hr
  set c := latticePt r w with hc
  have h := H c r u hu 0
  dsimp only at h
  simp only [zero_add, cubeFaceDepthSeminorm, cubeFaceGrad_translate, Real.rpow_eq_pow] at h
  have hs : cubeScaleFactor (originCube d r) = (3 : ℝ) ^ r := rfl
  have e1 : (3 : ℝ) ^ (-r) * (C * (3 : ℝ) ^ r) = C := by rw [zpow_neg]; field_simp
  rw [exosc_cubeOscillation_eq r c hu, ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul' le_rfl h).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hs, e1]
  refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun n ↦ ?_)
  set L := ⨆ y ∈ cellIndex d (k - (i + n : ℕ)) k, ENNReal.ofReal
    (vecNorm (cubeFaceGrad (latticePt k z + latticePt (k - (i + n : ℕ)) y) (k - (i + n : ℕ)) u)) with hL
  have hR : ∀ R ∈ descendantsAtDepth (originCube d r) n,
      ENNReal.ofReal (vecNorm (cubeFaceGrad (c + latticePt R.scale R.index) R.scale u)) ≤ L := fun R hR ↦ by
    have hRs : R.scale = k - (i + n : ℕ) := by
      rw [scale_eq_sub_of_mem_descendantsAtDepth hR]; simp only [originCube, hr]; push_cast; ring
    have hmem : c + latticePt R.scale R.index ∈ cube (latticePt k z) k := by
      refine hsub ?_
      have h0 := exosc_center_mem hR
      rw [mem_cube_iff_norm_sub_lt] at h0 ⊢
      simpa using h0
    rw [hRs] at hmem ⊢
    have e : c + latticePt (k - (i + n : ℕ)) R.index = latticePt k z + latticePt (k - (i + n : ℕ))
        (((fun a ↦ (3 : ℤ) ^ (r - (k - (i + n : ℕ))).toNat * w a) + R.index) -
          fun a ↦ (3 : ℤ) ^ (k - (k - (i + n : ℕ))).toNat * z a) := by
      rw [Cells.latticePt_add_latticePt (by omega), Cells.latticePt_add_latticePt (by omega), add_sub_cancel]
    rw [e] at hmem ⊢
    exact le_iSup₂_of_le _ (TwoLevel.two_window_grid_centre_mem_iff.1 hmem) le_rfl
  rw [ENNReal.ofReal_mul (by positivity), Real.rpow_neg (by norm_num), Real.rpow_natCast, zpow_neg, zpow_natCast]
  refine mul_le_mul' le_rfl ?_
  rcases eq_or_ne L ⊤ with htop | htop
  · exact htop ▸ le_top
  rw [ENNReal.ofReal_le_iff_le_toReal htop]
  refine Real.sqrt_le_iff.2 ⟨ENNReal.toReal_nonneg, ?_⟩
  have hcard : (0 : ℝ) < (descendantsAtDepth (originCube d r) n).card :=
    Nat.cast_pos.2 (descendantsAtDepth_nonempty _ n).card_pos
  rw [descendantsAverage, inv_mul_le_iff₀ hcard, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun R hR' ↦ ?_
  rw [← vecNorm_sq_eq_vecNormSq]
  exact pow_le_pow_left₀ (vecNorm_nonneg _) ((ENNReal.ofReal_le_iff_le_toReal htop).1 (hR R hR')) 2

/-- The double sum of the telescoping: the depth `j = i + n` occurs for `i = 0, …, j`. -/
private theorem tsum_depths_le (L : ℕ → ℝ≥0∞) :
    ∑' i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℤ))) * ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℤ))) * L (i + n) ≤
      ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ))) * L j := by
  let T (i j : ℕ) : ℝ≥0∞ := if i ≤ j then ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℤ))) * L j else 0
  have hrow (i : ℕ) : ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℤ))) * ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℤ))) *
      L (i + n) ≤ ∑' j, T i j := by
    rw [← ENNReal.tsum_mul_left]
    refine le_trans (le_of_eq (tsum_congr fun n ↦ ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective i) (T i))
    simp only [T, le_add_iff_nonneg_right, zero_le, ite_true]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← zpow_add₀ (by norm_num)]
    congr 3
    push_cast; ring
  refine (ENNReal.tsum_le_tsum hrow).trans (ENNReal.tsum_comm.trans_le (ENNReal.tsum_le_tsum fun j ↦ ?_))
  rw [tsum_eq_sum (s := Finset.range (j + 1)) fun i hi ↦ ite_eq_right (by simpa using hi)]
  rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [← ENNReal.ofReal_natCast]
  simp

/-- **Step 1.** For `u` continuous and the lattice cube `I = 3^{-m} z + □_{-m}`,
`3^m osc_{Ī} u ≤ C_d ∑_{j ≥ 0} (j+1) 3^{-j} L_j(I)`, where `L_j(I)` is the largest `|∇u|`-face average over the cells of
scale `-m-j` of `I`. The bound holds in `[0, ∞]`, whether or not the series converges. -/
theorem exists_osc_le_tsum (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Vec d → ℝ, Continuous u → ∀ (m : ℤ) (z : Fin d → ℤ),
      ENNReal.ofReal ((3 : ℝ) ^ m) * Metric.ediam (u '' closure (cube (latticePt (-m) z) (-m))) ≤
        ENNReal.ofReal C * ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ))) *
          ⨆ y ∈ cellIndex d (-(m + j)) (-m), ENNReal.ofReal
            (vecNorm (cubeFaceGrad (latticePt (-m) z + latticePt (-(m + j)) y) (-(m + j)) u)) := by
  obtain ⟨C, hC, H⟩ := exists_cubeOscillation_le d
  refine ⟨2 * (√(3 ^ d) * C), by positivity, fun u hu m z ↦ ?_⟩
  set k := -m with hk
  set L : ℕ → ℝ≥0∞ := fun j ↦ ⨆ y ∈ cellIndex d (k - (j : ℕ)) k, ENNReal.ofReal
    (vecNorm (cubeFaceGrad (latticePt k z + latticePt (k - (j : ℕ)) y) (k - (j : ℕ)) u)) with hL
  set T := ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ))) * L j with hT
  have hpoint : ∀ x ∈ cube (latticePt k z) k,
      edist (volumeAverage (cube (latticePt k z) k) u) (u x) ≤
        ENNReal.ofReal ((3 : ℝ) ^ k) * (ENNReal.ofReal (√(3 ^ d) * C) * T) := fun x hx ↦ by
    let A (i : ℕ) := volumeAverage (cube (latticePt (k - i) (cellOf (k - i) x)) (k - i)) u
    have hA0 : A 0 = volumeAverage (cube (latticePt k z) k) u := by simp [A, cellOf_eq_of_mem hx]
    have hstep (i : ℕ) : edist (A i) (A i.succ) ≤ ENNReal.ofReal ((3 : ℝ) ^ k) * (ENNReal.ofReal (√(3 ^ d) * C) *
        (ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℤ))) * ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℤ))) * L (i + n))) := by
      have hsub := incUpper_child_subset (k - i) x
      have e : k - (i : ℤ) = k - (i.succ : ℕ) + 1 := by push_cast; ring
      rw [show k - (i : ℤ) - 1 = k - (i.succ : ℕ) by push_cast; ring] at hsub
      have h1 := incUpper_mean_sub_le hu (n := k - (i.succ : ℕ)) (c' := latticePt (k - i) (cellOf (k - i) x))
        (by rw [← e]; exact hsub)
      rw [← e] at h1
      have h2 := H u hu k z i _ (cube_cellOf_subset hx i)
      have h3 : normalizedL2On (cube (latticePt (k - i) (cellOf (k - i) x)) (k - i)) (fun y ↦ u y - A i) =
          (3 : ℝ) ^ (k - i) * cubeOscillation (cube (latticePt (k - i) (cellOf (k - i) x)) (k - i)) (k - i) u := by
        rw [cubeOscillation, ← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]
      rw [h3] at h1
      rw [edist_comm, edist_dist, Real.dist_eq]
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl h2)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity) (p := √(3 ^ d)), sub_eq_add_neg, zpow_add₀ (by norm_num),
        ENNReal.ofReal_mul (by positivity)]
      ring
    have h := edist_le_tsum_of_edist_le_of_tendsto₀ _ hstep (incUpper_mean_tendsto hu k x)
    rw [hA0, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left] at h
    exact h.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (tsum_depths_le L)))
  have hdiam : Metric.ediam (u '' closure (cube (latticePt k z) k)) ≤
      2 * (ENNReal.ofReal ((3 : ℝ) ^ k) * (ENNReal.ofReal (√(3 ^ d) * C) * T)) := by
    refine (Metric.ediam_mono (image_closure_subset_closure_image hu)).trans ?_
    rw [Metric.ediam_closure]
    refine Metric.ediam_le ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine (edist_triangle_left _ _ (volumeAverage (cube (latticePt k z) k) u)).trans ?_
    rw [two_mul]
    exact add_le_add (hpoint x hx) (hpoint y hy)
  have hTe : T = ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ))) *
      ⨆ y ∈ cellIndex d (-(m + j)) (-m), ENNReal.ofReal
        (vecNorm (cubeFaceGrad (latticePt (-m) z + latticePt (-(m + j)) y) (-(m + j)) u)) := by
    simp only [hT, hL, hk, neg_add']
  rw [← hTe]
  refine (mul_le_mul' le_rfl hdiam).trans (le_of_eq ?_)
  have h1 : ENNReal.ofReal ((3 : ℝ) ^ m) * ENNReal.ofReal ((3 : ℝ) ^ k) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← zpow_add₀ (by norm_num), hk, add_neg_cancel, zpow_zero, ENNReal.ofReal_one]
  rw [ENNReal.ofReal_mul (by norm_num) (p := 2), ENNReal.ofReal_ofNat]
  calc _ = (ENNReal.ofReal ((3 : ℝ) ^ m) * ENNReal.ofReal ((3 : ℝ) ^ k)) * (2 * (ENNReal.ofReal (√(3 ^ d) * C) * T)) := by
        ring
    _ = _ := by rw [h1, one_mul, mul_assoc]

end ScalarMultifractal.Oscillation.Depth
