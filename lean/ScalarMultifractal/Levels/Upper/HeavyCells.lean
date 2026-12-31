module

public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.packingDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import ScalarMultifractal.Oscillation.Recursion.Moment
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Dimension.Cells
import MatrixChaos.Common.Dimension.Box
import MatrixChaos.Common.Dimension.Hausdorff
import MatrixChaos.Common.Partition.Scales
import QuenchedIntermittency.Ext.UpdB.LocalDim.Orders
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Increments.Cells
import ScalarMultifractal.Increments.Rates
import ScalarMultifractal.Oscillation.Window.Geometry

/-!
# Covers by the cells of large mass (Lemma 7.2, deterministic part)

`sections/07-levels.tex:31`. Let `K ⊂ D` and let `μ` be a measure for which the faces of the cells are null. If for every
`ε > 0` and all large `N` the sum of `μ(Q)^b`, `b > 0`, over the cells `Q` of scale `-N` which meet `K` is at most
`3^{-N(τ-ε)}`, then at most `3^{N(b a - τ + ε)}` of these cells have mass at least `3^{-Na}`. Their enlargements `3Q` cover
the points `x` near which `μ(B(x, r)) ≥ r^{a'}`, `a' < a`, at the corresponding scale. A point of lower local dimension at most
`t` is covered infinitely often, and a point of upper local dimension at most `t` is covered at all large scales. This bounds
the Hausdorff and the packing dimension by `b t - τ`.
-/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling MatrixChaos
open ScalarMultifractal.Oscillation.Recursion
open scoped ENNReal NNReal

namespace ScalarMultifractal.Levels.Upper

variable {d : ℕ}

open Classical in
/-- The cells of scale `-N` which meet `K` and have mass at least `3^{-aN}`. -/
private noncomputable def heavy (μ : Measure (Vec d)) (K : Set (Vec d)) (a : ℝ) (N : ℕ) : Finset (Fin d → ℤ) :=
  (finite_cellsNear N K).toFinset.filter fun y ↦
    ENNReal.ofReal ((3 : ℝ) ^ (-(a * N))) ≤ μ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))

/-- The union of the enlargements `3Q` of the heavy cells. -/
private def heavyUnion (μ : Measure (Vec d)) (K : Set (Vec d)) (a : ℝ) (N : ℕ) : Set (Vec d) :=
  ⋃ y ∈ heavy μ K a N, cube (latticePt (-(N : ℤ)) y) (1 - (N : ℤ))

/-- Chebyshev's inequality for the number of heavy cells. -/
private theorem card_heavy_le {μ : Measure (Vec d)} {K : Set (Vec d)} {a b τ : ℝ} (hb : 0 < b) {N : ℕ}
    (h : ∑ y ∈ (finite_cellsNear N K).toFinset, μ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ^ b ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-((N : ℝ) * τ)))) :
    ((heavy μ K a N).card : ℝ≥0∞) ≤ 3 ^ ((b * a - τ) * N) := by
  have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have e (s : ℝ) : ENNReal.ofReal ((3 : ℝ) ^ s) = 3 ^ s := by
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h1 : (heavy μ K a N).card * (3 : ℝ≥0∞) ^ (-(a * N) * b) ≤ 3 ^ (-((N : ℝ) * τ)) := by
    rw [← e (-((N : ℝ) * τ)), ← nsmul_eq_mul]
    refine le_trans (Finset.card_nsmul_le_sum _ _ _ fun y hy ↦ ?_)
      ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans h)
    rw [ENNReal.rpow_mul, ← e]
    exact ENNReal.rpow_le_rpow (Finset.mem_filter.1 hy).2 hb.le
  calc ((heavy μ K a N).card : ℝ≥0∞)
      = (heavy μ K a N).card * (3 : ℝ≥0∞) ^ (-(a * N) * b) * 3 ^ (a * N * b) := by
        rw [mul_assoc, ← ENNReal.rpow_add _ _ h3 h3', show -(a * N) * b + a * N * b = 0 by ring, ENNReal.rpow_zero, mul_one]
    _ ≤ 3 ^ (-((N : ℝ) * τ)) * 3 ^ (a * N * b) := mul_le_mul' h1 le_rfl
    _ = _ := by
        rw [← ENNReal.rpow_add _ _ h3 h3']
        congr 1
        ring

/-- A cube centred well inside `K` has at most the mass of the (at most `2^d`) cells which meet it; one of them is heavy. -/
private theorem eventually_mem_heavyUnion {μ : Measure (Vec d)} {K S : Set (Vec d)} (hKD : K ⊆ cube 0 0)
    (hnull : ∀ (n : ℤ) (z : Fin d → ℤ), μ (frontier (cube (latticePt n z) n)) = 0) {δ : ℝ} (hδ : 0 < δ)
    (hS : ∀ x ∈ S, Metric.closedBall x δ ⊆ K) {a' a : ℝ} (ha : a' < a) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ S, ENNReal.ofReal ((3 : ℝ) ^ (-(a' * N))) ≤ μ (cube x (-(N : ℤ))) → x ∈ heavyUnion μ K a N := by
  have h1 : Tendsto (fun N : ℕ ↦ (3 : ℝ)⁻¹ ^ N) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Tendsto (fun N : ℕ ↦ (3 : ℝ) ^ ((a - a') * N)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one (3 : ℝ) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 ha))
  filter_upwards [h1.eventually (gt_mem_nhds hδ), h2.eventually_gt_atTop (2 ^ d)] with N hNδ hN2 x hx hm
  have hNδ' : (3 : ℝ) ^ (-(N : ℤ)) < δ := by rwa [zpow_neg, zpow_natCast, ← inv_pow]
  have hpos : (0 : ℝ) < 3 ^ (-(N : ℤ)) := by positivity
  set F := (Oscillation.Window.finite_neighbours x (-(N : ℤ))).1.toFinset with hF
  have hcard : (F.card : ℝ) ≤ 2 ^ d := by
    have h := (Oscillation.Window.finite_neighbours x (-(N : ℤ))).2
    rw [Set.ncard_eq_toFinset_card _ (Oscillation.Window.finite_neighbours x (-(N : ℤ))).1] at h
    exact_mod_cast h
  have hsum : μ (cube x (-(N : ℤ))) ≤ ∑ v ∈ F, μ (cube (latticePt (-(N : ℤ)) v) (-(N : ℤ))) := by
    refine (measure_mono_ae ?_).trans (measure_biUnion_finset_le F _)
    filter_upwards [Cells.ae_exists_mem_cube hnull] with z hz hzx
    obtain ⟨v, hv⟩ := hz (-(N : ℤ))
    exact Set.mem_biUnion ((Set.Finite.mem_toFinset _).2 ⟨z, hv, hzx⟩) hv
  obtain ⟨v, hvF, hv⟩ : ∃ v ∈ F, ENNReal.ofReal ((3 : ℝ) ^ (-(a * N))) ≤ μ (cube (latticePt (-(N : ℤ)) v) (-(N : ℤ))) := by
    by_contra! hcon
    refine (hm.trans hsum).not_gt ((Finset.sum_le_card_nsmul F _ _ fun v hv ↦ (hcon v hv).le).trans_lt ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    calc (F.card : ℝ) * 3 ^ (-(a * N)) ≤ 2 ^ d * 3 ^ (-(a * N)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ < 3 ^ ((a - a') * N) * 3 ^ (-(a * N)) := mul_lt_mul_of_pos_right hN2 (by positivity)
      _ = 3 ^ (-(a' * N)) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        ring
  obtain ⟨z, hzv, hzx⟩ := (Set.Finite.mem_toFinset _).1 hvF
  rw [IntermittentField.Dimension.cube_eq_ball, Metric.mem_ball] at hzv hzx
  have hxv := dist_triangle_left x (latticePt (-(N : ℤ)) v) z
  refine Set.mem_biUnion (x := v) (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨?_, z, ?_, hS x hx ?_⟩, hv⟩) ?_
  · exact Increments.mem_cellIndex_iff_latticePt.2 (hKD (hS x hx (Metric.mem_closedBall'.2 (by linarith))))
  · rwa [IntermittentField.Dimension.cube_eq_ball, Metric.mem_ball]
  · exact Metric.mem_closedBall.2 (by linarith)
  · rw [IntermittentField.Dimension.cube_eq_ball, Metric.mem_ball, sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_one]
    linarith

private theorem rpow_le_rpow_of_mem {a' a'' r : ℝ} {N : ℕ} (hN : 2 * |a''| ≤ (a' - a'') * N)
    (h1 : (3 : ℝ)⁻¹ ^ (N + 1) ≤ 2 * r) (h2 : 2 * r ≤ (3 : ℝ)⁻¹ ^ N) : (3 : ℝ) ^ (-(a' * N)) ≤ r ^ a'' := by
  have hr : 0 < r := by
    have : (0 : ℝ) < (3 : ℝ)⁻¹ ^ (N + 1) := by positivity
    linarith
  have hl : -((N : ℝ) + 2) ≤ Real.logb 3 r := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hr, Real.rpow_neg (by norm_num),
      show (N : ℝ) + 2 = ((N + 1 + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, ← inv_pow, pow_succ]
    linarith
  have hu : Real.logb 3 r ≤ -(N : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hr, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
    linarith
  have e : r ^ a'' = (3 : ℝ) ^ (Real.logb 3 r * a'') := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hr]
  rw [e]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h3 : |(Real.logb 3 r + N) * a''| ≤ 2 * |a''| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have h4 := neg_abs_le ((Real.logb 3 r + N) * a'')
  linarith

/-- The balls of mass at least a power, and the cubes of the scales `-N`. -/
private theorem le_measure_cube {μ : Measure (Vec d)} {x : Vec d} {a' a'' r : ℝ} {N : ℕ} (hN : 2 * |a''| ≤ (a' - a'') * N)
    (h1 : (3 : ℝ)⁻¹ ^ (N + 1) ≤ 2 * r) (h2 : 2 * r ≤ (3 : ℝ)⁻¹ ^ N) (hr1 : r < 1)
    (h : ENNReal.log (μ (Metric.ball x r)) / (Real.log r : EReal) < a'') :
    ENNReal.ofReal ((3 : ℝ) ^ (-(a' * N))) ≤ μ (cube x (-(N : ℤ))) := by
  have hr : 0 < r := by
    have : (0 : ℝ) < (3 : ℝ)⁻¹ ^ (N + 1) := by positivity
    linarith
  rw [← not_le, QuenchedIntermittency.qidim_le_logQuot_iff hr hr1, not_le] at h
  refine (ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_mem hN h1 h2)).trans (h.le.trans (measure_mono ?_))
  rw [IntermittentField.Dimension.cube_eq_ball, zpow_neg, zpow_natCast, ← inv_pow]
  exact Metric.ball_subset_ball (by linarith)

private theorem eventually_scale {a' a'' : ℝ} (ha : a'' < a') : ∀ᶠ N : ℕ in atTop, 2 * |a''| ≤ (a' - a'') * N :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 ha)).eventually_ge_atTop _

/-- At a point of lower local dimension less than `a'` the mass is large at infinitely many scales. -/
private theorem frequently_le_measure_cube {μ : Measure (Vec d)} {x : Vec d} {t a' : ℝ} (ha : t < a')
    (h : lowerLocalDim μ x ≤ (t : EReal)) :
    ∃ᶠ N : ℕ in atTop, ENNReal.ofReal ((3 : ℝ) ^ (-(a' * N))) ≤ μ (cube x (-(N : ℤ))) := by
  obtain ⟨a'', h1, h2⟩ := exists_between ha
  have hf := frequently_lt_of_liminf_lt (by isBoundedDefault) (h.trans_lt (EReal.coe_lt_coe_iff.2 h1))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (eventually_scale h2)
  refine frequently_atTop.2 fun N₀ ↦ ?_
  obtain ⟨r, hr, hr0, hr1⟩ := (hf.and_eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < (3 : ℝ)⁻¹ ^ max N₀ N₁ / 2 by positivity))).exists
  have hle : (3 : ℝ)⁻¹ ^ max N₀ N₁ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨N, h3, h4⟩ := exists_nat_pow_near_of_lt_one (show 0 < 2 * r by linarith) (by linarith)
    (show (0 : ℝ) < 3⁻¹ by norm_num) (by norm_num)
  have hN : max N₀ N₁ ≤ N := by
    by_contra! hcon
    have : (3 : ℝ)⁻¹ ^ max N₀ N₁ ≤ (3 : ℝ)⁻¹ ^ (N + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hcon
    linarith
  exact ⟨N, (le_max_left _ _).trans hN, le_measure_cube (hN₁ N ((le_max_right _ _).trans hN)) h3.le h4 (by linarith) hr⟩

/-- At a point of upper local dimension less than `a'` the mass is large at all small scales. -/
private theorem eventually_le_measure_cube {μ : Measure (Vec d)} {x : Vec d} {t a' : ℝ} (ha : t < a')
    (h : upperLocalDim μ x ≤ (t : EReal)) :
    ∀ᶠ N : ℕ in atTop, ENNReal.ofReal ((3 : ℝ) ^ (-(a' * N))) ≤ μ (cube x (-(N : ℤ))) := by
  obtain ⟨a'', h1, h2⟩ := exists_between ha
  have hf := eventually_lt_of_limsup_lt (h.trans_lt (EReal.coe_lt_coe_iff.2 h1)) (by isBoundedDefault)
  have hr : Tendsto (fun N : ℕ ↦ (3 : ℝ)⁻¹ ^ N / 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun N ↦ by simp only [Set.mem_Ioi]; positivity⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 3⁻¹ by norm_num) (by norm_num)).div_const 2
  filter_upwards [hr.eventually hf, eventually_scale h2] with N hN hs
  have hle : (3 : ℝ)⁻¹ ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpos : (0 : ℝ) < (3 : ℝ)⁻¹ ^ N := by positivity
  refine le_measure_cube hs ?_ (by linarith) (by linarith) hN
  rw [pow_succ]
  linarith

/-- A set covered by the enlargements of the heavy cells has a small covering number. -/
private theorem coveringNumber_le_card {μ : Measure (Vec d)} {K G : Set (Vec d)} {a : ℝ} {N : ℕ}
    (hG : G ⊆ heavyUnion μ K a N) : Metric.coveringNumber (3 / 3 ^ N : ℝ≥0) G ≤ (heavy μ K a N).card := by
  classical
  let Q (y : Fin d → ℤ) : Set (Vec d) := cube (latticePt (-(N : ℤ)) y) (1 - (N : ℤ))
  let S := (heavy μ K a N).filter fun y ↦ (Q y ∩ G).Nonempty
  let c (y : Fin d → ℤ) : Vec d := if h : (Q y ∩ G).Nonempty then h.some else 0
  have hc (y) (hy : y ∈ S) : c y ∈ Q y ∩ G := by
    have h := (Finset.mem_filter.1 hy).2
    simp only [c, dite_eq_left h]
    exact h.some_mem
  have hsub : ((S.image c : Finset (Vec d)) : Set (Vec d)) ⊆ G := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact (hc y hy).2
  have hcov : Metric.IsCover (3 / 3 ^ N : ℝ≥0) G (S.image c : Finset (Vec d)) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hG hx)
    have hyS : y ∈ S := Finset.mem_filter.2 ⟨hy, x, hxy, hx⟩
    refine ⟨c y, Finset.mem_coe.2 (Finset.mem_image_of_mem c hyS), ?_⟩
    have h1 := (hc y hyS).1
    simp only [Q] at h1
    rw [IntermittentField.Dimension.cube_eq_ball, Metric.mem_ball] at hxy h1
    have h2 := dist_triangle_right x (c y) (latticePt (-(N : ℤ)) y)
    have h3 : (3 : ℝ) ^ (1 - (N : ℤ)) = ((3 / 3 ^ N : ℝ≥0) : ℝ) := by
      rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast]
      push_cast
      rfl
    have h4 : dist x (c y) ≤ ((3 / 3 ^ N : ℝ≥0) : ℝ) := by linarith
    change edist x (c y) ≤ _
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h4
  refine (hcov.coveringNumber_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)

private theorem upperBoxDim_le_of_card {μ : Measure (Vec d)} {K G : Set (Vec d)} {a s : ℝ}
    (hcard : ∀ᶠ N : ℕ in atTop, ((heavy μ K a N).card : ℝ≥0∞) ≤ 3 ^ (s * N))
    (hG : ∀ᶠ N : ℕ in atTop, G ⊆ heavyUnion μ K a N) : upperBoxDim G ≤ (s : EReal) := by
  have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  refine upperBoxDim_le_of_eventually_triadic_coveringNumber_le (A := 3) (C := 3 ^ s) (by norm_num)
    (ENNReal.rpow_ne_top_of_ne_zero h3 h3') ?_
  filter_upwards [hcard, hG] with N h1 h2
  refine (ENat.toENNReal_mono (coveringNumber_le_card h2)).trans ((le_of_eq (by simp)).trans (h1.trans_eq ?_))
  rw [triadicRadius_rpow, ENNReal.coe_ofNat, ← ENNReal.rpow_add _ _ h3 h3', ← ENNReal.rpow_add _ _ h3 h3']
  congr 1
  ring

/-- The points covered at infinitely many scales have finite Hausdorff measure of every order `u > s`, `u ≥ 0`. -/
private theorem hausdorffMeasure_ne_top {μ : Measure (Vec d)} {K G : Set (Vec d)} {a s u : ℝ} (hu : 0 ≤ u) (hsu : s < u)
    (hcard : ∀ᶠ N : ℕ in atTop, ((heavy μ K a N).card : ℝ≥0∞) ≤ 3 ^ (s * N))
    (hG : ∀ x ∈ G, ∃ᶠ N : ℕ in atTop, x ∈ heavyUnion μ K a N) : Measure.hausdorffMeasure u G ≠ ⊤ := by
  have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  set ρ : ℝ≥0∞ := 3 ^ (s - u) with hρ
  have hρ1 : ρ < 1 := by
    rw [hρ, ← neg_sub, ENNReal.rpow_neg]
    exact ENNReal.inv_lt_one.2 (ENNReal.one_lt_rpow (by norm_num) (sub_pos.2 hsu))
  have hB : 3 ^ u * (1 - ρ)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero h3 h3') (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hρ1).ne')
  have hdiam (y : Fin d → ℤ) (N : ℕ) : Metric.ediam (cube (latticePt (-(N : ℤ)) y) (1 - (N : ℤ))) ≤ 3 * 3 ^ (-(N : ℝ)) := by
    rw [IntermittentField.Dimension.cube_eq_ball, ← Metric.eball_ofReal]
    refine Metric.ediam_eball_le.trans_eq ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), mul_div_cancel₀ _ (two_ne_zero' ℝ), ← Real.rpow_intCast,
      ← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    push_cast
    rw [sub_eq_add_neg, ENNReal.rpow_add _ _ h3 h3', ENNReal.rpow_one]
  let ι (n : ℕ) := Σ k : ℕ, {y // y ∈ heavy μ K a (n + k)}
  have hr : Tendsto (fun n : ℕ ↦ 3 * (3 : ℝ≥0∞) ^ (-(n : ℝ))) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ 3 * (3⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 (3 * 0)) :=
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.2 (by norm_num))) (.inr h3')
    simpa only [mul_zero, ENNReal.rpow_neg, ENNReal.rpow_natCast, ENNReal.inv_pow] using h
  refine ((Measure.hausdorffMeasure_le_liminf_tsum (ι := ι) u G _ hr
    (fun n i ↦ cube (latticePt (-((n + i.1 : ℕ) : ℤ)) i.2.1) (1 - ((n + i.1 : ℕ) : ℤ))) (.of_forall fun n i ↦ ?_)
    (.of_forall fun n x hx ↦ ?_)).trans (liminf_le_of_frequently_le' (x := 3 ^ u * (1 - ρ)⁻¹) ?_)).trans_lt hB.lt_top |>.ne
  · refine (hdiam _ _).trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_))
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i.1]
  · obtain ⟨N, hN, hxN⟩ := frequently_atTop.1 (hG x hx) n
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 hxN
    exact Set.mem_iUnion.2 ⟨⟨k, y, hy⟩, hxy⟩
  · obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hcard
    refine Eventually.frequently (eventually_atTop.2 ⟨N₀, fun n hn ↦ ?_⟩)
    refine (ENNReal.tsum_sigma' _).trans_le ?_
    calc _ ≤ ∑' k : ℕ, 3 ^ u * ρ ^ k := ENNReal.tsum_le_tsum fun k ↦ ?_
      _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    calc _ ≤ ∑' _ : {y // y ∈ heavy μ K a (n + k)}, (3 * (3 : ℝ≥0∞) ^ (-((n + k : ℕ) : ℝ))) ^ u :=
          ENNReal.tsum_le_tsum fun y ↦ ENNReal.rpow_le_rpow (hdiam _ _) hu
      _ = (heavy μ K a (n + k)).card * (3 * (3 : ℝ≥0∞) ^ (-((n + k : ℕ) : ℝ))) ^ u := by
          rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      _ ≤ 3 ^ (s * ((n + k : ℕ) : ℝ)) * (3 * (3 : ℝ≥0∞) ^ (-((n + k : ℕ) : ℝ))) ^ u :=
          mul_le_mul' (hN₀ _ (by omega)) le_rfl
      _ = 3 ^ u * ρ ^ (n + k) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hu, ← ENNReal.rpow_mul, mul_left_comm, ← ENNReal.rpow_add _ _ h3 h3', hρ,
            ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          congr 2
          ring
      _ ≤ 3 ^ u * ρ ^ k := mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' hρ1.le (by omega))

private theorem hausdorffDim_le_of_card {μ : Measure (Vec d)} {K G : Set (Vec d)} {a s : ℝ}
    (hcard : ∀ᶠ N : ℕ in atTop, ((heavy μ K a N).card : ℝ≥0∞) ≤ 3 ^ (s * N))
    (hG : ∀ x ∈ G, ∃ᶠ N : ℕ in atTop, x ∈ heavyUnion μ K a N) : hausdorffDim G ≤ (s : EReal) := by
  rcases G.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [hausdorffDim]
  have hs : 0 ≤ s := by
    by_contra! hs
    obtain ⟨N, ⟨hN, h1⟩, h0⟩ := (((hG x hx).and_eventually hcard).and_eventually (eventually_gt_atTop 0)).exists
    obtain ⟨y, hy, -⟩ := Set.mem_iUnion₂.1 hN
    have h2 : (3 : ℝ≥0∞) ^ (s * N) < 1 :=
      ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (mul_neg_of_neg_of_pos hs (by exact_mod_cast h0))
    have h4 : ((heavy μ K a N).card : ℝ≥0∞) < 1 := h1.trans_lt h2
    have h5 : (heavy μ K a N).card < 1 := by exact_mod_cast h4
    exact Finset.card_ne_zero_of_mem hy (by omega)
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  rw [EReal.coe_lt_coe_iff] at hz
  lift z to ℝ≥0 using by linarith
  have h := dimH_le_of_hausdorffMeasure_ne_top (hausdorffMeasure_ne_top z.coe_nonneg hz hcard hG)
  rw [hausdorffDim, ite_eq_right (Set.nonempty_iff_ne_empty.1 ⟨x, hx⟩)]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h

/-- **Covering by the cells of large mass** (`sections/07-levels.tex:31`), for one order `b > 0`. If the sums of `μ(Q)^b`
over the cells of scale `-N` which meet `K` have the rate `τ`, then the points of `S`, a set well inside `K`, of lower
(upper) local dimension at most `t` form a set of Hausdorff (packing) dimension at most `b t - τ`. -/
theorem dims_le_of_sum_rpow_le {μ : Measure (Vec d)} {K S : Set (Vec d)} (hKD : K ⊆ cube 0 0)
    (hnull : ∀ (n : ℤ) (z : Fin d → ℤ), μ (frontier (cube (latticePt n z) n)) = 0) {δ : ℝ} (hδ : 0 < δ)
    (hS : ∀ x ∈ S, Metric.closedBall x δ ⊆ K) {b τ : ℝ} (hb : 0 < b)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∑ y ∈ (finite_cellsNear N K).toFinset,
      μ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ^ b ≤ ENNReal.ofReal ((3 : ℝ) ^ (-((N : ℝ) * (τ - ε))))) (t : ℝ) :
    hausdorffDim {x | x ∈ S ∧ lowerLocalDim μ x ≤ t} ≤ ((b * t - τ : ℝ) : EReal) ∧
      packingDim {x | x ∈ S ∧ upperLocalDim μ x ≤ t} ≤ ((b * t - τ : ℝ) : EReal) := by
  have key (z : ℝ) (hz : b * t - τ < z) : ∃ a' a : ℝ, t < a' ∧ a' < a ∧
      ∀ᶠ N : ℕ in atTop, ((heavy μ K a N).card : ℝ≥0∞) ≤ 3 ^ (z * N) := by
    set ε := (z - (b * t - τ)) / (2 * b + 1) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    have hεz : (2 * b + 1) * ε = z - (b * t - τ) := mul_div_cancel₀ _ (by linarith)
    refine ⟨t + ε, t + 2 * ε, by linarith, by linarith, (h ε hε0).mono fun N hN ↦ (card_heavy_le hb hN).trans_eq ?_⟩
    congr 2
    linear_combination hεz
  constructor
  · refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    obtain ⟨a', a, h1, h2, hcard⟩ := key z (EReal.coe_lt_coe_iff.1 hz)
    refine hausdorffDim_le_of_card hcard fun x hx ↦ ?_
    exact ((frequently_le_measure_cube h1 hx.2).and_eventually (eventually_mem_heavyUnion hKD hnull hδ hS h2)).mono
      fun N hN ↦ hN.2 x hx.1 hN.1
  · refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    obtain ⟨a', a, h1, h2, hcard⟩ := key z (EReal.coe_lt_coe_iff.1 hz)
    have hsub : {x | x ∈ S ∧ upperLocalDim μ x ≤ t} ⊆ ⋃ n : ℕ, {x | ∀ N ≥ n, x ∈ heavyUnion μ K a N} := by
      intro x hx
      obtain ⟨n, hn⟩ := eventually_atTop.1
        ((eventually_le_measure_cube h1 hx.2).and (eventually_mem_heavyUnion hKD hnull hδ hS h2))
      exact Set.mem_iUnion.2 ⟨n, fun N hN ↦ (hn N hN).2 x hx.1 (hn N hN).1⟩
    refine (packingDim_mono hsub).trans ?_
    rw [packingDim_iUnion]
    exact iSup_le fun n ↦ (packingDim_le_upperBoxDim _).trans
      (upperBoxDim_le_of_card hcard (eventually_atTop.2 ⟨n, fun N hN x hx ↦ hx N hN⟩))

end ScalarMultifractal.Levels.Upper
