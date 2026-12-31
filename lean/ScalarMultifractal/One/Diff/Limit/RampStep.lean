module

public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.One.Diff.Core.TraceSum
public import ScalarMultifractal.One.Diff.Core.Ladder
public import ScalarMultifractal.One.Diff.Limit.RampWeight
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import ScalarMultifractal.Cells.Family

/-! # The new super-block of the ramp (Section 14.2, Step 7)

Source: `sections/14b-one.tex:538-549`. For a fixed realization the integral of the weight of index `n + 1` is at
most that of the weight of index `n` plus a sum over the cells `U` of scale `L`, and the weight on `U` is compared
with the weight of index `n - j` on the annulus of the rung `j`. -/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Root IntermittentField
open ScalarMultifractal.One.Diff.Core
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Limit

variable {d : ℕ}

/-- The largest value on the cell `z` of the weight without the new factor. -/
@[expose] noncomputable def rampSup (a : ℝ≥0∞) (b l : ℕ → ℤ) (D n : ℕ) (L : ℤ) (z : Fin d → ℤ) : ℝ≥0∞ :=
  ⨆ x ∈ cube (latticePt L z) L, (rampDomain l D (n + 1)).indicator 1 x * rampProd a b l D n (n + 1) x

open Classical in
/-- `1` if the cell `I` contains a point near the faces of the super-block `n`. -/
@[expose] noncomputable def rampMark (b l : ℕ → ℤ) (D n : ℕ) (I : Set (Vec d)) : ℝ≥0∞ :=
  if ∃ x ∈ I, x ∈ rampSet b l D n (n + 1) then 1 else 0

variable {a : ℝ≥0∞} {b l : ℕ → ℤ} {D : ℕ}

theorem rampMark_le_one (n : ℕ) (I : Set (Vec d)) : rampMark b l D n I ≤ 1 := by
  unfold rampMark; split_ifs <;> simp

/-- **The new super-block**, for one realization. -/
theorem lintegral_rampWeight_succ_le {μ : Measure (Vec d)} (hμ : μ ≪ volume) (h0 : ∀ᵐ x ∂μ, x ∈ cube 0 0)
    (ha : a ≠ ∞) (hl : Antitone l) (n : ℕ) {L : ℤ} (hL : L ≤ 0) (N : ℕ) :
    ∫⁻ x, rampWeight a b l D (n + 1) x ∂μ ≤ ∫⁻ x, rampWeight a b l D n x ∂μ +
      a * ∑ z ∈ (finite_cellIndex d L 0).toFinset, rampSup a b l D n L z *
        ∑ I ∈ cubeCells z L (L - N) (by lia), μ I * rampMark b l D n I := by
  set f : Vec d → ℝ≥0∞ := fun x ↦ (rampDomain l D (n + 1)).indicator 1 x * rampProd a b l D n (n + 1) x *
    (rampSet b l D n (n + 1)).indicator 1 x with hf
  have h1 : ∫⁻ x, rampWeight a b l D (n + 1) x ∂μ ≤
      ∫⁻ x, rampWeight a b l D n x ∂μ + a * ∫⁻ x in cube 0 0, f x ∂μ := by
    rw [Measure.restrict_eq_self_of_ae_mem h0, ← lintegral_const_mul' _ _ ha,
      ← lintegral_add_left (measurable_rampWeight a b l D n)]
    exact lintegral_mono_ae (h0.mono fun x hx ↦ rampWeight_succ_le_add hl n hx)
  refine h1.trans (add_le_add_right (mul_le_mul_right ?_ _) _)
  rw [setLIntegral_eq_sum_cells hμ hL 0 f]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  rw [zero_add, setLIntegral_eq_sum_cells hμ (show L - (N : ℤ) ≤ L by lia) (latticePt L z) f, Cells.sum_cubeCells,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  have hy' : cube (latticePt L z + latticePt (L - N) y) (L - N) ⊆ cube (latticePt L z) L :=
    Cells.subset_of_mem_cubeCells (h := by lia) (Cells.mem_cubeCells.2 ⟨y, (Set.Finite.mem_toFinset _).1 hy, rfl⟩)
  set I := cube (latticePt L z + latticePt (L - N) y) (L - N)
  calc ∫⁻ x in I, f x ∂μ ≤ ∫⁻ _ in I, rampSup a b l D n L z * rampMark b l D n I ∂μ := by
        refine setLIntegral_mono' (measurableSet_cube _ _) fun x hx ↦ mul_le_mul' ?_ ?_
        · exact le_iSup₂_of_le x (hy' hx) le_rfl
        · by_cases h : x ∈ rampSet b l D n (n + 1)
          · rw [Set.indicator_of_mem h, rampMark, ite_eq_left ⟨x, hx, h⟩]; exact le_rfl
          · rw [Set.indicator_of_notMem h]; exact zero_le
    _ = _ := by rw [setLIntegral_const, mul_assoc, mul_comm (rampMark b l D n I)]

theorem rampSup_le_pow (n : ℕ) (L : ℤ) (z : Fin d → ℤ) : rampSup a b l D n L z ≤ (1 + a) ^ n :=
  iSup₂_le fun x _ ↦ (mul_le_of_le_one_left zero_le (Set.indicator_le (fun _ _ ↦ le_rfl) x)).trans
    (rampProd_le_pow n (n + 1) x)

/-- The cells with a nonzero weight are near `A_*`. -/
theorem norm_le_of_rampSup_ne_zero {n : ℕ} {L : ℤ} {z : Fin d → ℤ} (h : rampSup a b l D n L z ≠ 0) (hL : L ≤ -3)
    (hD : l (n + 1) + D ≤ -7) : ‖latticePt (d := d) L z‖ ≤ 1 / 4 := by
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ cube (latticePt L z) L, x ∈ rampDomain l D (n + 1) := by
    by_contra! hc
    refine h (le_antisymm (iSup₂_le fun x hx ↦ ?_) zero_le)
    rw [Set.indicator_of_notMem (hc x hx), zero_mul]
  have h1 := mem_cube_iff_norm_sub_lt.1 hx
  have h2 : ‖x‖ < 1 / 18 + rampMargin l D (n + 1) := mem_ball_zero_iff.1 hx'
  have h3 : (3 : ℝ) ^ L ≤ (3 : ℝ) ^ (-3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hL
  have h4 : (3 : ℝ) ^ (l (n + 1) + D + 3) ≤ (3 : ℝ) ^ (-4 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by lia)
  have h5 := norm_sub_le_norm_sub_add_norm_sub (latticePt (d := d) L z) x 0
  rw [sub_zero, sub_zero, norm_sub_rev] at h5
  rw [rampMargin] at h2
  norm_num at h3 h4
  linarith

/-- **The comparison** of the weight on the cell with the weight of index `n - j` on the annulus of the rung `j`. -/
theorem rampSup_le_mul {n j : ℕ} {L : ℤ} {N : ℕ} (hl : ∀ m, l (m + 1) = l m - N) (hN : D + 4 ≤ N)
    (hL : L = l n - 2) {z : Fin d → ℤ} {y : Vec d} (hy : y ∈ exreplAnnulus (latticePt L z) (rung (l n) D j))
    (hy0 : y ∈ cube 0 0) : rampSup a b l D n L z ≤ (1 + a) ^ j * rampWeight a b l D (n - j) y := by
  rcases le_or_gt n j with hnj | hnj
  · rw [Nat.sub_eq_zero_of_le hnj, rampWeight, rampProd, Finset.prod_range_zero, mul_one,
      Set.indicator_of_mem (show y ∈ rampDomain l D 0 from hy0), Pi.one_apply, mul_one]
    exact (rampSup_le_pow n L z).trans (pow_le_pow_right₀ le_self_add hnj)
  refine iSup₂_le fun x hx ↦ ?_
  have hln (m k : ℕ) : l (m + k) = l m - N * k := by
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc, hl, ih]; push_cast; ring
  have hk : l (n - j) = l n + N * j := by
    have := hln (n - j) j
    rw [Nat.sub_add_cancel hnj.le] at this
    linarith
  have hNj : ((D : ℤ) + 4) * j ≤ N * j := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)
  have h1 := rampWeight_compare (a := a) (b := b) (l := l) (D := D) (Nat.sub_le n j) (x := x) (y := y) ?_ hy0
  · rwa [Nat.sub_sub_self hnj.le] at h1
  refine le_trans ?_ (le_rampMargin_sub (D := D) (N := N) hl (by lia) (Nat.sub_le n j) (i := rung (l n) D j)
    (by rw [hk, rung]; linarith))
  have h2 := mem_cube_iff_norm_sub_lt.1 hx
  have h3 : (3 : ℝ) ^ L ≤ (3 : ℝ) ^ rung (l n) D j := zpow_le_zpow_right₀ (by norm_num) (by
    have : (0 : ℤ) ≤ (D + 4) * j := by positivity
    rw [rung, hL]; lia)
  have h4 := norm_sub_le_norm_sub_add_norm_sub x (latticePt L z) y
  rw [norm_sub_rev (latticePt L z) y] at h4
  have h5 := hy.2
  have h6 : (0 : ℝ) < (3 : ℝ) ^ rung (l n) D j := by positivity
  linarith

/-- The comparison, integrated over the annulus. -/
theorem rampSup_mul_measure_le {μ : Measure (Vec d)} {n j : ℕ} {L : ℤ} {N : ℕ} (hl : ∀ m, l (m + 1) = l m - N)
    (hN : D + 4 ≤ N) (hL : L = l n - 2) (ha : a ≠ ∞) {z : Fin d → ℤ}
    (hy0 : exreplAnnulus (latticePt L z) (rung (l n) D j) ⊆ cube 0 0) :
    rampSup a b l D n L z * μ (exreplAnnulus (latticePt L z) (rung (l n) D j)) ≤
      (1 + a) ^ j * ∫⁻ y in exreplAnnulus (latticePt L z) (rung (l n) D j), rampWeight a b l D (n - j) y ∂μ := by
  rw [← setLIntegral_const, ← lintegral_const_mul' _ _ (by finiteness)]
  exact setLIntegral_mono' (isOpen_exreplAnnulus _ _).measurableSet fun y hy ↦
    rampSup_le_mul hl hN hL hy (hy0 hy)

/-- The overlap of the annuli. -/
theorem sum_lintegral_rampWeight_le (μ : Measure (Vec d)) (Z : Finset (Fin d → ℤ)) {n j k : ℕ} {L : ℤ}
    (hL : L = l n - 2) :
    ∑ z ∈ Z, ∫⁻ y in exreplAnnulus (latticePt L z) (rung (l n) D j), rampWeight a b l D k y ∂μ ≤
      ENNReal.ofReal ((3 : ℝ) ^ (d * (D + 4) * (1 + j))) * ∫⁻ y, rampWeight a b l D k y ∂μ := by
  have h := sum_setLIntegral_annulus_le μ Z L (D + (D + 4) * j + 2) _ (measurable_rampWeight a b l D k)
  rw [show L + ((D + (D + 4) * j + 2 : ℕ) : ℤ) = rung (l n) D j by rw [hL, rung]; push_cast; ring] at h
  rwa [show d * (D + 4) * (1 + j) = d * (D + (D + 4) * j + 2 + 2) by ring]

end ScalarMultifractal.One.Diff.Limit
