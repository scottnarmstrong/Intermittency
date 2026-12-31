module

public import MatrixChaos.Frozen.Defs.closedCube
public import MatrixChaos.Spectra.Tilt.CubeGeometry
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! The cubes of a subdivision and the power inequalities for finite sums used in the moment
induction of Lemma 12.6(ii) (`12-spectra.tex:107`). -/

public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ}

/-- The corner of the subcube of side `t` with integer coordinates `k`. -/
@[expose] noncomputable def cellCorner {M : ℕ} (a : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (k : Fin d → Fin M) : EuclideanSpace ℝ (Fin d) :=
  a + WithLp.toLp 2 fun i => t * (k i : ℕ)

private theorem cellCorner_apply {M : ℕ} (a : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (k : Fin d → Fin M) (i : Fin d) : cellCorner a t k i = a i + t * (k i : ℕ) := rfl

/-- A closed cube of side at most `M t` is covered by the `M ^ d` cells of side `t`. -/
theorem closedCube_subset_iUnion_cells (a : EuclideanSpace ℝ (Fin d)) {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) {M : ℕ} (hM : 0 < M) (hrt : r ≤ M * t) :
    closedCube a r hr ⊆ ⋃ k : Fin d → Fin M, closedCube (cellCorner a t k) t ht := by
  intro x hx
  rw [mem_tiltCube] at hx
  let k (i : Fin d) : Fin M := ⟨min ⌊(x i - a i) / t⌋₊ (M - 1), by omega⟩
  refine mem_iUnion.2 ⟨k, (mem_tiltCube ht).2 fun i => ?_⟩
  rw [cellCorner_apply]
  have h0 : 0 ≤ (x i - a i) / t := div_nonneg (by linarith [(hx i).1]) ht.le
  have hl : (k i : ℕ) ≤ (x i - a i) / t :=
    (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le h0)
  rw [le_div_iff₀ ht] at hl
  refine ⟨by linarith, ?_⟩
  suffices h : (x i - a i) / t ≤ (k i : ℕ) + 1 by
    rw [div_le_iff₀ ht] at h
    linarith
  rcases le_total ⌊(x i - a i) / t⌋₊ (M - 1) with h | h
  · have hk : (k i : ℕ) = ⌊(x i - a i) / t⌋₊ := min_eq_left h
    rw [hk]
    exact (Nat.lt_floor_add_one _).le
  · have hk : (k i : ℕ) + 1 = M := by
      have : (k i : ℕ) = M - 1 := min_eq_right h
      omega
    rw [div_le_iff₀ ht]
    have hc : ((k i : ℕ) : ℝ) + 1 = M := by exact_mod_cast hk
    rw [hc]
    linarith [(hx i).2]

/-- Distinct cells whose coordinates have equal parities are separated by the side. -/
theorem le_norm_sub_of_cells {M : ℕ} (a : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t)
    {k l : Fin d → Fin M} (hkl : k ≠ l) (hp : ∀ i, (k i : ℕ) % 2 = (l i : ℕ) % 2)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube (cellCorner a t k) t ht)
    (hy : y ∈ closedCube (cellCorner a t l) t ht) : t ≤ ‖x - y‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hkl
  have hx' := (mem_tiltCube ht).1 hx i
  have hy' := (mem_tiltCube ht).1 hy i
  rw [cellCorner_apply] at hx' hy'
  refine le_trans ?_ (PiLp.norm_apply_le (x - y) i)
  rw [PiLp.sub_apply, Real.norm_eq_abs]
  have hi' : (k i : ℕ) ≠ l i := fun h => hi (Fin.ext h)
  have hpi := hp i
  rcases lt_or_gt_of_ne hi' with h | h
  · have h2 : (k i : ℕ) + 2 ≤ l i := by omega
    have h3 : ((k i : ℕ) : ℝ) + 2 ≤ (l i : ℕ) := by exact_mod_cast h2
    refine le_trans ?_ (neg_le_abs _)
    nlinarith [mul_le_mul_of_nonneg_left h3 ht.le]
  · have h2 : (l i : ℕ) + 2 ≤ k i := by omega
    have h3 : ((l i : ℕ) : ℝ) + 2 ≤ (k i : ℕ) := by exact_mod_cast h2
    refine le_trans ?_ (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_left h3 ht.le]

/-- The preimage of a set under the contraction by `exp (-s)`. -/
@[expose] def dilate (s : ℝ) (Q : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) := (fun y => Real.exp (-s) • y) ⁻¹' Q

theorem dilate_closedCube (s : ℝ) (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    dilate s (closedCube a r hr) =
      closedCube (Real.exp s • a) (Real.exp s * r) (mul_pos (Real.exp_pos s) hr) :=
  preimage_exp_neg_smul_tiltCube a hr s

/-- A crude power bound for a finite sum, valid for all positive orders. -/
theorem sum_rpow_le_card_rpow_mul {ι : Type*} (T : Finset ι) (y : ι → ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    (∑ i ∈ T, y i) ^ q ≤ (T.card : ℝ≥0∞) ^ q * ∑ i ∈ T, y i ^ q := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp [hq]
  obtain ⟨m, hm, hmax⟩ := T.exists_max_image y hT
  calc
    _ ≤ ((T.card : ℝ≥0∞) * y m) ^ q := by
      gcongr
      exact (Finset.sum_le_card_nsmul T y _ hmax).trans_eq (nsmul_eq_mul _ _)
    _ = (T.card : ℝ≥0∞) ^ q * y m ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq.le
    _ ≤ _ := by
      gcongr
      exact Finset.single_le_sum (f := fun i => y i ^ q) (fun _ _ => zero_le) hm

/-- The power of a finite sum is controlled by its diagonal terms, with a constant independent
of the number of terms, and by its mixed terms. -/
theorem sum_rpow_le_diag_add_cross {ι : Type*} [DecidableEq ι] (T : Finset ι) (y : ι → ℝ≥0∞)
    {p : ℝ} (hp : 1 < p) :
    (∑ i ∈ T, y i) ^ p ≤ 2 ^ (p - 1) * (∑ i ∈ T, y i ^ p +
      (T.card : ℝ≥0∞) ^ (p - 1) * ∑ i ∈ T, ∑ j ∈ T.erase i, y i * y j ^ (p - 1)) := by
  have hp0 : 0 < p - 1 := sub_pos.2 hp
  have hsplit (x : ℝ≥0∞) : x ^ p = x * x ^ (p - 1) := by
    conv_rhs => rw [← ENNReal.rpow_one x, ← ENNReal.rpow_mul, one_mul,
      ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp0.le]
    rw [add_sub_cancel]
  have htwo (x z : ℝ≥0∞) : (x + z) ^ (p - 1) ≤ 2 ^ (p - 1) * (x ^ (p - 1) + z ^ (p - 1)) := by
    simpa using sum_rpow_le_card_rpow_mul (Finset.univ : Finset (Fin 2)) ![x, z] hp0
  rw [hsplit, Finset.sum_mul, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.add_sum_erase T y hi]
  calc
    _ ≤ y i * (2 ^ (p - 1) * (y i ^ (p - 1) + (T.card : ℝ≥0∞) ^ (p - 1) *
        ∑ j ∈ T.erase i, y j ^ (p - 1))) := by
      gcongr
      refine (htwo _ _).trans ?_
      gcongr
      refine (sum_rpow_le_card_rpow_mul _ _ hp0).trans ?_
      gcongr
      exact Finset.erase_subset _ _
    _ = _ := by
      rw [hsplit (y i), ← Finset.mul_sum]
      ring

/-- The power of a coloured sum: diagonal terms, with a constant depending only on the number of
colours, and mixed terms of equal colour. -/
theorem sum_rpow_le_coloured {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (c : ι → κ) (y : ι → ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    (∑ i, y i) ^ p ≤ (Fintype.card κ : ℝ≥0∞) ^ p * 2 ^ (p - 1) * (∑ i, y i ^ p +
      (Fintype.card ι : ℝ≥0∞) ^ (p - 1) *
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ c j = c i), y i * y j ^ (p - 1)) := by
  have hp0 : 0 ≤ p - 1 := (sub_pos.2 hp).le
  let T (k : κ) := Finset.univ.filter fun i => c i = k
  rw [← Finset.sum_fiberwise Finset.univ c y, mul_assoc]
  refine (sum_rpow_le_card_rpow_mul _ _ (zero_lt_one.trans hp)).trans ?_
  rw [Finset.card_univ]
  gcongr
  calc
    _ ≤ ∑ k, 2 ^ (p - 1) * (∑ i ∈ T k, y i ^ p + (Fintype.card ι : ℝ≥0∞) ^ (p - 1) *
        ∑ i ∈ T k, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ c j = c i),
          y i * y j ^ (p - 1)) := by
      refine Finset.sum_le_sum fun k _ => (sum_rpow_le_diag_add_cross (T k) y hp).trans ?_
      gcongr with i hi j hj
      · exact Finset.card_le_univ _
      · intro j hj
        obtain ⟨hji, hjk⟩ := Finset.mem_erase.1 hj
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hji,
          (Finset.mem_filter.1 hjk).2.trans (Finset.mem_filter.1 hi).2.symm⟩
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_fiberwise, Finset.sum_fiberwise]

end MatrixChaos.Spectra
