module

public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Corollaries.DissPair.Avg
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Quenched.Cells
import MatrixChaos.Spectra.Variational.Power
import QuenchedIntermittency.Ext.UpdB.OrderWideScale.WindowAverage
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Increments.Cells

/-!
# Averages over the cells of `A_*` of the masses of the enlarged cells

Source: `sections/08-points.tex:45-56` (Steps 3 and 5 of the proof of Proposition 8.1). For a finite measure `m` that
does not charge the faces of the lattice cells, and `0 < q ≤ 1`, the average over the cells `Q` of `A_*` of
`(m(9Q)/|Q|)^q` is at most `9^d` times that of `(m(Q)/|Q|)^q`, up to the cells `Q` with `9Q ⊄ A_*`. These are a
fraction `O(3^{-N})`, and by concavity their contribution is at most a constant times `3^{-(1-q)N} m(D)^q`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace ScalarMultifractal.Points

variable {d : ℕ}

/-- The indices of the `9^d` cells of the enlarged cell `9Q`, relative to `Q`. -/
private def nbrs (d : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-4) 4

private theorem card_nbrs : (nbrs d).card = 9 ^ d := by
  simp [nbrs, Fintype.card_piFinset]

private theorem cube_nbr_subset {n : ℤ} {w : Fin d → ℤ} (hw : w ∈ nbrs d) (z : Fin d → ℤ) :
    cube (latticePt n (z + w)) n ⊆ cube (latticePt n z) (n + 2) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  refine Increments.cube_subset_cube_of_norm ?_
  have h : ‖latticePt n (z + w) - latticePt n z‖ ≤ (3 : ℝ) ^ n * 4 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦ ?_
    have e : (latticePt n (z + w) - latticePt n z) a = (3 : ℝ) ^ n * w a := by
      simp [latticePt, mul_add]
    have hwa : |(w a : ℝ)| ≤ 4 := by
      have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hw a)
      exact abs_le.2 ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos h3]
    gcongr
  rw [zpow_add₀ (by norm_num)]
  norm_num
  linarith

/-- The mass of an enlarged cell is at most the sum of the masses of its cells. -/
private theorem measure_enlarged_le {m : Measure (Vec d)}
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), m (frontier (cube (latticePt n z) n)) = 0) (n : ℤ) (z : Fin d → ℤ) :
    m (cube (latticePt n z) (n + 2)) ≤ ∑ w ∈ nbrs d, m (cube (latticePt n (z + w)) n) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hsub : cube (latticePt n z) (n + 2) ⊆ ⋃ w ∈ nbrs d, closure (cube (latticePt n (z + w)) n) := by
    intro x hx
    have hc := Cells.mem_closure_cube_cellOf n x
    refine Set.mem_iUnion₂.2 ⟨IntermittentField.cellOf n x - z, Fintype.mem_piFinset.2 fun a ↦ ?_, by rwa [add_sub_cancel]⟩
    have h1 := mem_cube_iff_norm_sub_lt.1 hx
    have h2 : ‖x - latticePt n (IntermittentField.cellOf n x)‖ ≤ (3 : ℝ) ^ n / 2 := by
      have := closure_mono (fun y hy ↦ mem_closedBall_iff_norm.2 (mem_cube_iff_norm_sub_lt.1 hy).le) hc
      rwa [Metric.isClosed_closedBall.closure_eq, mem_closedBall_iff_norm] at this
    have h4 : (3 : ℝ) ^ n * |((IntermittentField.cellOf n x - z) a : ℝ)| < (3 : ℝ) ^ n * 5 := by
      have e : (3 : ℝ) ^ n * |((IntermittentField.cellOf n x - z) a : ℝ)| = |(x - latticePt n z) a - (x - latticePt n (IntermittentField.cellOf n x)) a| := by
        rw [show (3 : ℝ) ^ n * |((IntermittentField.cellOf n x - z) a : ℝ)| =
          |(3 : ℝ) ^ n * ((IntermittentField.cellOf n x - z) a : ℝ)| by rw [abs_mul, abs_of_pos h3]]
        congr 1
        simp [latticePt]
        ring
      rw [e]
      have h5 := (norm_le_pi_norm (x - latticePt n z) a).trans_lt h1
      have h6 := (norm_le_pi_norm (x - latticePt n (IntermittentField.cellOf n x)) a).trans h2
      rw [Real.norm_eq_abs] at h5 h6
      have e9 : (3 : ℝ) ^ (n + 2) = 9 * (3 : ℝ) ^ n := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
      rw [e9] at h5
      linarith [abs_sub ((x - latticePt n z) a) ((x - latticePt n (IntermittentField.cellOf n x)) a)]
    have h5 : |(IntermittentField.cellOf n x - z) a| < 5 := by exact_mod_cast lt_of_mul_lt_mul_left h4 h3.le
    rw [abs_lt] at h5
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_))
  rw [closure_eq_self_union_frontier]
  exact (measure_union_le _ _).trans_eq (by rw [hfr, add_zero])

/-- The indices of the cells `Q` of `A_*` of scale `-N` with `9Q ⊄ A_*`. -/
private theorem card_boundary_le [NeZero d] {N : ℕ} (hN : 2 ≤ N) (B : Finset (Fin d → ℤ))
    (hB : ∀ z ∈ B, z ∈ cellIndex d (-(N : ℤ)) (-2) ∧ ¬cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2) ⊆ cube 0 (-2)) :
    (B.card : ℝ) ≤ 8 * d * (3 : ℝ) ^ (-((N : ℝ) - 2)) * (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset.card := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 3 ^ s = 2 * K + 1 := (Odd.pow (by decide : Odd 3))
  have hKZ : (3 : ℤ) ^ s = 2 * K + 1 := by exact_mod_cast hK
  have hKR : (3 : ℝ) ^ s = 2 * K + 1 := by exact_mod_cast hK
  set T : Finset ℤ := Finset.Icc (-(K : ℤ)) (-K + 3) ∪ Finset.Icc ((K : ℤ) - 3) K with hT
  have hTc : T.card ≤ 8 := (Finset.card_union_le _ _).trans (by simp; omega)
  set F : Fin d → Finset (Fin d → ℤ) := fun a ↦ Fintype.piFinset fun b ↦ if b = a then T else Finset.Icc (-(K : ℤ)) K
  have hF (a : Fin d) : (F a).card ≤ 8 * (3 ^ s) ^ (d - 1) := by
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ite_eq_left rfl]
    refine Nat.mul_le_mul hTc (le_of_eq ?_)
    rw [Finset.prod_congr rfl fun b hb ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hb)], Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, hK]
    congr 1
    simp
    omega
  have hsub : B ⊆ Finset.univ.biUnion F := by
    intro z hz
    obtain ⟨h1, h2⟩ := hB z hz
    have h1' : ∀ a, |z a| ≤ K := fun a ↦ by
      have h := (IntermittentField.Dimension.mem_cellIndex_iff s z).1 (by simpa using h1) a
      rw [hKR] at h
      have h' : 2 * |z a| < 2 * K + 1 := by
        have : 2 * |(z a : ℝ)| < 2 * K + 1 := by linarith
        exact_mod_cast this
      omega
    obtain ⟨a, ha⟩ : ∃ a, (K : ℤ) - 4 < |z a| := by
      by_contra! h
      refine h2 (Increments.cube_subset_cube_of_norm ?_)
      have h3 : (0 : ℝ) < (3 : ℝ) ^ (-((s + 2 : ℕ) : ℤ)) := by positivity
      have h4 : ‖latticePt (-((s + 2 : ℕ) : ℤ)) z - 0‖ ≤ (3 : ℝ) ^ (-((s + 2 : ℕ) : ℤ)) * ((K : ℝ) - 4) := by
        have hK4 : (0 : ℝ) ≤ (K : ℝ) - 4 := by
          have := (abs_nonneg _).trans (h ⟨0, NeZero.pos d⟩)
          exact_mod_cast this
        rw [sub_zero]
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦ ?_
        have hza : |(z a : ℝ)| ≤ (K : ℝ) - 4 := by exact_mod_cast h a
        rw [show latticePt (-((s + 2 : ℕ) : ℤ)) z a = (3 : ℝ) ^ (-((s + 2 : ℕ) : ℤ)) * z a by simp [latticePt],
          Real.norm_eq_abs, abs_mul, abs_of_pos h3]
        gcongr
      have e1 : (3 : ℝ) ^ (-2 : ℤ) = (3 : ℝ) ^ (-((s + 2 : ℕ) : ℤ)) * (2 * K + 1) := by
        rw [← hKR, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
        congr 1; push_cast; ring
      have e2 : (3 : ℝ) ^ (-((s + 2 : ℕ) : ℤ) + 2) = (3 : ℝ) ^ (-((s + 2 : ℕ) : ℤ)) * 9 := by
        rw [zpow_add₀ (by norm_num)]; norm_num
      rw [e1, e2]
      linarith
    refine Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Fintype.mem_piFinset.2 fun b ↦ ?_⟩
    have hb := abs_le.1 (h1' b)
    split_ifs with hba
    · subst hba
      rw [hT, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      rcases abs_cases (z b) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at ha <;> omega
    · exact Finset.mem_Icc.2 hb
  have hcard : (finite_cellIndex d (-((s + 2 : ℕ) : ℤ)) (-2)).toFinset.card = 3 ^ (d * s) := by
    have h := Cells.card_cubeCells (d := d) 0 (-2) (-((s + 2 : ℕ) : ℤ)) (by omega)
    rw [Finset.card_eq_sum_ones, Cells.sum_cubeCells, ← Finset.card_eq_sum_ones] at h
    rw [h]
    congr 2
    omega
  have hB' : B.card ≤ d * (8 * (3 ^ s) ^ (d - 1)) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_sum fun a _ ↦ hF a).trans_eq ?_
    simp
  rw [hcard]
  have hd : d * s = s + (d - 1) * s := by
    obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := NeZero.pos d; omega⟩
    rw [he, Nat.add_sub_cancel]; ring
  calc (B.card : ℝ) ≤ d * (8 * (3 ^ s) ^ (d - 1)) := by exact_mod_cast hB'
    _ = _ := by
      have e : (3 : ℝ) ^ (-(((s + 2 : ℕ) : ℝ) - 2)) = ((3 : ℝ) ^ s)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
        congr 1; push_cast; ring
      rw [e, hd]
      push_cast
      rw [pow_add, mul_comm (d - 1) s, pow_mul]
      field_simp

/-- The number of the cells of `A_*` of scale `-N`. -/
theorem card_cells {N : ℕ} (hN : 2 ≤ N) :
    ((finite_cellIndex d (-(N : ℤ)) (-2)).toFinset.card : ℝ) = (3 : ℝ) ^ ((d : ℝ) * ((N : ℝ) - 2)) := by
  have h := Cells.card_cubeCells (d := d) 0 (-2) (-(N : ℤ)) (by omega)
  rw [Finset.card_eq_sum_ones, Cells.sum_cubeCells, ← Finset.card_eq_sum_ones] at h
  rw [h, Nat.cast_pow, ← Real.rpow_natCast]
  congr 1
  have e : ((-2 - -(N : ℤ)).toNat : ℤ) = N - 2 := by omega
  have e' : (((-2 - -(N : ℤ)).toNat : ℕ) : ℝ) = N - 2 := by exact_mod_cast e
  push_cast
  rw [e']

/-- A power `q ≤ 1` is subadditive on finite sums. -/
theorem rpow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    (∑ i ∈ s, f i) ^ q ≤ ∑ i ∈ s, f i ^ q := by
  have h := MatrixChaos.Spectra.sum_partition_rpow_le s f q q⁻¹ ((one_le_inv₀ hq).2 hq1)
  simp only [mul_inv_cancel₀ hq.ne', ENNReal.rpow_one] at h
  have h' := ENNReal.rpow_le_rpow h hq.le
  rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one] at h'

/-- **The interior cells.** The sum over cells `Q` with `9Q ⊆ A_*` of `(m(9Q)/|Q|)^q`. -/
theorem sum_enlarged_interior_le {m : Measure (Vec d)}
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), m (frontier (cube (latticePt n z) n)) = 0) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (n : ℤ) (S : Finset (Fin d → ℤ)) (hS : ∀ z ∈ S, cube (latticePt n z) (n + 2) ⊆ cube 0 (-2)) :
    ∑ z ∈ S, (m (cube (latticePt n z) (n + 2)) / volume (cube (latticePt n z) n)) ^ q ≤
      9 ^ d * ∑ z ∈ (finite_cellIndex d n (-2)).toFinset,
        (m (cube (latticePt n z) n) / volume (cube (latticePt n z) n)) ^ q := by
  set Y : (Fin d → ℤ) → ℝ≥0∞ := fun z ↦ (m (cube (latticePt n z) n) / volume (cube (latticePt n z) n)) ^ q with hY
  have hvol (z w : Fin d → ℤ) : volume (cube (latticePt n z) n) = volume (cube (latticePt n w) n) :=
    Increments.volume_cube_eq _ _ _
  have h1 (z : Fin d → ℤ) : (m (cube (latticePt n z) (n + 2)) / volume (cube (latticePt n z) n)) ^ q ≤
      ∑ w ∈ nbrs d, Y (z + w) := by
    refine (ENNReal.rpow_le_rpow (ENNReal.div_le_div_right (measure_enlarged_le hfr n z) _) hq.le).trans ?_
    rw [ENNReal.div_eq_inv_mul, Finset.mul_sum]
    refine (rpow_sum_le _ _ hq hq1).trans_eq (Finset.sum_congr rfl fun w _ ↦ ?_)
    rw [hY]
    beta_reduce
    rw [hvol (z + w) z, ENNReal.div_eq_inv_mul]
  calc _ ≤ ∑ z ∈ S, ∑ w ∈ nbrs d, Y (z + w) := Finset.sum_le_sum fun z _ ↦ h1 z
    _ = ∑ w ∈ nbrs d, ∑ z ∈ S, Y (z + w) := Finset.sum_comm
    _ ≤ ∑ _w ∈ nbrs d, ∑ z ∈ (finite_cellIndex d n (-2)).toFinset, Y z := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        refine (Finset.sum_map S ⟨fun z ↦ z + w, add_left_injective w⟩ Y).symm.trans_le ?_
        refine Finset.sum_le_sum_of_subset fun y hy ↦ ?_
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
        rw [Set.Finite.mem_toFinset]
        exact IntermittentField.mem_cellIndex_iff_cube.2
          (hS z hz (cube_nbr_subset hw z (Cells.latticePt_mem_cube n (z + w))))
    _ = _ := by rw [Finset.sum_const, card_nbrs, nsmul_eq_mul]; push_cast; rfl

/-- **The boundary cells.** The part of the average of `(m(9Q)/|Q|)^q` from the cells `Q` of `A_*` with `9Q ⊄ A_*`. The
constant depends only on the dimension. -/
theorem exists_sum_enlarged_boundary_le (d : ℕ) [NeZero d] : ∃ C : ℝ, 0 < C ∧ ∀ {m : Measure (Vec d)},
    (∀ (n : ℤ) (z : Fin d → ℤ), m (frontier (cube (latticePt n z) n)) = 0) → ∀ {q : ℝ}, 0 < q → q ≤ 1 →
    ∀ {N : ℕ}, 2 ≤ N → ∀ B : Finset (Fin d → ℤ),
      (∀ z ∈ B, z ∈ cellIndex d (-(N : ℤ)) (-2) ∧ ¬cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2) ⊆ cube 0 (-2)) →
      (∑ z ∈ B, (m (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2)) / volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ)))) ^ q) /
          ((finite_cellIndex d (-(N : ℤ)) (-2)).toFinset.card : ℝ≥0∞) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (-((1 - q) * N))) * m Set.univ ^ q := by
  refine ⟨72 * d * 81 ^ d, by have := NeZero.pos d; positivity, fun {m} hfr {q} hq hq1 {N} hN B hB ↦ ?_⟩
  set n : ℤ := -(N : ℤ) with hn
  set Z := (finite_cellIndex d n (-2)).toFinset with hZ
  set f : (Fin d → ℤ) → ℝ≥0∞ := fun z ↦ m (cube (latticePt n z) (n + 2)) / volume (cube (latticePt n z) n) with hf
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hb0 : (0 : ℝ) < B.card := by exact_mod_cast hBne.card_pos
  have hZc : (Z.card : ℝ) = (3 : ℝ) ^ ((d : ℝ) * ((N : ℝ) - 2)) := card_cells hN
  have hZ0 : (0 : ℝ) < Z.card := by rw [hZc]; positivity
  -- the sum of the densities
  have hsum : ∑ z ∈ B, f z ≤ ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * N) * 9 ^ d) * m Set.univ := by
    have hv (z : Fin d → ℤ) : (volume (cube (latticePt n z) n))⁻¹ = ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * N)) := by
      rw [Cells.volume_cube_eq_ofReal, ← ENNReal.ofReal_inv_of_pos (by positivity), ← Real.rpow_neg (by norm_num)]
      congr 2
      rw [hn]; push_cast; ring
    have hw (w : Fin d → ℤ) : ∑ z ∈ B, m (cube (latticePt n (z + w)) n) ≤ m Set.univ := by
      rw [← measure_biUnion_finset (fun z _ z' _ hne ↦ ?_) fun z _ ↦ measurableSet_cube _ _]
      · exact measure_mono (Set.subset_univ _)
      · refine Set.disjoint_left.2 fun x hx hx' ↦ hne ?_
        have h := Cells.index_eq_of_mem_closure (subset_closure hx) hx'
        exact add_right_cancel h
    calc ∑ z ∈ B, f z ≤ ∑ z ∈ B, ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * N)) * ∑ w ∈ nbrs d, m (cube (latticePt n (z + w)) n) := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          rw [hf]
          beta_reduce
          rw [ENNReal.div_eq_inv_mul, hv]
          gcongr
          exact measure_enlarged_le hfr n z
      _ = ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * N)) * ∑ w ∈ nbrs d, ∑ z ∈ B, m (cube (latticePt n (z + w)) n) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * N)) * ∑ _w ∈ nbrs d, m Set.univ := by
          gcongr with w _
          exact hw w
      _ = _ := by
          rw [Finset.sum_const, card_nbrs, nsmul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by norm_num)]
          norm_num
  -- concavity
  have hconc : ∑ z ∈ B, f z ^ q ≤ ENNReal.ofReal ((B.card : ℝ) ^ (1 - q)) * (∑ z ∈ B, f z) ^ q := by
    have h := QuenchedIntermittency.order_mean_rpow_le B hBne f hq hq1
    have hB0 : (B.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hBne.card_pos.ne'
    have hBt : (B.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff' hB0 hBt] at h
    refine h.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← mul_assoc, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
      ← ENNReal.ofReal_rpow_of_pos hb0, ENNReal.ofReal_natCast, sub_eq_add_neg, ENNReal.rpow_add _ _ hB0 hBt,
      ENNReal.rpow_one]
  have hreal : (B.card : ℝ) ^ (1 - q) * ((3 : ℝ) ^ ((d : ℝ) * N) * 9 ^ d) ^ q / Z.card ≤
      72 * d * 81 ^ d * (3 : ℝ) ^ (-((1 - q) * N)) := by
    have hcard := card_boundary_le hN B hB
    rw [← hn, ← hZ] at hcard
    have hq' : 0 ≤ 1 - q := by linarith
    have h1 : (B.card : ℝ) ^ (1 - q) ≤ (8 * d) ^ (1 - q) * (3 : ℝ) ^ (-((N : ℝ) - 2) * (1 - q)) * (Z.card : ℝ) ^ (1 - q) := by
      refine (Real.rpow_le_rpow hb0.le hcard hq').trans_eq ?_
      rw [Real.mul_rpow (by positivity) hZ0.le, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
    have h2 : ((8 : ℝ) * d) ^ (1 - q) ≤ 8 * d := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 8 * d) (by linarith : 1 - q ≤ 1)
    have h3 : (3 : ℝ) ^ (-((N : ℝ) - 2) * (1 - q)) ≤ 9 * (3 : ℝ) ^ (-((1 - q) * N)) := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h4 : (Z.card : ℝ) ^ (1 - q) * ((3 : ℝ) ^ ((d : ℝ) * N) * 9 ^ d) ^ q / Z.card ≤ 81 ^ d := by
      have e : (3 : ℝ) ^ ((d : ℝ) * N) * 9 ^ d = Z.card * 81 ^ d := by
        rw [hZc, show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, show (81 : ℝ) = (3 : ℝ) ^ (4 : ℝ) by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring
      rw [e, Real.mul_rpow hZ0.le (by positivity), ← mul_assoc, ← Real.rpow_add hZ0, sub_add_cancel, Real.rpow_one,
        mul_div_cancel_left₀ _ hZ0.ne']
      simpa using Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 81 ^ d) hq1
    calc _ ≤ (8 * d) ^ (1 - q) * (3 : ℝ) ^ (-((N : ℝ) - 2) * (1 - q)) * (Z.card : ℝ) ^ (1 - q) *
          ((3 : ℝ) ^ ((d : ℝ) * N) * 9 ^ d) ^ q / Z.card := by gcongr
      _ = ((8 * d) ^ (1 - q) * (3 : ℝ) ^ (-((N : ℝ) - 2) * (1 - q))) *
          ((Z.card : ℝ) ^ (1 - q) * ((3 : ℝ) ^ ((d : ℝ) * N) * 9 ^ d) ^ q / Z.card) := by ring
      _ ≤ (8 * d * (9 * (3 : ℝ) ^ (-((1 - q) * N)))) * 81 ^ d := by gcongr
      _ = _ := by ring
  calc (∑ z ∈ B, f z ^ q) / (Z.card : ℝ≥0∞)
      ≤ (ENNReal.ofReal ((B.card : ℝ) ^ (1 - q)) *
          (ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * N) * 9 ^ d) * m Set.univ) ^ q) / (Z.card : ℝ≥0∞) := by
        refine ENNReal.div_le_div_right (hconc.trans ?_) _
        gcongr
    _ = ENNReal.ofReal ((B.card : ℝ) ^ (1 - q) * ((3 : ℝ) ^ ((d : ℝ) * N) * 9 ^ d) ^ q / Z.card) * m Set.univ ^ q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_div_of_pos hZ0,
          ENNReal.ofReal_mul (Real.rpow_nonneg hb0.le _), ENNReal.ofReal_natCast, ← ENNReal.ofReal_rpow_of_pos (by positivity : 0 < (3 : ℝ) ^ ((d : ℝ) * N) * 9 ^ d)]
        simp only [div_eq_mul_inv]
        ring
    _ ≤ _ := by gcongr

end ScalarMultifractal.Points
