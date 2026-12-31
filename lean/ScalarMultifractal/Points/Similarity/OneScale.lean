module

public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.Pullback.Measurable
public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Increments.Variation
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Corollaries.DissPair.Avg
import IntermittentField.Exponents.Projections.Face
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Cells.Enlarged
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Increments.Cells
import ScalarMultifractal.Points.Similarity.CellOscillation
import ScalarMultifractal.Points.Similarity.Neighbours
import ScalarMultifractal.Points.Similarity.PairMoment

/-!
# Masses, gradients and increments of one realization at one scale

Source: `sections/08-points.tex:45-56` (Steps 3 to 5 of the proof of Proposition 8.1). For a continuous `u` and a
finite measure `m` that satisfy the two cell inequalities (e.pt.cell) at all scales `-l`, `l ≥ n₀`, the averages over
the cells of `A_*` of the powers of the mass densities, of the cell gradients and of the pair increments are compared.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_nonneg)
open scoped ENNReal

namespace ScalarMultifractal.Points

variable {d : ℕ}

/-- The number of cells of `A_*` of scale `-N` is the number of their indices. -/
theorem card_cubeCells_eq {N : ℕ} (h : -(N : ℤ) ≤ -2) :
    (cubeCells (d := d) 0 (-2) (-(N : ℤ)) h).card = (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset.card := by
  rw [Finset.card_eq_sum_ones, Cells.sum_cubeCells, ← Finset.card_eq_sum_ones]

/-- The cell averages of the densities of a set function, as averages over the indices of the cells. -/
theorem cellDensityAvg_eq_sum (f : Set (Vec d) → ℝ≥0∞) {q : ℝ} (hq : 0 < q) {N : ℕ} (h : -(N : ℤ) ≤ -2) :
    cellDensityAvg f q hq 0 (-2) (-(N : ℤ)) h = (∑ z ∈ (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset,
      (f (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ))) / volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ)))) ^ q) /
        ((finite_cellIndex d (-(N : ℤ)) (-2)).toFinset.card : ℝ≥0∞) := by
  have h0 (y : Fin d → ℤ) : latticePt (-2) (0 : Fin d → ℤ) + latticePt (-(N : ℤ)) y = latticePt (-(N : ℤ)) y := by
    funext a
    simp [latticePt]
  rw [cellDensityAvg, card_cubeCells_eq, Cells.sum_cubeCells]
  simp only [h0]

/-- The average over the cells `Q` of `A_*` of scale `-N` of `(m(Q)/|Q|)^q`. -/
@[expose] noncomputable def massAvg (m : Measure (Vec d)) (q : ℝ) (N : ℕ) : ℝ≥0∞ :=
  (∑ z ∈ (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset,
    (m (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ))) / volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ)))) ^ q) /
      ((finite_cellIndex d (-(N : ℤ)) (-2)).toFinset.card : ℝ≥0∞)

/-- The average over the cells `Q` of `A_*` of scale `-N` of `|(∇u)_Q|^{2q}`, with the face gradients of `u`. -/
@[expose] noncomputable def gradAvg (u : Vec d → ℝ) (q : ℝ) (N : ℕ) : ℝ≥0∞ :=
  (∑ z ∈ (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset,
    ENNReal.ofReal (vecNormSq (cubeFaceGrad (latticePt (-(N : ℤ)) z) (-(N : ℤ)) u)) ^ q) /
      ((finite_cellIndex d (-(N : ℤ)) (-2)).toFinset.card : ℝ≥0∞)

/-- The average over the cells `Q` of `A_*` of scale `-N` of the pair moment of order `p` on `9Q`, divided by
`ℓ(9Q)^p`. -/
@[expose] noncomputable def pairAvg (u : Vec d → ℝ) (p : ℝ) (N : ℕ) : ℝ≥0∞ :=
  (∑ z ∈ (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset, ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) - 2) * p)) *
    Increments.pairMean u p (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2))) /
      ((finite_cellIndex d (-(N : ℤ)) (-2)).toFinset.card : ℝ≥0∞)

/-- The average over the cells `Q` of `A_*` of scale `-N` of `M(9Q; u)^{2q}`. -/
@[expose] noncomputable def oscAvg (u : Vec d → ℝ) (q : ℝ) (N : ℕ) : ℝ≥0∞ :=
  (∑ z ∈ (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset, (ENNReal.ofReal
    (cubeOscillation (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2)) (-(N : ℤ) + 2) u) ^ (2 : ℝ)) ^ q) /
      ((finite_cellIndex d (-(N : ℤ)) (-2)).toFinset.card : ℝ≥0∞)

/-- `A_*` has cells of every scale `-N`, `N ≥ 2`. -/
theorem card_ne_zero {N : ℕ} (hN : 2 ≤ N) :
    ((finite_cellIndex d (-(N : ℤ)) (-2)).toFinset.card : ℝ≥0∞) ≠ 0 := by
  have h : (0 : ℝ) < (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset.card := by rw [card_cells hN]; positivity
  exact_mod_cast h.ne'

/-- For `N ≥ 3` the enlarged cells `9Q` of the cells of `A_*` lie in `D`. -/
theorem enlarged_subset {N : ℕ} (hN : 3 ≤ N) {z : Fin d → ℤ}
    (hz : z ∈ (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset) :
    cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2) ⊆ cube 0 0 :=
  Cells.enlarged_subset_unit (by omega) ((Set.Finite.mem_toFinset _).1 hz)

/-- A cell lies in its enlargement. -/
theorem cell_subset {n : ℤ} (c : Vec d) : cube c n ⊆ cube c (n + 2) := by
  refine Increments.cube_subset_cube_of_norm ?_
  rw [sub_self, norm_zero, zero_add]
  exact div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) zero_le_two

/-- **The gradients from the masses**: the first cell inequality. -/
theorem gradAvg_le {u : Vec d → ℝ} {m : Measure (Vec d)} {A γ q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 3 ≤ N)
    (h1 : ∀ z : Fin d → ℤ, cube (latticePt (-(N : ℤ)) z) (-(N : ℤ)) ⊆ cube 0 0 →
      ENNReal.ofReal (vecNormSq (cubeFaceGrad (latticePt (-(N : ℤ)) z) (-(N : ℤ)) u)) ≤
        ENNReal.ofReal (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * N)) *
          (m (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ))) / volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ))))) :
    gradAvg u q N ≤ ENNReal.ofReal (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * N)) ^ q * massAvg m q N := by
  rw [gradAvg, massAvg, ← mul_div_assoc, Finset.mul_sum]
  refine ENNReal.div_le_div_right (Finset.sum_le_sum fun z hz ↦ ?_) _
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  exact ENNReal.rpow_le_rpow (h1 z ((cell_subset _).trans (enlarged_subset hN hz))) hq.le

/-- The masses of the enlarged cells: the cells with `9Q ⊆ A_*` and the others. -/
theorem exists_enlarged_le (d : ℕ) [NeZero d] : ∃ C : ℝ, 0 < C ∧ ∀ {m : Measure (Vec d)},
    (∀ (n : ℤ) (z : Fin d → ℤ), m (frontier (cube (latticePt n z) n)) = 0) → ∀ {q : ℝ}, 0 < q → q ≤ 1 →
    ∀ {N : ℕ}, 2 ≤ N → ∃ I B : Finset (Fin d → ℤ), Disjoint I B ∧
      I ∪ B = (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset ∧
      (∀ z ∈ I, cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2) ⊆ cube 0 (-2)) ∧
      (∑ z ∈ I, (m (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2)) / volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ)))) ^ q) /
          ((finite_cellIndex d (-(N : ℤ)) (-2)).toFinset.card : ℝ≥0∞) ≤ 9 ^ d * massAvg m q N ∧
      (∑ z ∈ B, (m (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2)) / volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ)))) ^ q) /
          ((finite_cellIndex d (-(N : ℤ)) (-2)).toFinset.card : ℝ≥0∞) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (-((1 - q) * N))) * m Set.univ ^ q := by
  classical
  obtain ⟨C, hC, H⟩ := exists_sum_enlarged_boundary_le d
  refine ⟨C, hC, fun {m} hfr {q} hq hq1 {N} hN ↦ ?_⟩
  set Z := (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset with hZ
  refine ⟨Z.filter fun z ↦ cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2) ⊆ cube 0 (-2),
    Z.filter fun z ↦ ¬cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2) ⊆ cube 0 (-2),
    Finset.disjoint_filter_filter_not _ _ _, Finset.filter_union_filter_not_eq _ _,
    fun z hz ↦ (Finset.mem_filter.1 hz).2, ?_, ?_⟩
  · rw [massAvg, ← mul_div_assoc]
    exact ENNReal.div_le_div_right (sum_enlarged_interior_le hfr hq hq1 _ _ fun z hz ↦ (Finset.mem_filter.1 hz).2) _
  · refine H hfr hq hq1 hN _ fun z hz ↦ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
    exact ⟨by simpa [hZ] using h1, h2⟩

/-- The average of the masses of all enlarged cells. -/
theorem exists_enlargedAvg_le (d : ℕ) [NeZero d] : ∃ C : ℝ, 0 < C ∧ ∀ {m : Measure (Vec d)},
    (∀ (n : ℤ) (z : Fin d → ℤ), m (frontier (cube (latticePt n z) n)) = 0) → ∀ {q : ℝ}, 0 < q → q ≤ 1 →
    ∀ {N : ℕ}, 2 ≤ N →
      (∑ z ∈ (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset,
        (m (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2)) / volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2))) ^ q) /
          ((finite_cellIndex d (-(N : ℤ)) (-2)).toFinset.card : ℝ≥0∞) ≤
        9 ^ d * massAvg m q N + ENNReal.ofReal (C * (3 : ℝ) ^ (-((1 - q) * N))) * m Set.univ ^ q := by
  obtain ⟨C, hC, H⟩ := exists_enlarged_le d
  refine ⟨C, hC, fun {m} hfr {q} hq hq1 {N} hN ↦ ?_⟩
  obtain ⟨I, B, hd, hU, -, h1, h2⟩ := H hfr hq hq1 hN
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← ENNReal.add_div, ← Finset.sum_union hd, hU]
  refine ENNReal.div_le_div_right (Finset.sum_le_sum fun z _ ↦ ENNReal.rpow_le_rpow ?_ hq.le) _
  exact ENNReal.div_le_div_left (measure_mono (cell_subset _)) _

/-- The oscillation as a rescaled deviation. -/
theorem ofReal_cubeOscillation_rpow (u : Vec d → ℝ) (c : Vec d) (n : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (cubeOscillation (cube c n) n u) ^ r = ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * r)) *
      ENNReal.ofReal (normalizedL2On (cube c n) fun x ↦ u x - volumeAverage (cube c n) u) ^ r := by
  rw [cubeOscillation, ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hr,
    ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), Int.cast_neg]

/-- **The increments from the masses.** -/
theorem exists_pairAvg_le (d : ℕ) [NeZero d] : ∃ C : ℝ, 0 < C ∧ ∀ {u : Vec d → ℝ}, Continuous u →
    ∀ {m : Measure (Vec d)}, (∀ (n : ℤ) (z : Fin d → ℤ), m (frontier (cube (latticePt n z) n)) = 0) →
    ∀ {A γ q : ℝ}, 0 ≤ A → 0 ≤ γ → γ ≤ 1 / 4 → 0 < q → q ≤ 1 / 2 → ∀ {N : ℕ}, 3 ≤ N →
      (∀ l : ℕ, N ≤ l → ∀ z : Fin d → ℤ, cube (latticePt (-(l : ℤ)) z) (-(l : ℤ)) ⊆ cube 0 0 →
        ENNReal.ofReal (vecNormSq (cubeFaceGrad (latticePt (-(l : ℤ)) z) (-(l : ℤ)) u)) ≤
          ENNReal.ofReal (A * ((l : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * l)) *
            (m (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) / volume (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))))) →
      pairAvg u (2 * q) N ≤ 2 * (ENNReal.ofReal (C * (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * N))) ^ q *
        (9 ^ d * massAvg m q N + ENNReal.ofReal (C * (3 : ℝ) ^ (-((1 - q) * N))) * m Set.univ ^ q)) := by
  obtain ⟨C₀, hC₀, H₀⟩ := exists_sq_cubeOscillation_le_mass d
  obtain ⟨C₁, hC₁, H₁⟩ := exists_enlargedAvg_le d
  refine ⟨max C₀ C₁, lt_max_of_lt_left hC₀, fun {u} hu {m} hfr {A γ q} hA hγ hγ4 hq hq2 {N} hN h1 ↦ ?_⟩
  have hH := H₁ hfr hq (by linarith) (by omega : 2 ≤ N)
  set K := ENNReal.ofReal (C₀ * (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * N))) ^ q with hK
  have h (z) (hz : z ∈ (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset) :
      ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) - 2) * (2 * q))) *
        Increments.pairMean u (2 * q) (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2)) ≤ 2 * (K *
          (m (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2)) / volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2))) ^ q) := by
    refine (mul_le_mul' le_rfl (pairMean_le hu _ _ (by linarith : 0 < 2 * q) (by linarith))).trans ?_
    rw [mul_left_comm, show ((N : ℝ) - 2) * (2 * q) = -((-(N : ℤ) + 2 : ℤ) : ℝ) * (2 * q) by push_cast; ring,
      ← ofReal_cubeOscillation_rpow u _ _ (by linarith : 0 ≤ 2 * q), ENNReal.rpow_mul,
      ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (H₀ hu m hA hγ hγ4 N 2 z (enlarged_subset hN hz) h1) hq.le)
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum h) _).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_assoc, mul_div_assoc]
  calc _ ≤ 2 * (K * (9 ^ d * massAvg m q N + ENNReal.ofReal (C₁ * (3 : ℝ) ^ (-((1 - q) * N))) * m Set.univ ^ q)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hH)
    _ ≤ _ := by
        rw [hK]
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _

/-- The masses from the oscillations: the second cell inequality. -/
theorem massAvg_le_oscAvg {u : Vec d → ℝ} {m : Measure (Vec d)} {A γ q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 3 ≤ N)
    (h2 : ∀ z : Fin d → ℤ, cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2) ⊆ cube 0 0 →
      m (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ))) / volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ))) ≤
        ENNReal.ofReal (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * N))) * ENNReal.ofReal
          (cubeOscillation (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2)) (-(N : ℤ) + 2) u) ^ (2 : ℝ)) :
    massAvg m q N ≤ ENNReal.ofReal (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * N))) ^ q * oscAvg u q N := by
  rw [oscAvg, massAvg, ← mul_div_assoc, Finset.mul_sum]
  refine ENNReal.div_le_div_right (Finset.sum_le_sum fun z hz ↦ ?_) _
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  exact ENNReal.rpow_le_rpow (h2 z (enlarged_subset hN hz)) hq.le

end ScalarMultifractal.Points
