module

public import ScalarMultifractal.Points.Similarity.OneScale
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Corollaries.DissPair.Avg
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Increments.Cells
import ScalarMultifractal.Increments.Upper
import ScalarMultifractal.Points.Similarity.CellOscillation
import ScalarMultifractal.Points.Similarity.Neighbours
import ScalarMultifractal.Points.Similarity.PairMoment

/-!
# The masses of one realization from its gradients and its increments

Source: `sections/08-points.tex:45-56` (Steps 3 to 5 of the proof of Proposition 8.1). The masses at the scale `-N`
are bounded by the gradients at the scale `-(N + k)`, and by the increments at the scale `-N`, up to a multiple of the
masses which decays like `3^{-qk}` and the contribution of the boundary cells.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_nonneg)
open scoped ENNReal

namespace ScalarMultifractal.Points

variable {d : ℕ}

/-- The mean of the densities of the subcubes of scale `l` is at most the density of the cube. -/
private theorem mean_density_le (m : Measure (Vec d)) (c : Vec d) {l n : ℤ} (hln : l ≤ n) :
    ((finite_cellIndex d l n).toFinset.card : ℝ≥0∞)⁻¹ * ∑ y ∈ (finite_cellIndex d l n).toFinset,
      m (cube (c + latticePt l y) l) / volume (cube (c + latticePt l y) l) ≤ m (cube c n) / volume (cube c n) := by
  set S := (finite_cellIndex d l n).toFinset with hS
  have hvolS : volume (cube c n) = (S.card : ℝ≥0∞) * volume (cube c l) := by
    rw [hS, ← Set.ncard_eq_toFinset_card _ (finite_cellIndex d l n), Increments.volume_cube_eq_ncard_mul hln c,
      Increments.volume_cube_eq 0 c l]
  have hS0 : (S.card : ℝ≥0∞) ≠ 0 := fun h ↦ (volume_cube_pos c n).ne' (by rw [hvolS, h, zero_mul])
  obtain ⟨hdisj, hin, -⟩ := cube_cellPartition hln c
  have hmem {y : Fin d → ℤ} (hy : y ∈ (S : Set (Fin d → ℤ))) : y ∈ cellIndex d l n := by simpa [hS] using hy
  have hdisj' : (S : Set (Fin d → ℤ)).PairwiseDisjoint fun y ↦ cube (c + latticePt l y) l :=
    fun y hy z hz hne ↦ hdisj (hmem hy) (hmem hz) hne
  have hle : ∑ y ∈ S, m (cube (c + latticePt l y) l) ≤ m (cube c n) := by
    rw [← measure_biUnion_finset hdisj' fun y _ ↦ measurableSet_cube _ _]
    exact measure_mono (Set.iUnion₂_subset fun y hy ↦ hin y (hmem hy))
  rw [Finset.sum_congr rfl fun y _ ↦ by rw [Increments.volume_cube_eq (c + latticePt l y) c l, div_eq_mul_inv],
    ← Finset.sum_mul, mul_left_comm, div_eq_mul_inv, hvolS, ENNReal.mul_inv (Or.inl hS0) (Or.inl (ENNReal.natCast_ne_top _))]
  gcongr

/-- The powers of three in the comparison of the scales `-N` and `-(N + k)`. -/
private theorem weight_le {A C₀ γ : ℝ} (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hγ4 : γ ≤ 1 / 4) (N k : ℕ) {n l : ℤ}
    (hn : n = -(N : ℤ) + 2) (hl : l = -((N + k : ℕ) : ℤ)) :
    (3 : ℝ) ^ (-(n : ℝ) * 2) * ((3 : ℝ) ^ (2 * (l : ℝ)) *
      (C₀ * (A * (((N + k : ℕ) : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * ((N + k : ℕ) : ℝ))))) ≤
      C₀ * (A * ((N : ℝ) + k + 3) ^ 24 * (3 : ℝ) ^ (γ * N) * (3 : ℝ) ^ (-(k : ℝ))) := by
  have hk := mul_le_mul_of_nonneg_right hγ4 (Nat.cast_nonneg (α := ℝ) k)
  have e : (3 : ℝ) ^ (-(n : ℝ) * 2) * ((3 : ℝ) ^ (2 * (l : ℝ)) * (3 : ℝ) ^ (γ * ((N + k : ℕ) : ℝ))) ≤
      (3 : ℝ) ^ (γ * N) * (3 : ℝ) ^ (-(k : ℝ)) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [hn, hl]
    push_cast
    linarith
  rw [Nat.cast_add] at e ⊢
  have hY : 0 ≤ C₀ * (A * ((N : ℝ) + k + 3) ^ 24) := by positivity
  calc _ = C₀ * (A * ((N : ℝ) + k + 3) ^ 24) * ((3 : ℝ) ^ (-(n : ℝ) * 2) * ((3 : ℝ) ^ (2 * (l : ℝ)) *
        (3 : ℝ) ^ (γ * ((N : ℝ) + k)))) := by
        generalize ((N : ℝ) + k + 3) ^ 24 = Y
        ring
    _ ≤ C₀ * (A * ((N : ℝ) + k + 3) ^ 24) * ((3 : ℝ) ^ (γ * N) * (3 : ℝ) ^ (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left e hY
    _ = _ := by
        generalize ((N : ℝ) + k + 3) ^ 24 = Y
        ring

/-- **The oscillation of one enlarged cell from its pair moment.** -/
private theorem exists_osc_le_pair (d : ℕ) [NeZero d] : ∃ C : ℝ, 0 < C ∧ ∀ {u : Vec d → ℝ}, Continuous u →
    ∀ (m : Measure (Vec d)) {A γ q : ℝ}, 0 ≤ A → 0 ≤ γ → γ ≤ 1 / 4 → 0 < q → q ≤ 1 / 2 → ∀ (N k : ℕ) (z : Fin d → ℤ),
      cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2) ⊆ cube 0 0 →
      (∀ l : ℕ, N + k ≤ l → ∀ z : Fin d → ℤ, cube (latticePt (-(l : ℤ)) z) (-(l : ℤ)) ⊆ cube 0 0 →
        ENNReal.ofReal (vecNormSq (cubeFaceGrad (latticePt (-(l : ℤ)) z) (-(l : ℤ)) u)) ≤
          ENNReal.ofReal (A * ((l : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * l)) *
            (m (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) / volume (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))))) →
      (ENNReal.ofReal (cubeOscillation (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2)) (-(N : ℤ) + 2) u) ^ (2 : ℝ)) ^ q ≤
        (2 * (3 ^ (2 : ℝ) * (1 + 3 ^ (2 / (2 * q))))) ^ q *
          (ENNReal.ofReal ((3 : ℝ) ^ (2 * ((d : ℝ) * (k + 2)))) * (ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) - 2) * (2 * q))) *
            Increments.pairMean u (2 * q) (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2))) +
          ENNReal.ofReal (C * (A * ((N : ℝ) + k + 3) ^ 24 * (3 : ℝ) ^ (γ * N) * (3 : ℝ) ^ (-(k : ℝ)))) ^ q *
            (m (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2)) /
              volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2))) ^ q) := by
  obtain ⟨C₀, hC₀, H₀⟩ := exists_sq_cubeOscillation_le_mass d
  refine ⟨C₀, hC₀, fun {u} hu m {A γ q} hA hγ hγ4 hq hq2 N k z hV h1 ↦ ?_⟩
  set c := latticePt (-(N : ℤ)) z with hc
  set n : ℤ := -(N : ℤ) + 2 with hn
  set l : ℤ := -((N + k : ℕ) : ℤ) with hl
  have hln : l ≤ n := by omega
  set S := (finite_cellIndex d l n).toFinset with hS
  set L := Increments.pairMean u (2 * q) (cube c n) with hL
  set X := m (cube c n) / volume (cube c n) with hX
  set dev : Vec d → ℤ → ℝ≥0∞ := fun c n ↦
    ENNReal.ofReal (normalizedL2On (cube c n) fun x ↦ u x - volumeAverage (cube c n) u) with hdev
  -- the number of subcubes
  have hcard : (S.card : ℝ≥0∞) = ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * (k + 2))) := by
    have h := Cells.card_cubeCells (d := d) 0 n l hln
    rw [Finset.card_eq_sum_ones, Cells.sum_cubeCells, ← Finset.card_eq_sum_ones] at h
    rw [hS, h, ← ENNReal.ofReal_natCast, show (n - l).toNat = k + 2 by omega, Nat.cast_pow, ← Real.rpow_natCast]
    push_cast
    rfl
  -- the deviations on the subcubes
  set a : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (2 * (l : ℝ))) *
    ENNReal.ofReal (C₀ * (A * (((N + k : ℕ) : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * ((N + k : ℕ) : ℝ)))) with ha
  have hsub (y : Fin d → ℤ) (hy : y ∈ S) : dev (c + latticePt l y) l ^ (2 : ℝ) ≤
      a * (m (cube (c + latticePt l y) l) / volume (cube (c + latticePt l y) l)) := by
    have hVy : cube (c + latticePt l y) l ⊆ cube 0 0 :=
      ((cube_cellPartition hln c).2.1 y (by simpa [hS] using hy)).trans hV
    have e := Cells.latticePt_add_latticePt (n := l) (k := -(N : ℤ)) (by omega) z y
    rw [← hc] at e
    rw [e] at hVy ⊢
    have h := H₀ hu m hA hγ hγ4 (N + k) 0 _ (by simpa only [Nat.cast_zero, add_zero] using hVy) h1
    simp only [Nat.cast_zero, add_zero] at h
    rw [← hl, ofReal_cubeOscillation_rpow u _ _ zero_le_two] at h
    rw [ha, mul_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
      show 2 * (l : ℝ) + -(l : ℝ) * 2 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have hmean : (S.card : ℝ≥0∞)⁻¹ * ∑ y ∈ S, dev (c + latticePt l y) l ^ (2 : ℝ) ≤ a * X := by
    refine le_trans ?_ (mul_le_mul_right (mean_density_le m c hln) a)
    rw [← hS, mul_left_comm]
    exact mul_le_mul' le_rfl ((Finset.sum_le_sum hsub).trans_eq (Finset.mul_sum _ _ _).symm)
  have hmain := sq_deviation_le hu c hln (by linarith : 0 < 2 * q) (by linarith)
  rw [← hS, ← hL] at hmain
  set K : ℝ≥0∞ := 2 * (3 ^ (2 : ℝ) * (1 + 3 ^ (2 / (2 * q)))) with hK
  have hosc : ENNReal.ofReal (cubeOscillation (cube c n) n u) ^ (2 : ℝ) ≤
      K * (ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * 2)) * ((S.card : ℝ≥0∞) ^ 2 * L) ^ (2 / (2 * q)) +
        ENNReal.ofReal (C₀ * (A * ((N : ℝ) + k + 3) ^ 24 * (3 : ℝ) ^ (γ * N) * (3 : ℝ) ^ (-(k : ℝ)))) * X) := by
    rw [ofReal_cubeOscillation_rpow u _ _ zero_le_two]
    calc _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * 2)) * (K * (((S.card : ℝ≥0∞) ^ 2 * L) ^ (2 / (2 * q)) + a * X)) :=
          mul_le_mul' le_rfl (hmain.trans (mul_le_mul' le_rfl (add_le_add le_rfl hmean)))
      _ = K * (ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * 2)) * ((S.card : ℝ≥0∞) ^ 2 * L) ^ (2 / (2 * q)) +
            (ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * 2)) * a) * X) := by ring
      _ ≤ _ := by
          gcongr
          rw [ha, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          exact weight_le hA hC₀.le hγ4 N k hn hl
  refine (ENNReal.rpow_le_rpow hosc hq.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  refine mul_le_mul' le_rfl ((ENNReal.rpow_add_le_add_rpow _ _ hq.le (by linarith)).trans (le_of_eq ?_))
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul,
    show 2 / (2 * q) * q = 1 by field_simp, ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos (by positivity),
    ← Real.rpow_mul (by norm_num), hcard, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), show -(n : ℝ) * 2 * q = ((N : ℝ) - 2) * (2 * q) by rw [hn]; push_cast; ring,
    show (d : ℝ) * (k + 2) * ((2 : ℕ) : ℝ) = 2 * ((d : ℝ) * (k + 2)) by push_cast; ring]
  ring

/-- **The masses from the increments.** The constant depends on the dimension and `q`. -/
theorem exists_massAvg_le_pair (d : ℕ) [NeZero d] {q : ℝ} (hq : 0 < q) (hq2 : q ≤ 1 / 2) : ∃ C : ℝ, 0 < C ∧
    ∀ {u : Vec d → ℝ}, Continuous u → ∀ {m : Measure (Vec d)},
    (∀ (n : ℤ) (z : Fin d → ℤ), m (frontier (cube (latticePt n z) n)) = 0) →
    ∀ {A γ : ℝ}, 0 ≤ A → 0 ≤ γ → γ ≤ 1 / 4 → ∀ {N : ℕ}, 3 ≤ N → ∀ k : ℕ,
      (∀ l : ℕ, N + k ≤ l → ∀ z : Fin d → ℤ, cube (latticePt (-(l : ℤ)) z) (-(l : ℤ)) ⊆ cube 0 0 →
        ENNReal.ofReal (vecNormSq (cubeFaceGrad (latticePt (-(l : ℤ)) z) (-(l : ℤ)) u)) ≤
          ENNReal.ofReal (A * ((l : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * l)) *
            (m (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) / volume (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))))) →
      (∀ z : Fin d → ℤ, cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2) ⊆ cube 0 0 →
        m (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ))) / volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ))) ≤
          ENNReal.ofReal (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * N))) * ENNReal.ofReal
            (cubeOscillation (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2)) (-(N : ℤ) + 2) u) ^ (2 : ℝ)) →
      massAvg m q N ≤ ENNReal.ofReal (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * N))) ^ q * (ENNReal.ofReal C *
        (ENNReal.ofReal ((3 : ℝ) ^ (2 * ((d : ℝ) * (k + 2)))) * pairAvg u (2 * q) N +
          ENNReal.ofReal (C * (A * ((N : ℝ) + k + 3) ^ 24 * (3 : ℝ) ^ (γ * N) * (3 : ℝ) ^ (-(k : ℝ)))) ^ q *
            (9 ^ d * massAvg m q N + ENNReal.ofReal (C * (3 : ℝ) ^ (-((1 - q) * N))) * m Set.univ ^ q))) := by
  obtain ⟨C₀, hC₀, H₀⟩ := exists_osc_le_pair d
  obtain ⟨C₁, hC₁, H₁⟩ := exists_enlargedAvg_le d
  set K : ℝ≥0∞ := (2 * (3 ^ (2 : ℝ) * (1 + 3 ^ (2 / (2 * q))))) ^ q with hK
  have hKt : K ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg hq.le ?_
    finiteness
  refine ⟨max K.toReal (max C₀ C₁), lt_max_of_lt_right (lt_max_of_lt_left hC₀),
    fun {u} hu {m} hfr {A γ} hA hγ hγ4 {N} hN k h1 h2 ↦ ?_⟩
  refine (massAvg_le_oscAvg hq hN h2).trans (mul_le_mul' le_rfl ?_)
  set Z := (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset with hZ
  set a := ENNReal.ofReal ((3 : ℝ) ^ (2 * ((d : ℝ) * (k + 2)))) with ha
  set b := ENNReal.ofReal (C₀ * (A * ((N : ℝ) + k + 3) ^ 24 * (3 : ℝ) ^ (γ * N) * (3 : ℝ) ^ (-(k : ℝ)))) ^ q with hb
  calc oscAvg u q N ≤ (∑ z ∈ Z, K * (a * (ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) - 2) * (2 * q))) *
          Increments.pairMean u (2 * q) (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2))) +
          b * (m (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2)) /
              volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2))) ^ q)) / (Z.card : ℝ≥0∞) :=
        ENNReal.div_le_div_right (Finset.sum_le_sum fun z hz ↦
          H₀ hu m hA hγ hγ4 hq hq2 N k z (enlarged_subset hN hz) h1) _
    _ = K * (a * pairAvg u (2 * q) N + b * ((∑ z ∈ Z, (m (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2)) /
              volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2))) ^ q) / (Z.card : ℝ≥0∞))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum _ _ a, ← Finset.mul_sum _ _ b, pairAvg, ← hZ]
        simp only [div_eq_mul_inv]
        ring
    _ ≤ _ := by
        have hKC : K ≤ ENNReal.ofReal (max K.toReal (max C₀ C₁)) :=
          (ENNReal.ofReal_toReal hKt).ge.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        refine mul_le_mul' hKC (add_le_add le_rfl (mul_le_mul' ?_ ((H₁ hfr hq (by linarith) (by omega)).trans ?_)))
        · rw [hb]
          gcongr
          exact (le_max_left _ _).trans (le_max_right _ _)
        · gcongr
          exact (le_max_right _ _).trans (le_max_right _ _)

/-- **The masses from the gradients at a finer scale.** The constant depends only on `d` and `q`. -/
theorem exists_massAvg_le_grad (d : ℕ) [NeZero d] {q : ℝ} (hq : 0 < q) (hq2 : q ≤ 1 / 2) : ∃ C : ℝ, 0 < C ∧
    ∀ {u : Vec d → ℝ}, Continuous u → ∀ {m : Measure (Vec d)},
    (∀ (n : ℤ) (z : Fin d → ℤ), m (frontier (cube (latticePt n z) n)) = 0) →
    ∀ {A γ : ℝ}, 0 ≤ A → 0 ≤ γ → γ ≤ 1 / 4 → ∀ {N : ℕ}, 3 ≤ N → ∀ k : ℕ,
      (∀ l : ℕ, N + k ≤ l → ∀ z : Fin d → ℤ, cube (latticePt (-(l : ℤ)) z) (-(l : ℤ)) ⊆ cube 0 0 →
        ENNReal.ofReal (vecNormSq (cubeFaceGrad (latticePt (-(l : ℤ)) z) (-(l : ℤ)) u)) ≤
          ENNReal.ofReal (A * ((l : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * l)) *
            (m (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) / volume (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))))) →
      (∀ z : Fin d → ℤ, cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2) ⊆ cube 0 0 →
        m (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ))) / volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ))) ≤
          ENNReal.ofReal (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * N))) * ENNReal.ofReal
            (cubeOscillation (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2)) (-(N : ℤ) + 2) u) ^ (2 : ℝ)) →
      massAvg m q N ≤ ENNReal.ofReal (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * N))) ^ q * (ENNReal.ofReal C *
        (ENNReal.ofReal ((3 : ℝ) ^ (2 * ((d : ℝ) * (k + 2)))) * gradAvg u q (N + k) +
          ENNReal.ofReal (C * (A * ((N : ℝ) + k + 3) ^ 24 * (3 : ℝ) ^ (γ * N) * (3 : ℝ) ^ (-(k : ℝ)))) ^ q *
            (9 ^ d * massAvg m q N + ENNReal.ofReal (C * (3 : ℝ) ^ (-((1 - q) * N))) * m Set.univ ^ q))) +
          ENNReal.ofReal (C * (3 : ℝ) ^ (-((1 - q) * N))) * m Set.univ ^ q := by
  obtain ⟨C₀, hC₀, H₀⟩ := exists_sq_cubeOscillation_le d
  obtain ⟨C₁, hC₁, H₁⟩ := exists_enlarged_le d
  set C := max (C₀ ^ q) (max 1 C₁) with hC
  have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨C, zero_lt_one.trans_le hC1, fun {u} hu {m} hfr {A γ} hA hγ hγ4 {N} hN k h1 h2 ↦ ?_⟩
  obtain ⟨I, B, hdisj, hU, hI, hI', hB'⟩ := H₁ hfr hq (by linarith) (by omega : 2 ≤ N)
  set Z := (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset with hZ
  set T := ENNReal.ofReal (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * N))) ^ q with hT
  set b := ENNReal.ofReal (C * (A * ((N : ℝ) + k + 3) ^ 24 * (3 : ℝ) ^ (γ * N) * (3 : ℝ) ^ (-(k : ℝ)))) ^ q with hb
  set bd := ENNReal.ofReal (C * (3 : ℝ) ^ (-((1 - q) * N))) * m Set.univ ^ q with hbd
  set V : (Fin d → ℤ) → ℝ≥0∞ := fun z ↦
    (m (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2)) / volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ)))) ^ q with hV
  set Mo : (Fin d → ℤ) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (exoscMoment u (latticePt (-(N : ℤ)) z) (-(N : ℤ) + (2 : ℕ)) 2 (k + 2)) ^ q with hMo
  have hIZ : I ⊆ Z := hU ▸ Finset.subset_union_left
  have hbdry : (∑ z ∈ B, V z) / (Z.card : ℝ≥0∞) ≤ bd := by
    refine hB'.trans ?_
    rw [hbd]
    gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)
  -- one cell
  have hcell (z : Fin d → ℤ) (hz : z ∈ I) :
      (m (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ))) / volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ)))) ^ q ≤
        T * (ENNReal.ofReal C * (Mo z + b * V z)) := by
    have hD := enlarged_subset hN (hIZ hz)
    have h := H₀ hu m hA hγ hγ4 N 2 k z hD h1
    have h' := ENNReal.rpow_le_rpow h hq.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le] at h'
    refine (ENNReal.rpow_le_rpow (h2 z hD) hq.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    refine mul_le_mul' le_rfl (h'.trans (mul_le_mul' ?_ ((ENNReal.rpow_add_le_add_rpow _ _ hq.le (by linarith)).trans
      (add_le_add le_rfl ?_))))
    · rw [ENNReal.ofReal_rpow_of_pos hC₀]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      refine mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hq.le)
        (ENNReal.rpow_le_rpow (ENNReal.div_le_div_left (measure_mono (cell_subset _)) _) hq.le)
      have hk0 := Nat.cast_nonneg (α := ℝ) k
      calc A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * N) * (3 : ℝ) ^ (-(k : ℝ))
          ≤ 1 * (A * ((N : ℝ) + k + 3) ^ 24 * (3 : ℝ) ^ (γ * N) * (3 : ℝ) ^ (-(k : ℝ))) := by
            rw [one_mul]
            gcongr
            linarith
        _ ≤ _ := by gcongr
  -- the gradients
  have hgrad : (∑ z ∈ I, Mo z) / (Z.card : ℝ≥0∞) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (2 * ((d : ℝ) * (k + 2)))) * gradAvg u q (N + k) := by
    have h := sum_moment_rpow_le u hq (by linarith) N k I hI
    set Z' := (finite_cellIndex d (-((N + k : ℕ) : ℤ)) (-2)).toFinset with hZ'
    have hZ0 : (Z.card : ℝ≥0∞) ≠ 0 := card_ne_zero (by omega)
    have hZ0' : (Z'.card : ℝ≥0∞) ≠ 0 := card_ne_zero (by omega)
    have hcc : (Z'.card : ℝ≥0∞) = ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * k)) * Z.card := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        card_cells (by omega), card_cells (by omega), ← Real.rpow_add (by norm_num)]
      congr 2
      push_cast
      ring
    rw [ENNReal.div_le_iff hZ0 (ENNReal.natCast_ne_top _)]
    refine h.trans ?_
    rw [gradAvg, ← hZ', ENNReal.div_eq_inv_mul]
    set G := ∑ y ∈ Z', ENNReal.ofReal
      (vecNormSq (cubeFaceGrad (latticePt (-((N + k : ℕ) : ℤ)) y) (-((N + k : ℕ) : ℤ)) u)) ^ q
    calc ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * (k + 2))) * G
        = ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * (k + 2))) * ((Z'.card : ℝ≥0∞) * (Z'.card : ℝ≥0∞)⁻¹) * G := by
          rw [ENNReal.mul_inv_cancel hZ0' (ENNReal.natCast_ne_top _), mul_one]
      _ = (ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * (k + 2))) * ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * k))) *
            ((Z'.card : ℝ≥0∞)⁻¹ * G) * Z.card := by
          have e : ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * (k + 2))) * ((Z'.card : ℝ≥0∞) * (Z'.card : ℝ≥0∞)⁻¹) * G =
              ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * (k + 2))) *
                (ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * k)) * Z.card * (Z'.card : ℝ≥0∞)⁻¹) * G := by rw [← hcc]
          rw [e]
          ring
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
          gcongr
          · norm_num
          · nlinarith [Nat.cast_nonneg (α := ℝ) d]
  rw [massAvg, ← hZ]
  conv_lhs => rw [← hU, Finset.sum_union hdisj, ENNReal.add_div, hU]
  refine add_le_add ?_ ((ENNReal.div_le_div_right (Finset.sum_le_sum fun z _ ↦
    ENNReal.rpow_le_rpow (ENNReal.div_le_div_right (measure_mono (cell_subset _)) _) hq.le) _).trans hbdry)
  calc _ ≤ (∑ z ∈ I, T * (ENNReal.ofReal C * (Mo z + b * V z))) / (Z.card : ℝ≥0∞) :=
        ENNReal.div_le_div_right (Finset.sum_le_sum hcell) _
    _ = T * (ENNReal.ofReal C * ((∑ z ∈ I, Mo z) / (Z.card : ℝ≥0∞) + b * ((∑ z ∈ I, V z) / (Z.card : ℝ≥0∞)))) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [div_eq_mul_inv]
        ring
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add hgrad (mul_le_mul' le_rfl ?_)))
        exact hI'.trans le_self_add

end ScalarMultifractal.Points
