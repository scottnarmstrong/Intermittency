module

public import AnomalousScaling.Model.Core.Facts
public import MatrixChaos.Frozen.Defs.partitionExponent
public import ScalarMultifractal.Cells.Family
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
import AnomalousScaling.TwoLevel.Defs.Box
import ScalarMultifractal.Cells.Cover

/-! # Masses of cells and the normalizations of `E_N(q)` and `T_N(q; μ, V)` (Section 2)

Source: `sections/01-setting.tex:15-35`. If the faces of the cells are null, the mass of `V` is the
sum of the masses of its cells. The average `E_N(q) = ⨍_{Q ∈ 𝒞_{-N}(V)} (μ(Q)/|Q|)^q` is
`3^{d(N(q-1) - k)} ∑_Q μ(Q)^q` for `V` of scale `k`, that is,
`N⁻¹ log₃ E_N(q) = d(q - 1) - dk/N - T_N(q; μ, V)`. -/

public section

open MeasureTheory Homogenization AnomalousScaling MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Cells

variable {d : ℕ}

/-- The volume of a cube of side `3^n`. -/
theorem volume_cube_eq_ofReal (c : Vec d) (n : ℤ) :
    volume (cube c n) = ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * n)) := by
  rw [← ENNReal.ofReal_toReal (volume_cube_lt_top c n).ne, TwoLevel.chain_volume_cube, mul_comm,
    Real.rpow_mul (by norm_num), Real.rpow_intCast, Real.rpow_natCast]

/-- **Conservation of mass**: the mass of `V` is the sum over its cells, if their faces are null. -/
theorem measure_cube_eq_sum (μ : Measure (Vec d)) (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k)
    (hfr : ∀ Q ∈ cubeCells z k n h, μ (frontier Q) = 0) :
    μ (cube (latticePt k z) k) = ∑ Q ∈ cubeCells z k n h, μ Q := by
  have hU := measure_biUnion_finset (μ := μ) (pairwiseDisjoint_cubeCells z k n h)
    (cubeCells_measurableSet z k n h)
  simp only [id] at hU
  rw [← hU]
  refine (measure_eq_measure_of_null_sdiff
    (Set.iUnion₂_subset fun Q (hQ : Q ∈ cubeCells z k n h) ↦ subset_of_mem_cubeCells hQ) ?_).symm
  exact measure_mono_null (sdiff_cubeCells_subset_frontier z k n h)
    ((measure_biUnion_null_iff (cubeCells z k n h).countable_toSet).2 hfr)

/-- **The normalization of `E_N(q)`** (e.setting.EGJ): for `V` of scale `k` and cells of scale `n`,
the average of `(m(Q)/|Q|)^q` is `3^{d(n(1-q) - k)} ∑_Q m(Q)^q`. -/
theorem cellDensityAvg_eq (m : Set (Vec d) → ℝ≥0∞) (q : ℝ) (hq : 0 < q) (z : Fin d → ℤ) (k n : ℤ)
    (h : n ≤ k) :
    cellDensityAvg m q hq z k n h =
      ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * (n * (1 - q) - k))) *
        ∑ Q ∈ cubeCells z k n h, m Q ^ q := by
  have h3 : (0 : ℝ) < 3 := three_pos
  have hcard : ((cubeCells z k n h).card : ℝ≥0∞) =
      ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * (k - n))) := by
    have hkn : ((k - n).toNat : ℝ) = k - n := by exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.2 h)
    rw [card_cubeCells, ← ENNReal.ofReal_natCast, ← hkn]
    push_cast
    rw [← Nat.cast_mul, Real.rpow_natCast]
  have hcell : ∀ Q ∈ cubeCells z k n h, (m Q / volume Q) ^ q =
      m Q ^ q * ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℝ) * n * q))) := by
    intro Q hQ
    obtain ⟨y, -, rfl⟩ := mem_cubeCells.1 hQ
    rw [ENNReal.div_rpow_of_nonneg _ _ hq.le, volume_cube_eq_ofReal,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h3 _), ← Real.rpow_mul h3.le,
      Real.rpow_neg h3.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos h3 _), div_eq_mul_inv]
  rw [cellDensityAvg, Finset.sum_congr rfl hcell, ← Finset.sum_mul, hcard, div_eq_mul_inv,
    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos h3 _), ← Real.rpow_neg h3.le, mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos h3 _).le, ← Real.rpow_add h3, mul_comm]
  congr 3
  ring

/-- At the order one `E_N(1) = μ(V)/|V|` at every depth. -/
theorem cellDensityAvg_one (μ : Measure (Vec d)) (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k)
    (hfr : ∀ Q ∈ cubeCells z k n h, μ (frontier Q) = 0) :
    cellDensityAvg μ 1 one_pos z k n h =
      μ (cube (latticePt k z) k) / volume (cube (latticePt k z) k) := by
  simp only [cellDensityAvg_eq, ENNReal.rpow_one, ← measure_cube_eq_sum μ z k n h hfr]
  rw [volume_cube_eq_ofReal, div_eq_mul_inv, mul_comm,
    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos three_pos _), ← Real.rpow_neg three_pos.le]
  congr 3
  ring

/-- **`E_N(q)` and the partition exponent**: `N⁻¹ log₃ E_N(q) = d(q - 1) - dk/N - T_N(q; μ, V)` for
`V` of scale `k`. -/
theorem log_cellDensityAvg (μ : Measure (Vec d)) (q : ℝ) (hq : 0 < q) (z : Fin d → ℤ) (k : ℤ)
    (N : ℕ) (hN : 0 < N) (h : -(N : ℤ) ≤ k) :
    ENNReal.log (cellDensityAvg μ q hq z k (-(N : ℤ)) h) * ((((N : ℝ) * Real.log 3)⁻¹ : ℝ) : EReal) =
      ((d * (q - 1) - d * k / N : ℝ) : EReal) -
        partitionExponent μ q (cubeCells z k (-(N : ℤ)) h) N hN hq.ne' (cubeCells_nonempty _ _ _ _)
          (cubeCells_measurableSet _ _ _ _) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hc : (0 : ℝ) < ((N : ℝ) * Real.log 3)⁻¹ := by positivity
  rw [cellDensityAvg_eq, ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (by positivity),
    Real.log_rpow three_pos, partitionExponent, EReal.div_eq_inv_mul, ← EReal.coe_inv, mul_neg,
    sub_eq_add_neg (_ : EReal), neg_neg, mul_comm, EReal.left_distrib_of_nonneg_of_ne_top (by exact_mod_cast hc.le)
      (EReal.coe_ne_top _), ← EReal.coe_mul]
  congr 2
  push_cast
  field_simp
  ring

end ScalarMultifractal.Cells
