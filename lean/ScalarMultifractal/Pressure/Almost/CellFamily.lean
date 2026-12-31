module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import QuenchedIntermittency.Lower.Cells.Index
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Pressure.Almost.PowerAverage
public import MatrixChaos.Frozen.Defs.partitionExponent
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Quenched.Cells
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Cells.Mass

/-!
# Averages over the cells of a cube, as power averages

The averages in Theorem 3.6(b) of *The multifractal structure* over the cells of scale `n` of `V = 3^k z + □_k`: a
function of the centre of the cell becomes a function on the finite family `cubeCells z k n` of sets, so that one
lemma compares every subcube with `A_*`; and the limit of `N⁻¹ log₃ E_N(q)` is translated into the limit of the
partition exponent `T_N(q)`
(end of Step 3 of the proof, `sections/06-pressure.tex:168`).
-/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling QuenchedIntermittency MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Almost

variable {d : ℕ}

/-- The function on sets whose value on the cell of scale `n` with the centre `c = 3^n y` is `G c`. -/
@[expose] noncomputable def cellFun (n : ℤ) (G : Vec d → ℝ) : Set (Vec d) → ℝ≥0∞ :=
  Function.extend (fun y : Fin d → ℤ ↦ cube (latticePt n y) n) (fun y ↦ ENNReal.ofReal (G (latticePt n y))) 0

theorem cellFun_cube (n : ℤ) (G : Vec d → ℝ) (y : Fin d → ℤ) :
    cellFun n G (cube (latticePt n y) n) = ENNReal.ofReal (G (latticePt n y)) :=
  (Cells.cube_latticePt_injective n).extend_apply _ _ y

/-- The average over the cells of `V`, with the cells labelled by their positions in `V`. -/
theorem powerAvg_cellFun (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k) {G : Vec d → ℝ} (hG : ∀ c, 0 ≤ G c) {p : ℝ}
    (hp : 0 ≤ p) :
    powerAvg (cubeCells z k n h) (cellFun n G) p =
      ENNReal.ofReal (cellAvg (cellIndex d n k) fun y ↦ G (latticePt k z + latticePt n y) ^ p) := by
  have hS := finite_cellIndex d n k
  have hc : (cubeCells z k n h).card = (cellIndex d n k).ncard := by
    rw [Finset.card_eq_sum_ones, Cells.sum_cubeCells, ← Finset.card_eq_sum_ones, ← Set.ncard_eq_toFinset_card _ hS]
  have hpos : (0 : ℝ) < (cellIndex d n k).ncard := by
    rw [← hc]
    exact_mod_cast (cubeCells_nonempty _ _ _ _).card_pos
  rw [IntermittentField.quenched_cellAvg_eq hS (fun y ↦ G (latticePt k z + latticePt n y) ^ p),
    ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦ Real.rpow_nonneg (hG _) p, powerAvg, hc, Cells.sum_cubeCells]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← latticePt_add_lowShift h, cellFun_cube, ENNReal.ofReal_rpow_of_nonneg (hG _) hp]

/-- The average over the cells of `V`, with the cells labelled by their lattice points. -/
theorem powerAvg_cellFun_lowCellsOf (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k) {G : Vec d → ℝ} (hG : ∀ c, 0 ≤ G c) {p : ℝ}
    (hp : 0 ≤ p) :
    powerAvg (cubeCells z k n h) (cellFun n G) p =
      ENNReal.ofReal (cellAvg (lowCellsOf n k z) fun y ↦ G (latticePt n y) ^ p) := by
  rw [powerAvg_cellFun z k n h hG hp]
  congr 1
  rw [IntermittentField.quenched_cellAvg_eq (finite_cellIndex d n k) (fun y ↦ G (latticePt k z + latticePt n y) ^ p),
    IntermittentField.quenched_cellAvg_eq (lowCellsOf_finite h z) (fun y ↦ G (latticePt n y) ^ p), lowCellsOf_ncard h,
    ← finsum_mem_eq_finite_toFinset_sum _ (finite_cellIndex d n k),
    ← finsum_mem_eq_finite_toFinset_sum _ (lowCellsOf_finite h z), lowCellsOf_eq_image h,
    finsum_mem_image fun x _ y _ hxy ↦ add_right_cancel hxy]
  simp only [latticePt_add_lowShift h]

/-- The average over the cells of a cube `U ⊆ V` is at most a constant, independent of the scale of the cells, times the
average over the cells of `V`. -/
theorem powerAvg_cubeCells_le {z w : Fin d → ℤ} {k j n : ℤ} (hj : j ≤ k) (hn : n ≤ j)
    (hw : cube (latticePt j w) j ⊆ cube (latticePt k z) k) (f : Set (Vec d) → ℝ≥0∞) (q : ℝ) :
    powerAvg (cubeCells w j n hn) f q ≤
      ENNReal.ofReal (3 ^ (d * (k - j).toNat)) * powerAvg (cubeCells z k n (hn.trans hj)) f q := by
  refine powerAvg_le_of_subset (Cells.cubeCells_subset hj hn hw) (cubeCells_nonempty _ _ _ _) f q (le_of_eq ?_)
  rw [Cells.card_cubeCells, Cells.card_cubeCells, show (k - n).toNat = (k - j).toNat + (j - n).toNat by omega, mul_add,
    pow_add, ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- `T_N(q) → d(q-1) - a` if `N⁻¹ log₃ E_N(q) → a`. -/
theorem tendsto_partitionExponent {μ : Measure (Vec d)} {q a : ℝ} (hq : 0 < q) (z : Fin d → ℤ) (k : ℤ) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (h0 : ∀ i, 0 < N i) (h : ∀ i, -(N i : ℤ) ≤ k)
    (hlim : Tendsto (fun i ↦ ENNReal.log (cellDensityAvg μ q hq z k (-(N i : ℤ)) (h i)) *
      (((N i * Real.log 3)⁻¹ : ℝ) : EReal)) atTop (𝓝 (a : EReal))) :
    Tendsto (fun i ↦ partitionExponent μ q (cubeCells z k (-(N i : ℤ)) (h i)) (N i) (h0 i) hq.ne'
      (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop (𝓝 ((d * (q - 1) - a : ℝ) : EReal)) := by
  have hA : Tendsto (fun i ↦ d * (q - 1) - d * k / (N i : ℝ)) atTop (𝓝 (d * (q - 1))) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN) (a := (d : ℝ) * k))
  have hsub (x : ℝ) (T : EReal) : (x : EReal) - ((x : EReal) - T) = T := by
    induction T with
    | bot => simp
    | top => simp
    | coe y => norm_cast; ring_nf
  have h2 := (EReal.continuousAt_add (p := (((d * (q - 1) : ℝ) : EReal), -(a : EReal))) (by simp) (by simp)).tendsto.comp
    (((continuous_coe_real_ereal.tendsto _).comp hA).prodMk_nhds hlim.neg)
  refine Tendsto.congr (fun i ↦ ?_) h2
  simp only [Function.comp_apply, Cells.log_cellDensityAvg μ q hq z k (N i) (h0 i) (h i), ← sub_eq_add_neg, hsub]

end ScalarMultifractal.Pressure.Almost
