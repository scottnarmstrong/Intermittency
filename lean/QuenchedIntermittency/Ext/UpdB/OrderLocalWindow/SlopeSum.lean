module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Frozen.Defs.cellAvg
public import IntermittentField.Frozen.Defs.cubeMatrix
public import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import AnomalousScaling.Prelim.CountGeo.Whitney
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.ChainA.Boxes
import IntermittentField.Block.Decoupling.Reindex

/-! # The oscillation about a slope, by the cell matrices

Section 11, Step 8.4 (`12-order.tex:500-507`): for a solution `u` in `□_m` with affine data of slope `ζ`, the
square of the oscillation of `u - ℓ_ζ` on a cell `U = x + □_s` is at most a constant times
`∑_n 3^{-n} ⨍_{Q ∈ 𝒞_{s-n}(U)} |𝔹_Q ζ - ζ|²`, by the multiscale Poincaré inequality. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.OrderLocalWindow

variable {d : ℕ}

/-- The deviation `|𝔹_Q ζ - ζ|²` of the cell matrix of the cell `Q` of scale `k` and index `y` in `□_m`. -/
@[expose] noncomputable def cellDeviation [NeZero d] (M : ABKModel d) (m k : ℤ) (ζ : Vec d)
    (ω : ℤ → ShellField d) (y : Fin d → ℤ) : ℝ :=
  vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt k y) k) ω) ζ - ζ) ^ 2

/-- The weighted sum over the scales below `s` of the average deviations in the cell of index `z`. -/
@[expose] noncomputable def slopeSum [NeZero d] (M : ABKModel d) (m s : ℤ) (ζ : Vec d)
    (z : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℤ))) *
    ENNReal.ofReal (cellAvg (lowCellsOf (s - n) s z) fun y ↦ cellDeviation M m (s - n) ζ ω y)

theorem cellDeviation_nonneg [NeZero d] (M : ABKModel d) (m k : ℤ) (ζ : Vec d)
    (ω : ℤ → ShellField d) (y : Fin d → ℤ) : 0 ≤ cellDeviation M m k ζ ω y := sq_nonneg _

/-- The average over the cells of a cell, as a sum over the lattice points of a centred cube. -/
private theorem ofReal_cellAvg_eq {k s : ℤ} (hk : k ≤ s) (z : Fin d → ℤ) (f : (Fin d → ℤ) → ℝ)
    (hf : ∀ y, 0 ≤ f y) :
    ENNReal.ofReal (cellAvg (lowCellsOf k s z) fun y ↦ f y) =
      (∑ᶠ y ∈ cellIndex d k s, ENNReal.ofReal (f (y + dcScale k s z))) / (cellIndex d k s).ncard := by
  have hfin := finite_cellIndex d k s
  have hsum : ∑ᶠ y ∈ lowCellsOf k s z, f y = ∑ᶠ y ∈ cellIndex d k s, f (y + dcScale k s z) := by
    rw [lowCellsOf_eq_image hk, finsum_mem_image (add_left_injective _).injOn]
  have hpos : (0 : ℝ) < (cellIndex d k s).ncard := by
    rw [← lowCellsOf_ncard hk z]
    exact_mod_cast lowCellsOf_ncard_pos hk z
  rw [cellAvg, finsum_set_coe_eq_finsum_mem (lowCellsOf k s z) (f := f), Nat.card_coe_set_eq,
    lowCellsOf_ncard hk, hsum, ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast,
    finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hf _]

/-- The oscillation of `u - ℓ_ζ` on a cell is bounded by the deviations of the cell matrices. -/
theorem exists_oscillation_sq_le_slopeSum (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (m s : ℤ) (z : Fin d → ℤ),
      cube (latticePt s z) s ⊆ cube 0 m → ∀ (ζ : Vec d) (ω : ℤ → ShellField d)
      (u : H1Function (cube (0 : Vec d) m)),
      (∀ Q : Set (Vec d), Q ⊆ cube 0 m → (IsOpen Q ∧ Bornology.IsBounded Q ∧ Q.Nonempty) →
        matVecMul (cubeMatrix M.nu_pos m 0 Q ω) ζ = volumeAverageVec Q u.grad) →
      ENNReal.ofReal (cubeOscillation (cube (latticePt s z) s) s
        (fun y ↦ u.toFun y - vecDot ζ y) ^ 2) ≤ ENNReal.ofReal C * slopeSum M m s ζ z ω := by
  obtain ⟨C, hC, H⟩ := exists_cubeOscillation_le_besovNegSeminorm d
  refine ⟨(C * (1 / 2 : ℝ)⁻¹) ^ 2, by positivity, fun M m s z hsub ζ ω u hu ↦ ?_⟩
  set x := latticePt s z
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hrot : rotCube (1 : Mat d) x s = cube x s := compare_rotCube_one x s
  let B := TwoLevel.isBox_cube x s
  have : IsFiniteMeasure (volumeMeasureOn (cube x s)) :=
    B.isDomain.isBoundedDomain.isFiniteMeasure_restrict_volume
  let aff := H1Function.affineOnIsSobolevRegularDomain B.isDomain.isSobolevRegularDomain ζ
  let w : H1Function (cube x s) := u.restrict (cube_isDomain x s).1 hsub - aff
  have hw : w.toFun = fun y ↦ u.toFun y - vecDot ζ y := by
    rw [show w.toFun = fun y ↦ (u.restrict (cube_isDomain x s).1 hsub).toFun y - aff.toFun y from
      H1Function.sub_toFun _ _]
    funext y
    exact congrArg (u.toFun y - ·) (H1Function.affineOnIsSobolevRegularDomain_apply _ _ y)
  have hgrad : ∀ y, w.grad y = u.grad y - ζ := fun y ↦ by
    change (u.restrict (cube_isDomain x s).1 hsub - aff).grad y = _
    rw [H1Function.sub_grad]
    exact congrArg (u.grad y - ·) (H1Function.affineOnIsSobolevRegularDomain_grad _ _ y)
  have key : ∀ (V : Set (Vec d)) (_ : V = cube x s) (v : H1Function V),
      ENNReal.ofReal (cubeOscillation (cube x s) s v.toFun) ≤
        ENNReal.ofReal (C * (1 / 2 : ℝ)⁻¹ * (3 : ℝ) ^ ((1 / 2 - 1 : ℝ) * s)) *
          besovNegSeminorm (1 / 2) 1 x s v.grad := by
    rintro V rfl v
    have h := H 1 hR x s (1 / 2) (by norm_num) (by norm_num)
    rw [hrot, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
    exact h v
  have h1 := key _ rfl w
  rw [hw] at h1
  have hosc : 0 ≤ cubeOscillation (cube x s) s (fun y ↦ u.toFun y - vecDot ζ y) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have h2 := pow_le_pow_left' h1 2
  rw [← ENNReal.ofReal_pow hosc, mul_pow, ← ENNReal.ofReal_pow (by positivity)] at h2
  refine h2.trans ?_
  rw [mul_pow (C * _), ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [besovNegSeminorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num only [ENNReal.rpow_one]
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n ↦ ?_
  have hk : s - n ≤ s := by omega
  rw [ofReal_cellAvg_eq hk z _ (cellDeviation_nonneg M m _ ζ ω), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.div_le_div_right (le_of_eq ?_) _)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul three_pos.le, ← Real.rpow_add three_pos,
      ← Real.rpow_intCast]
    refine le_of_eq (congrArg _ ?_)
    push_cast
    ring
  · refine finsum_mem_congr rfl fun y hy ↦ congrArg ENNReal.ofReal ?_
    have hQ : cube (x + (3 : ℝ) ^ (s - n) • fun i ↦ (y i : ℝ)) (s - n) ⊆ cube x s :=
      cube_add_cell_subset x hk hy
    have hdom := cube_isDomain (x + (3 : ℝ) ^ (s - n) • fun i ↦ (y i : ℝ)) (s - n)
    have hne : (volume (cube (x + (3 : ℝ) ^ (s - n) • fun i ↦ (y i : ℝ)) (s - n))).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.2 ⟨(hdom.1.measure_pos volume hdom.2.2).ne', hdom.2.1.measure_lt_top.ne⟩
    rw [cellDeviation, latticePt_add_lowShift hk, compare_rotCube_one, vecNorm_sq_eq_vecNormSq]
    change _ = vecNormSq (matVecMul (cubeMatrix M.nu_pos m 0
      (cube (x + (3 : ℝ) ^ (s - n) • fun i ↦ (y i : ℝ)) (s - n)) ω) ζ - ζ)
    rw [hu _ (hQ.trans hsub) hdom]
    congr 1
    funext i
    have hi : IntegrableOn (fun p ↦ u.grad p i)
        (cube (x + (3 : ℝ) ^ (s - n) • fun i ↦ (y i : ℝ)) (s - n)) := by
      have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) m)) :=
        isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) m).2.1.measure_lt_top.ne
      exact ((u.grad_memL2 i).integrable one_le_two).mono_measure
        (Measure.restrict_mono (hQ.trans hsub) le_rfl)
    have h3 := volumeAverage_sub hi (integrableOn_const (C := ζ i) hdom.2.1.measure_lt_top.ne)
    rw [volumeAverage_const hne] at h3
    simp only [volumeAverageVec, Pi.sub_apply, hgrad]
    exact h3

end QuenchedIntermittency.OrderLocalWindow
