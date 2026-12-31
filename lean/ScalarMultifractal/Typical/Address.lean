module

public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import ScalarMultifractal.Frozen.Defs.addressCell
import IntermittentField.Exponents.Dimension.Cells
import MatrixChaos.Common.Dimension.Local
import MatrixChaos.Spectra.Addresses.Radii
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import QuenchedIntermittency.Common.Rates.BorelCantelli
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Cells.Faces

/-! # Cells and balls (Lemma 10.2)

Source: `sections/10-typical.tex:29-35`. For `x` in the open cell `Q` of scale `-n` one has `Q ⊆ B(x, 3^{-n}) ⊆ 3Q`. The
cells with `μ(3Q) > 3^{εn} μ(Q)` have total mass at most `3^{d-εn} μ(ℝ^d)`, so at almost every point the masses of the cell
and of the ball are comparable up to `3^{εn}` at all small scales, and the two sequences of exponents have the same lower
and upper limits. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

namespace Typical

variable {d : ℕ} {μ : Measure (Vec d)}

/-- The masses of the enlarged cells `3Q` of one scale add up to at most `3^d μ(ℝ^d)`, as every point lies in at most
`3^d` of them. -/
private theorem tsum_measure_enlarged_le (n : ℤ) :
    ∑' z : Fin d → ℤ, μ (cube (latticePt n z) (n + 1)) ≤ 3 ^ d * μ Set.univ := by
  have hm (z : Fin d → ℤ) : MeasurableSet (cube (latticePt n z) (n + 1)) := (cube_isDomain _ _).1.measurableSet
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  calc _ = ∫⁻ x, ∑' z : Fin d → ℤ, (cube (latticePt n z) (n + 1)).indicator 1 x ∂μ := by
        rw [lintegral_tsum fun z ↦ (measurable_one.indicator (hm z)).aemeasurable]
        exact tsum_congr fun z ↦ (lintegral_indicator_one (hm z)).symm
    _ ≤ ∫⁻ _, 3 ^ d ∂μ := lintegral_mono fun x ↦ by
        let S : Finset (Fin d → ℤ) := Fintype.piFinset fun i ↦
          Finset.Icc (IntermittentField.cellOf n x i - 1) (IntermittentField.cellOf n x i + 1)
        have hS : S.card = 3 ^ d := by
          have e (a : ℤ) : (a + 1 + 1 - (a - 1)).toNat = 3 := by omega
          simp [S, Fintype.card_piFinset, e]
        rw [tsum_eq_sum (s := S) fun z hz ↦ Set.indicator_of_notMem (fun hx ↦ hz ?_) _]
        · refine (Finset.sum_le_card_nsmul S _ 1 fun z _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) x).trans_eq ?_
          simp [hS]
        have hc := Cells.mem_closure_cube_cellOf n x
        rw [IntermittentField.Dimension.closure_cube_eq, Metric.mem_closedBall] at hc
        rw [IntermittentField.Dimension.cube_eq_ball, Metric.mem_ball, zpow_add_one₀ (by norm_num)] at hx
        refine Fintype.mem_piFinset.2 fun i ↦ ?_
        have h1 := abs_le.1 ((dist_le_pi_dist x _ i).trans hc)
        have h2 := abs_lt.1 ((dist_le_pi_dist x _ i).trans_lt hx)
        simp only [latticePt, Pi.smul_apply, smul_eq_mul] at h1 h2
        have hlt : ((z i - IntermittentField.cellOf n x i : ℤ) : ℝ) < 2 := by
          push_cast
          nlinarith [h1.2, h2.1]
        have hgt : (-2 : ℝ) < ((z i - IntermittentField.cellOf n x i : ℤ) : ℝ) := by
          push_cast
          nlinarith [h1.1, h2.2]
        have hlt' : z i - IntermittentField.cellOf n x i < 2 := by exact_mod_cast hlt
        have hgt' : -2 < z i - IntermittentField.cellOf n x i := by exact_mod_cast hgt
        rw [Finset.mem_Icc]
        omega
    _ = _ := lintegral_const _

/-- `Q ⊆ B(x, 3^{-n}) ⊆ 3Q` for `x` in the open cell `Q` of scale `-n`. -/
private theorem cube_subset_ball {n : ℕ} {z : Fin d → ℤ} {x : Vec d}
    (hx : x ∈ cube (latticePt (-(n : ℤ)) z) (-(n : ℤ))) :
    cube (latticePt (-(n : ℤ)) z) (-(n : ℤ)) ⊆ Metric.ball x (1 / 3 ^ n) ∧
      Metric.ball x (1 / 3 ^ n) ⊆ cube (latticePt (-(n : ℤ)) z) (-(n : ℤ) + 1) := by
  have e : (3 : ℝ) ^ (-(n : ℤ)) = 1 / 3 ^ n := by rw [zpow_neg, zpow_natCast, one_div]
  have h3 : (0 : ℝ) < 1 / 3 ^ n := by positivity
  rw [IntermittentField.Dimension.cube_eq_ball, e, Metric.mem_ball] at hx
  rw [IntermittentField.Dimension.cube_eq_ball, IntermittentField.Dimension.cube_eq_ball, zpow_add_one₀ (by norm_num), e]
  refine ⟨Metric.ball_subset_ball' ?_, Metric.ball_subset_ball' ?_⟩
  · rw [dist_comm]
    linarith
  · linarith

/-- For almost every `x` in the cells of all small scales, `μ(B(x, 3^{-n})) ≤ 3^{εn} μ(Q_n(x))` for large `n`. -/
private theorem ae_ball_le [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ∀ z : Fin d → ℤ, x ∈ cube (latticePt (-(n : ℤ)) z) (-(n : ℤ)) →
      μ (Metric.ball x (1 / 3 ^ n)) ≤ ENNReal.ofReal (1 / 3 ^ n) ^ (-ε) * μ (cube (latticePt (-(n : ℤ)) z) (-(n : ℤ))) := by
  let R (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / 3 ^ n)
  have hR (n : ℕ) : R n ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 (by positivity)
  let bad (n : ℕ) (z : Fin d → ℤ) : Prop :=
    R n ^ (-ε) * μ (cube (latticePt (-(n : ℤ)) z) (-(n : ℤ))) < μ (cube (latticePt (-(n : ℤ)) z) (-(n : ℤ) + 1))
  have hbad (n : ℕ) : μ {x | ∃ z, x ∈ cube (latticePt (-(n : ℤ)) z) (-(n : ℤ)) ∧ bad n z} ≤
      R n ^ ε * (3 ^ d * μ Set.univ) := by
    have hcell (z : Fin d → ℤ) : μ {x | x ∈ cube (latticePt (-(n : ℤ)) z) (-(n : ℤ)) ∧ bad n z} ≤
        R n ^ ε * μ (cube (latticePt (-(n : ℤ)) z) (-(n : ℤ) + 1)) := by
      by_cases hz : bad n z
      · refine (measure_mono fun x hx ↦ hx.1).trans (le_trans (le_of_eq ?_) (mul_le_mul_right hz.le (R n ^ ε)))
        rw [← mul_assoc, ← ENNReal.rpow_add _ _ (hR n) ENNReal.ofReal_ne_top, add_neg_cancel, ENNReal.rpow_zero, one_mul]
      · simp [hz]
    rw [Set.ofPred_exists]
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hcell).trans ?_)
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (tsum_measure_enlarged_le _) _
  have hC : (3 : ℝ≥0∞) ^ d * μ Set.univ ≠ ⊤ := ENNReal.mul_ne_top (by simp) (measure_ne_top μ _)
  filter_upwards [QuenchedIntermittency.Common.qicommon_ae_eventually_notMem_exp μ
    (mul_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3)) hε) (3 ^ d * μ Set.univ).toReal
    (Eventually.of_forall fun n ↦ (hbad n).trans_eq (by
      have h3 : (0 : ℝ) < 1 / 3 ^ n := by positivity
      rw [mul_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC, ENNReal.ofReal_rpow_of_pos h3,
        Real.rpow_def_of_pos h3, one_div, Real.log_inv, Real.log_pow]
      congr 3
      ring))] with x hx
  filter_upwards [hx] with n hn z hz
  exact (measure_mono (cube_subset_ball hz).2).trans (not_lt.1 fun h ↦ hn ⟨z, hz, h⟩)

/-- The exponents of a mass `m` at the scale `-n`. -/
private theorem exponent_le_iff {m : ℝ≥0∞} {n : ℕ} (hn : 0 < n) (s : ℝ) :
    ((s : EReal) ≤ -ENNReal.log m * ((((n : ℝ) * Real.log 3)⁻¹ : ℝ) : EReal) ↔ m ≤ ENNReal.ofReal (1 / 3 ^ n) ^ s) ∧
    (-ENNReal.log m * ((((n : ℝ) * Real.log 3)⁻¹ : ℝ) : EReal) ≤ s ↔ ENNReal.ofReal (1 / 3 ^ n) ^ s ≤ m) := by
  have hc : (0 : EReal) < (((n : ℝ) * Real.log 3 : ℝ) : EReal) :=
    EReal.coe_pos.2 (mul_pos (Nat.cast_pos.2 hn) (Real.log_pos (by norm_num)))
  have e : ENNReal.log (ENNReal.ofReal (1 / 3 ^ n) ^ s) = -((s : EReal) * (((n : ℝ) * Real.log 3 : ℝ) : EReal)) := by
    rw [ENNReal.log_rpow, ENNReal.log_ofReal_of_pos (by positivity), one_div, Real.log_inv, Real.log_pow, EReal.coe_neg,
      mul_neg]
  rw [EReal.coe_inv, ← div_eq_mul_inv, EReal.le_div_iff_mul_le hc (EReal.coe_ne_top _),
    EReal.div_le_iff_le_mul hc (EReal.coe_ne_top _), ← ENNReal.log_le_log_iff, ← ENNReal.log_le_log_iff, e,
    mul_comm (((n : ℝ) * Real.log 3 : ℝ) : EReal)]
  exact ⟨EReal.le_neg, EReal.neg_le⟩

/-- If the masses `m n` are at most those of the balls `B(x, 3^{-n})`, and at least these up to factors `3^{εn}`, their
exponents have the local dimensions as lower and upper limits. -/
private theorem localDim_eq_of_comparable {x : Vec d} {m : ℕ → ℝ≥0∞}
    (h1 : ∀ n, m n ≤ μ (Metric.ball x (1 / 3 ^ n)))
    (h2 : ∀ k : ℕ, ∀ᶠ n in atTop, μ (Metric.ball x (1 / 3 ^ n)) ≤
      ENNReal.ofReal (1 / 3 ^ n) ^ (-(1 / ((k : ℝ) + 1))) * m n) :
    lowerLocalDim μ x = liminf (fun n : ℕ ↦ -ENNReal.log (m n) * ((((n : ℝ) * Real.log 3)⁻¹ : ℝ) : EReal)) atTop ∧
    upperLocalDim μ x = limsup (fun n : ℕ ↦ -ENNReal.log (m n) * ((((n : ℝ) * Real.log 3)⁻¹ : ℝ) : EReal)) atTop := by
  have hR (n : ℕ) : ENNReal.ofReal (1 / 3 ^ n) ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 (by positivity)
  have hR1 (n : ℕ) : ENNReal.ofReal (1 / 3 ^ n) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num)))
  have hrad : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 3 ^ n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ show (0 : ℝ) < 1 / 3 ^ n by positivity⟩
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num) (by norm_num)
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun s hs ↦ le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hrad.eventually (eventually_ballMass_le_rpow hs), eventually_gt_atTop 0] with n hn hn0
    exact (exponent_le_iff hn0 s).1.2 ((h1 n).trans hn)
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun s hs ↦ Spectra.Addresses.le_lowerLocalDim_of_triadic one_pos ?_
    obtain ⟨s', hs', hs''⟩ := EReal.exists_between_coe_real hs
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (EReal.coe_lt_coe_iff.1 hs'))
    filter_upwards [eventually_lt_of_lt_liminf hs'', h2 k, eventually_gt_atTop 0] with n hn hn2 hn0
    refine hn2.trans ((mul_le_mul_right ((exponent_le_iff hn0 s').1.1 hn.le) _).trans ?_)
    rw [← ENNReal.rpow_add _ _ (hR n) ENNReal.ofReal_ne_top]
    exact ENNReal.rpow_le_rpow_of_exponent_ge (hR1 n) (by linarith)
  · refine EReal.le_of_forall_lt_iff_le.1 fun s hs ↦
      Spectra.Addresses.upperLocalDim_le_of_scaled_triadic one_pos one_pos ?_
    filter_upwards [eventually_lt_of_limsup_lt hs, eventually_gt_atTop 0] with n hn hn0
    rw [one_mul]
    exact ((exponent_le_iff hn0 s).2.1 hn.le).trans (h1 n)
  · refine EReal.le_of_forall_lt_iff_le.1 fun s hs ↦ limsup_le_of_le (by isBoundedDefault) ?_
    obtain ⟨s', hs', hs''⟩ := EReal.exists_between_coe_real hs
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (EReal.coe_lt_coe_iff.1 hs''))
    filter_upwards [hrad.eventually (eventually_rpow_le_ballMass hs'), h2 k, eventually_gt_atTop 0] with n hn hn2 hn0
    refine (exponent_le_iff hn0 s).2.2 ?_
    calc _ ≤ ENNReal.ofReal (1 / 3 ^ n) ^ (1 / ((k : ℝ) + 1) + s') :=
          ENNReal.rpow_le_rpow_of_exponent_ge (hR1 n) (by linarith)
      _ ≤ ENNReal.ofReal (1 / 3 ^ n) ^ (1 / ((k : ℝ) + 1)) *
          (ENNReal.ofReal (1 / 3 ^ n) ^ (-(1 / ((k : ℝ) + 1))) * m n) := by
          rw [ENNReal.rpow_add _ _ (hR n) ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (hn.trans hn2) _
      _ = m n := by
          rw [← mul_assoc, ← ENNReal.rpow_add _ _ (hR n) ENNReal.ofReal_ne_top, add_neg_cancel, ENNReal.rpow_zero, one_mul]

end Typical

open Typical

/-- Lemma 10.2 (cells and balls, `10-typical.tex:29–35`). Let `μ` be a finite Borel measure on `D̄` which vanishes on
the faces of all cells. For `μ`-a.e. `x ∈ D`, `dim_loc(μ, x)` and `Dim_loc(μ, x)` are the lower and upper limits of
`−n⁻¹ log₃ μ(Q_n(x))` (`Q_n(x) = addressCell n ⟨x, _⟩`, `log 0 = −∞`); such `x` lie in an open cell of every scale. -/
theorem localDim_cells (d : ℕ) (μ : Measure (Vec d)) [IsFiniteMeasure μ]
    (hD : μ (closure (cube 0 0))ᶜ = 0)
    (hfaces : ∀ (n : ℤ) (z : Fin d → ℤ), μ (frontier (cube (latticePt n z) n)) = 0) :
    ∀ᵐ x ∂μ, x ∈ cube 0 0 →
      ∃ hx : ∀ n : ℕ, ∃ z : Fin d → ℤ,
        x ∈ cube (latticePt (-(n : ℤ)) z) (-(n : ℤ)),
      lowerLocalDim μ x = liminf (fun n : ℕ ↦
        -ENNReal.log (μ (addressCell n ⟨x, hx n⟩)) * ((((n : ℝ) * Real.log 3)⁻¹ : ℝ) : EReal)) atTop ∧
      upperLocalDim μ x = limsup (fun n : ℕ ↦
        -ENNReal.log (μ (addressCell n ⟨x, hx n⟩)) * ((((n : ℝ) * Real.log 3)⁻¹ : ℝ) : EReal)) atTop := by
  -- That `D̄` carries `μ` is not needed.
  have := hD
  filter_upwards [Cells.ae_exists_mem_cube hfaces,
    ae_all_iff.2 fun k : ℕ ↦ ae_ball_le (μ := μ) (show 0 < 1 / ((k : ℝ) + 1) by positivity)] with x hx hball _
  have hx' (n : ℕ) := hx (-(n : ℤ))
  refine ⟨hx', localDim_eq_of_comparable (fun n ↦ ?_) fun k ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hx' n
    rw [Cells.addressCell_eq ⟨x, hx' n⟩ hz]
    exact measure_mono (cube_subset_ball hz).1
  · filter_upwards [hball k] with n hn
    obtain ⟨z, hz⟩ := hx' n
    rw [Cells.addressCell_eq ⟨x, hx' n⟩ hz]
    exact hn z hz

end ScalarMultifractal
