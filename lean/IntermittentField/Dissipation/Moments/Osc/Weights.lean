module

public import IntermittentField.Frozen.Defs.cubeError
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import AnomalousScaling.Prelim.Count.PathLaw
import IntermittentField.Frozen.pathError_eq_cubeError
import IntermittentField.Dissipation.Moments.Osc.Tail
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The chain weights

The excess of the bad-scale count above its linear allowance has an exponential
moment. Removing the allowance leaves a summable deterministic geometric weight.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section3 AnomalousScaling
open scoped ENNReal

namespace IntermittentField

/-- The bad-scale count is measurable for intervals below the ambient scale. -/
theorem osc_measurable_badCount {d : ℕ} (M : ABKModel d) (x : Vec d) (m j i : ℤ)
    (hi : i ≤ m) (ε : ℝ) :
    Measurable fun ω : ℤ → ShellField d ↦
      (((Finset.Icc j i).filter fun l ↦ ε < cubeError M m x l (1 / 32) ω).card : ℝ) := by
  classical
  let := neZero_of_model M
  have he (l : ℤ) (hl : l ∈ Finset.Icc j i) :
      Measurable fun ω : ℤ → ShellField d ↦ cubeError M m x l (1 / 32) ω := by
    have hlm := (Finset.mem_Icc.mp hl).2.trans hi
    have eq (ω : ℤ → ShellField d) :
        pathError M.nu (sigmaBar M) ∅ 1 ω x l m = cubeError M m x l (1 / 32) ω := by
      rw [pathError_eq_cubeError M ∅ ω x hlm, pathCentre_empty]
    simp_rw [← eq]
    exact measurable_pathError M.nu_pos (sigmaBar M) ∅ (one_mem _) x l m
      (show 0 < sigmaBar M l from (Annealed.sigmaBar M l).2)
  have hc (ω : ℤ → ShellField d) :
      (((Finset.Icc j i).filter fun l ↦ ε < cubeError M m x l (1 / 32) ω).card : ℝ) =
        ∑ l ∈ Finset.Icc j i, if ε < cubeError M m x l (1 / 32) ω then (1 : ℝ) else 0 := by
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hc]
  exact Finset.measurable_sum _ fun l hl ↦
    Measurable.ite (measurableSet_lt measurable_const (he l hl)) measurable_const measurable_const

/-- Recenter a tail estimate whose range starts at a positive threshold. -/
theorem osc_excess_exp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : Ω → ℝ} (hN : Measurable N) {r a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hab : 2 * a ≤ b)
    (htail : ∀ t : ℝ, r ≤ t → μ {ω | t < N ω} ≤ ENNReal.ofReal (2 * Real.exp (-(t * b))))
    (hr : 0 ≤ r) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * max 0 (N ω - r))) ∂μ ≤ 3 := by
  refine osc_lintegral_exp_le (measurable_const.max (hN.sub_const r))
    (fun ω ↦ le_max_left _ _) ha hb hab fun t ht ↦ ?_
  have hset : {ω | t < max 0 (N ω - r)} = {ω | t + r < N ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, lt_max_iff, not_lt.mpr ht, false_or, lt_sub_iff_add_lt]
  rw [hset]
  refine (htail (t + r) (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  rw [neg_mul]
  exact neg_le_neg (by nlinarith only [mul_nonneg hr hb.le])

/-- Splitting off the linear count allowance leaves a geometric factor. -/
theorem osc_weight_le {H K δ u v : ℝ} (hH : 0 < H) (hK : 0 < K)
    (hlog : 0 ≤ Real.log (4 * K)) (hδlog : 4 * Real.log (4 * K) * δ ≤ Real.log 2 / H)
    (hv : 0 ≤ v) (huv : v ≤ u + H + 1) (N : ℕ) :
    (4 : ℝ) ^ (-u / H) * (4 * K) ^ (4 * N) ≤
      Real.exp (-(Real.log 2 / H) * u) *
        (Real.exp (Real.log 2 / H * (H + 1)) *
          Real.exp (4 * Real.log (4 * K) * max 0 ((N : ℝ) - δ * v))) := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hvb := mul_le_mul_of_nonneg_right hδlog hv
  have hx : (N : ℝ) ≤ δ * v + max 0 ((N : ℝ) - δ * v) :=
    (sub_le_iff_le_add'.mp (le_max_right _ _))
  have hNx := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 4 * Real.log (4 * K))
  have hlogH : 0 ≤ Real.log 2 / H := div_nonneg (Real.log_nonneg (by norm_num)) hH.le
  have hv' := mul_le_mul_of_nonneg_left huv hlogH
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : 0 < 4 * K),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), h4, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  have hcount : 4 * Real.log (4 * K) * (N : ℝ) ≤
      Real.log 2 / H * (u + H + 1) + 4 * Real.log (4 * K) * max 0 ((N : ℝ) - δ * v) := by
    rw [mul_add] at hNx
    calc
      _ ≤ _ := hNx
      _ ≤ _ := by
        rw [← mul_assoc]
        exact add_le_add_left (hvb.trans hv') _
  rw [show 2 * Real.log 2 * (-u / H) = -2 * (Real.log 2 / H * u) by ring,
    show Real.log (4 * K) * (4 * (N : ℝ)) = 4 * Real.log (4 * K) * N by ring]
  rw [show Real.log 2 / H * (u + H + 1) = Real.log 2 / H * u + Real.log 2 / H * (H + 1) by ring] at hcount
  linarith only [hcount]

/-- Summing the decay weights over any finite interval costs at most the geometric sum. -/
theorem osc_sum_decay_le {a : ℝ} (ha : 0 < a) (j J : ℤ) :
    (∑ i ∈ Finset.Icc j J, Real.exp (-a * ((i - j : ℤ) : ℝ))) ≤ (1 - Real.exp (-a))⁻¹ := by
  let r := Real.exp (-a)
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hinj : Set.InjOn (fun i : ℤ ↦ (i - j).toNat) (Finset.Icc j J) := by
    intro x hx y hy he
    have hx' := (Finset.mem_Icc.mp hx).1
    have hy' := (Finset.mem_Icc.mp hy).1
    change (x - j).toNat = (y - j).toNat at he
    omega
  have hterm (i : ℤ) (hi : i ∈ Finset.Icc j J) :
      Real.exp (-a * ((i - j : ℤ) : ℝ)) = r ^ (i - j).toNat := by
    rw [show ((i - j : ℤ) : ℝ) = ((i - j).toNat : ℝ) by
      exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.mem_Icc.mp hi).1)).symm]
    rw [mul_comm, Real.exp_nat_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_image hinj, ← tsum_geometric_of_lt_one hr₀ hr]
  exact (summable_geometric_of_lt_one hr₀ hr).sum_le_tsum _ (fun i _ ↦ pow_nonneg hr₀ i)


end IntermittentField
