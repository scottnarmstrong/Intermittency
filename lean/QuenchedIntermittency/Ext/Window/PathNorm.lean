module

public import IntermittentField.Frozen.Defs.chainOscillation
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import QuenchedIntermittency.Moments.Scales.Near.Oscillation
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Oscillation.Sum.Sum
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import LagrangianIntermittency.Cubes.Oscillation.Product
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Path moments for the short-scale comparison at orders below two -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace QuenchedIntermittency

/-- The order-`10p/7` path moment in Lemma 5.5(b) is bounded by the joint
shell-and-cell norm at order `max 2 (10p/7)` raised to `p`. The latter norm is
uniform over the three-block range by the order-`20/7` case of *Lagrangian intermittency*,
Proposition 4.3. -/
theorem qwindow_path_norm_subquadratic (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ kb : ℕ, 4 ≤ kb ∧ ∃ γ₀ D H₀ : ℝ, 0 < γ₀ ∧ 1 ≤ D ∧ 1 ≤ H₀ ∧
    ∀ R ≥ (0 : ℝ), ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, H₀ * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    ∀ n m j : ℤ, n + 3 ≤ j → j ≤ m - kb - 3 → m - j + 2 ≤ 3 * blockLength κ γ →
    molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p ∈ Set.Icc (1 : ℝ) 2,
    let r := max 2 (10 / 7 * p)
    let moment := fun q : ℝ ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        chainOscillation M m ξ n y j ω ^ q) ∂M.P.toMeasure
    moment (10 / 7 * p) ^ (7 / 10 : ℝ) ≤ (moment r ^ (1 / r)) ^ p ∧
      moment r ^ (1 / r) ≤ ENNReal.ofReal D := by
  obtain ⟨kb, hkb, c, γx, D, H₀, hc, -, hγx, hD, hH₀, HX⟩ :=
    Moments.qiscaleB_osc_moment d hd hcstar hκ
  obtain ⟨δ, hδ, -, Hδ⟩ :=
    Range.exists_block_length_threshold hκ.1 1 (a := 1) one_pos 1
      (c' := (c / 2) ^ 2) (by positivity)
  refine ⟨kb, hkb, min γx δ, D, H₀, lt_min hγx hδ, hD, hH₀, ?_⟩
  intro R hR γ hγ hbig M hM hrot ξ hξ n m j hnj hjm hdepth hmol p hp r moment
  let h := blockLength κ γ
  have hh₀ : 0 ≤ h := Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  obtain ⟨hh, hs⟩ := Hδ γ hγ.1 (hγ.2.trans (min_le_right ..)) h.toNat
    (Int.toNat_of_nonneg hh₀)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hh₀] at hh hs
  simp only [Real.rpow_one] at hs
  have hb : 0 < γ * (h : ℝ) := mul_pos hγ.1 (zero_lt_one.trans_le hh)
  have hroom : 2 ≤ c * (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.2 hb)]
    have hs' := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_sq (show 0 ≤ c / 2 by positivity)] at hs'
    linarith
  have h20 := HX R hR γ hγ.1 (hγ.2.trans (min_le_left ..)) hbig M hM hrot ξ hξ
    n m j hnj hjm hdepth hmol 2 le_rfl hroom
  have h20' : moment (20 / 7) ^ (1 / (20 / 7) : ℝ) ≤ ENNReal.ofReal D := by
    change moment (10 / 7 * 2) ^ (7 / 10 : ℝ) ≤ ENNReal.ofReal (D ^ (2 : ℝ)) at h20
    rw [show (10 / 7 * 2 : ℝ) = 20 / 7 by norm_num] at h20
    have H := ENNReal.rpow_le_rpow h20 (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    rwa [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg
      (Real.rpow_nonneg (zero_le_one.trans hD) _) (by norm_num),
      ← Real.rpow_mul (zero_le_one.trans hD), show (2 * (1 / 2) : ℝ) = 1 by norm_num,
      Real.rpow_one, show (7 / 10 * (1 / 2) : ℝ) = 1 / (20 / 7) by norm_num] at H
  have hnm : n ≤ m - 2 := by omega
  let I := cellIndex d n (m - 2)
  have hIf := AnomalousScaling.finite_cellIndex d n (m - 2)
  let : Fintype I := hIf.fintype
  let : Nonempty I := by
    apply Set.nonempty_coe_sort.mpr
    apply Set.nonempty_of_ncard_ne_zero
    rw [TwoLevel.ncard_cellIndex_eq_pow hnm]
    positivity
  let μ := M.P.toMeasure.prod (liosc_unif I)
  let : IsProbabilityMeasure μ := by
    apply isProbabilityMeasure_iff.2
    have H := liosc_lintegral_cellAvg_prod M.P.toMeasure I (fun _ _ ↦ (1 : ℝ))
      (fun _ ↦ measurable_const) (fun _ _ ↦ zero_le_one)
    have hcard : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hAvg : (cellAvg I fun _ ↦ (1 : ℝ)) = 1 := by
      rw [cellAvg, finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        mul_one, Nat.card_eq_fintype_card, div_self hcard]
    change (∫⁻ _, ENNReal.ofReal (cellAvg I fun _ ↦ (1 : ℝ)) ∂M.P.toMeasure) =
      ∫⁻ _, ENNReal.ofReal 1 ∂μ at H
    simpa only [hAvg, ENNReal.ofReal_one, lintegral_const, measure_univ, one_mul] using H.symm
  let f (z : (ℤ → ShellField d) × I) := ENNReal.ofReal (chainOscillation M m ξ n z.2 j z.1)
  have hf (y : I) : Measurable (fun ω ↦ chainOscillation M m ξ n y j ω) :=
    limomA_measurable_chainOscillation M m ξ (by omega) y.2
  have hf₀ (y : I) (ω : ℤ → ShellField d) : 0 ≤ chainOscillation M m ξ n y j ω :=
    exosc_cubeOscillation_nonneg _ _ _
  have hfm : Measurable f := (measurable_from_prod_countable_left hf).ennreal_ofReal
  have hnorm (q : ℝ) (hq : 0 < q) :
      moment q ^ (1 / q) = eLpNorm f (ENNReal.ofReal q) μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq).ne'
      ENNReal.ofReal_ne_top hfm.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
    congr 1
    change (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ chainOscillation M m ξ n y j ω ^ q)
      ∂M.P.toMeasure) = _
    rw [liosc_lintegral_cellAvg_prod M.P.toMeasure I (fun y ω ↦ chainOscillation M m ξ n y j ω ^ q)
      (fun y ↦ (hf y).pow_const _) (fun y ω ↦ Real.rpow_nonneg (hf₀ y ω) _)]
    congr with z
    rw [enorm_eq_self, ENNReal.ofReal_rpow_of_nonneg (hf₀ z.2 z.1) hq.le]
  have hmono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      moment a ^ (1 / a) ≤ moment b ^ (1 / b) := by
    rw [hnorm a ha, hnorm b (ha.trans_le hab)]
    exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hab)
  have hq : 0 < 10 / 7 * p := by linarith [hp.1]
  have hqr : 10 / 7 * p ≤ r := le_max_right ..
  have hr20 : r ≤ 20 / 7 := max_le (by norm_num) (by linarith [hp.2])
  refine ⟨?_, (hmono (hq.trans_le hqr) hr20).trans h20'⟩
  have H := ENNReal.rpow_le_rpow (hmono hq hqr) (zero_le_one.trans hp.1)
  rwa [← ENNReal.rpow_mul, show 1 / (10 / 7 * p) * p = 7 / 10 by
    field_simp [show p ≠ 0 by linarith [hp.1]]] at H

end QuenchedIntermittency
