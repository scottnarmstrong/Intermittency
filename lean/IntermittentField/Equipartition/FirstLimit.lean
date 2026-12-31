module

public import IntermittentField.Frozen.Defs.energyTensor
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import IntermittentField.Equipartition.Central
import IntermittentField.Equipartition.Measurable
import IntermittentField.Equipartition.Scales
import IntermittentField.Frozen.cubeError_moment_le
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import Mathlib.MeasureTheory.Function.L2Space

/-! The first dissipation limit in Corollary 3.9(a). -/

public section

open MeasureTheory Filter Topology AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace IntermittentField

private theorem equi_integral_pow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ ω, 0 ≤ f ω)
    {p : ℕ} (hp : 0 < p) {A : ℝ} (hA : 0 ≤ A)
    (h : eLpNorm f (p : ℝ≥0∞) μ ≤ ENNReal.ofReal A) :
    (∫ ω, f ω ^ p ∂μ) ≤ A ^ p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hnorm : eLpNorm f (p : ℝ≥0∞) μ = eLpNorm' f p μ := by
    rw [eLpNorm_eq_eLpNorm' (by exact_mod_cast hp.ne') (ENNReal.natCast_ne_top _)
      hf.aestronglyMeasurable, ENNReal.toReal_natCast]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ pow_nonneg (hn ω) _)
    (hf.pow_const p).aestronglyMeasurable]
  have hb : (∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂μ) ≤ ENNReal.ofReal (A ^ p) := by
    have he (ω : Ω) : ENNReal.ofReal (f ω ^ p) = ‖f ω‖ₑ ^ (p : ℝ) := by
      rw [← Real.rpow_natCast, ← ENNReal.ofReal_rpow_of_nonneg (hn ω) hp'.le,
        Real.enorm_of_nonneg (hn ω)]
    simp_rw [he]
    rw [← Real.rpow_natCast, ← ENNReal.ofReal_rpow_of_nonneg hA hp'.le,
      lintegral_rpow_enorm_eq_rpow_eLpNorm' hp', ← hnorm]
    exact ENNReal.rpow_le_rpow h hp'.le
  simpa only [ENNReal.toReal_ofReal (pow_nonneg hA _)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hb

/-- At scale m − 2, the expected dissipation along a unit vector tends to one. -/
theorem tendsto_equi_central_energy {d : ℕ} (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {γ : ℕ → ℝ} (hγ : ∀ i, 0 < γ i)
    (hγ0 : Tendsto γ atTop (𝓝 0)) {M : ℕ → ABKModel d}
    (hM : ∀ i, IsShellModel (M i) (γ i) cstar) (hRot : ∀ i, IsRotationInvariant (M i))
    (m : ℕ → ℤ) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    Tendsto (fun i ↦ ∫ ω, vecDot e (matVecMul (energyTensor (M i) (m i) (cube 0 (m i - 2)) ω) e)
      ∂(M i).P.toMeasure) atTop (𝓝 1) := by
  let Y (i : ℕ) (ω : ℤ → ShellField d) :=
    vecDot e (matVecMul (energyTensor (M i) (m i) (cube 0 (m i - 2)) ω) e)
  let r (i : ℕ) := sigmaBar (M i) (m i - 2) / sigmaBar (M i) (m i)
  have hr : Tendsto r atTop (𝓝 1) := by
    have hh (i : ℕ) : height (M i).nu (γ i) cstar (m i) (m i - 2) = 0 := by
      unfold height tau
      simp only [show m i - (m i - 2) - 2 = 0 by omega, Int.toNat_zero, Nat.cast_zero,
        mul_zero, Real.rpow_zero]
      rw [add_comm (molecularRatio _ _ _ _) 1, div_self, Real.log_one, mul_zero]
      apply ne_of_gt
      unfold molecularRatio
      positivity [hcstar.1, hγ i]
    have hlim : Tendsto (fun i ↦ height (M i).nu (γ i) cstar (m i) (m i - 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun i ↦ (hh i).symm
    have h := equi_sigmaBar_ratio_tendsto hd hcstar hγ hγ0 hM hRot (by intro i; omega) hlim
    rw [Real.exp_zero] at h
    simpa only [inv_div, inv_one] using h.inv₀ one_ne_zero
  obtain ⟨C, c, δ, hC, hc, hδ, hmoment⟩ :=
    cubeError_moment_le d hd cstar hcstar (3 / 4) (by norm_num)
  let A (i : ℕ) := C * Real.sqrt (2 * γ i)
  have hA (i : ℕ) : 0 ≤ A i := mul_nonneg (zero_le_one.trans hC) (Real.sqrt_nonneg _)
  have hA0 : Tendsto A atTop (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using ((hγ0.const_mul 2).sqrt.const_mul C)
  have hsmall : ∀ᶠ i in atTop, γ i < min δ (c / 2) :=
    hγ0.eventually (gt_mem_nhds (lt_min hδ (by positivity)))
  let K : ℝ := (9 : ℝ) ^ d
  let B (i : ℕ) := 4 * A i + 4 * A i ^ 2 + |r i - 1| +
    K * (Real.sqrt 2 * A i + 2 * A i ^ 2)
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, sub_self, abs_zero] using
      (((hA0.const_mul 4).add ((hA0.pow 2).const_mul 4)).add (hr.sub_const 1).abs).add
        (((hA0.const_mul (Real.sqrt 2)).add ((hA0.pow 2).const_mul 2)).const_mul K)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let t := ε / 2
  have ht : 0 < t := by dsimp only [t]; positivity
  have hrem : Tendsto (fun i ↦ (K + 1 + K / t) * B i) atTop (𝓝 0) := by
    simpa only [mul_zero] using hB.const_mul (K + 1 + K / t)
  filter_upwards [hsmall, hrem.eventually (gt_mem_nhds ht)] with i hi hBi
  let μ := (M i).P.toMeasure
  let l := m i - 2
  let I := cellIndex d l (m i)
  let : Fintype I := (finite_cellIndex d l (m i)).fintype
  let E (x : Vec d) (k : ℤ) := cubeError (M i) (m i) x k (1 / 32)
  let w (y : I) (ω : ℤ → ShellField d) := Real.sqrt 2 * E (latticePt l y.1) l ω +
    2 * E (latticePt l y.1) l ω ^ 2
  have hKi : (Fintype.card I : ℝ) = K := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    change ((cellIndex d l (m i)).ncard : ℝ) = _
    rw [TwoLevel.ncard_cellIndex_eq_pow (by dsimp only [l]; omega)]
    norm_num [l, K, Nat.mul_comm d 2, pow_mul]
  have hEi (x : Vec d) (k : ℤ) (hk : k ≤ m i) :
      Integrable (E x k) μ ∧ (∫ ω, E x k ω ∂μ) ≤ A i ∧
        Integrable (fun ω ↦ E x k ω ^ 2) μ ∧ (∫ ω, E x k ω ^ 2 ∂μ) ≤ A i ^ 2 := by
    let := neZero_of_model (M i)
    have hm : Measurable (E x k) := Root.measurable_rootAdjustedError (M i).nu_pos (R := 1)
      (one_mem _) x k (m i) (by norm_num) (Annealed.sigmaBar (M i) k).2
    have hnon (ω) : 0 ≤ E x k ω := homogErrorS_nonneg (by norm_num) _ _ _ _ _
    have hrange : (2 : ℝ) ≤ c / γ i := by
      apply (le_div_iff₀ (hγ i)).2
      linarith only [hi.trans_le (min_le_right δ (c / 2))]
    have h (p : ℕ) (hp : 1 ≤ p) (hp' : p ≤ 2) :
        eLpNorm (E x k) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (A i) := by
      have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp
      have hp₂ : (p : ℝ) ≤ 2 := by exact_mod_cast hp'
      rw [← ENNReal.ofReal_natCast]
      exact (hmoment (γ i) (hγ i) (hi.le.trans (min_le_left _ _)) (M i) (hM i) (hRot i)
        (m i) x k hk p hp₁ (hp₂.trans hrange)).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hp₂ (hγ i).le))
            (zero_le_one.trans hC)))
    have hmem (p : ℕ) (hp : 1 ≤ p) (hp' : p ≤ 2) : MemLp (E x k) (p : ℝ≥0∞) μ :=
      (h p hp hp').trans_lt ENNReal.ofReal_lt_top
    refine ⟨(hmem 1 (by decide) (by decide)).integrable (by norm_num), ?_,
      (hmem 2 (by decide) (by decide)).integrable_sq, ?_⟩
    · simpa only [pow_one] using equi_integral_pow_le hm hnon (p := 1) (by decide) (hA i)
        (h 1 (by decide) (by decide))
    · exact equi_integral_pow_le hm hnon (p := 2) (by decide) (hA i) (h 2 (by decide) (by decide))
  obtain ⟨hE, hEA, hE2, hEA2⟩ := hEi 0 (m i) le_rfl
  have hw (y : I) : Integrable (w y) μ ∧
      (∫ ω, w y ω ∂μ) ≤ Real.sqrt 2 * A i + 2 * A i ^ 2 := by
    obtain ⟨hf, hfA, hf2, hfA2⟩ := hEi (latticePt l y.1) l (by dsimp only [l]; omega)
    refine ⟨(hf.const_mul _).add (hf2.const_mul _), ?_⟩
    dsimp only [w]
    rw [integral_add (hf.const_mul _) (hf2.const_mul _), integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hfA (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hfA2 (by norm_num))
  let L (ω : ℤ → ShellField d) :=
    4 * E 0 (m i) ω + 4 * E 0 (m i) ω ^ 2 + |r i - 1| + ∑ y, w y ω
  have hL : Integrable L μ :=
    (((hE.const_mul _).add (hE2.const_mul _)).add (integrable_const _)).add
      (integrable_finsetSum _ fun y _ ↦ (hw y).1)
  have hLB : (∫ ω, L ω ∂μ) ≤ B i := by
    dsimp only [L, B]
    have h1 := integral_add (((hE.const_mul 4).add (hE2.const_mul 4)).add
      (integrable_const |r i - 1|)) (integrable_finsetSum (Finset.univ : Finset I) fun y _ ↦ (hw y).1)
    have h2 := integral_add ((hE.const_mul 4).add (hE2.const_mul 4))
      (integrable_const (μ := μ) |r i - 1|)
    have h3 := integral_add (hE.const_mul 4) (hE2.const_mul 4)
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2, h3, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
      one_smul, integral_finsetSum _ fun y _ ↦ (hw y).1]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun y _ ↦ (hw y).2)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hKi] at hsum
    linarith only [hsum, mul_le_mul_of_nonneg_left hEA (by norm_num : (0 : ℝ) ≤ 4),
      mul_le_mul_of_nonneg_left hEA2 (by norm_num : (0 : ℝ) ≤ 4)]
  have hK0 : 0 ≤ K + 1 + K / t := by dsimp only [K]; positivity
  have hpoint (ω : ℤ → ShellField d) : |Y i ω - 1| ≤ t + (K + 1 + K / t) * L ω := by
    have h := equi_central_error_le hd (M i) (m i) e he ω t ht
    simpa only [Y, L, r, E, K, w, l, finsum_eq_sum_of_fintype] using h
  have hmajor : Integrable (fun ω ↦ t + (K + 1 + K / t) * L ω) μ :=
    (integrable_const _).add (hL.const_mul _)
  have hmeas : Measurable (Y i) :=
    equi_measurable_energyTensor (M i) (m i) l 0 e (cube_sub_two_subset _ _)
  have hY : Integrable (fun ω ↦ Y i ω - 1) μ :=
    hmajor.mono' (hmeas.sub_const _).aestronglyMeasurable (Eventually.of_forall hpoint)
  rw [Real.dist_eq]
  change |(∫ ω, Y i ω ∂μ) - 1| < ε
  have hY' : Integrable (Y i) μ := by
    refine (hY.add (integrable_const (1 : ℝ))).congr (Eventually.of_forall fun ω ↦ ?_)
    exact sub_add_cancel (Y i ω) 1
  have hiY : (∫ ω, Y i ω - 1 ∂μ) = (∫ ω, Y i ω ∂μ) - 1 := by
    rw [integral_sub hY' (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [← hiY]
  calc
    _ ≤ ∫ ω, |Y i ω - 1| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (fun ω ↦ Y i ω - 1)
    _ ≤ ∫ ω, t + (K + 1 + K / t) * L ω ∂μ := integral_mono hY.abs hmajor hpoint
    _ = t + (K + 1 + K / t) * (∫ ω, L ω ∂μ) := by
      rw [integral_add (integrable_const _) (hL.const_mul _), integral_const, integral_const_mul,
        probReal_univ, one_smul]
    _ ≤ t + (K + 1 + K / t) * B i := add_le_add_right (mul_le_mul_of_nonneg_left hLB hK0) t
    _ < ε := by dsimp only [t] at hBi ⊢; linarith only [hBi]

end IntermittentField
