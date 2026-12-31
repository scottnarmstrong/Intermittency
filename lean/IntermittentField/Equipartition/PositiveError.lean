module

public import IntermittentField.Frozen.Defs.structureFn
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.sigmaBar
import IntermittentField.Equipartition.Comparison
import IntermittentField.Frozen.cubeError_moment_le
import IntermittentField.Frozen.eq_cubeMatrix_iff
import IntermittentField.Dissipation.Moments.Osc.Directional
import IntermittentField.Dissipation.Moments.Osc.Products
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Root.Moments.Centre
import AnomalousScaling.TwoLevel.Window.Objects

/-! The averaged positive part of the column square minus the normalized cell energy. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology AnomalousScaling Homogenization
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace IntermittentField

private theorem equi_error_lintegral_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ ω, 0 ≤ f ω)
    {p A : ℝ} (hp : 0 < p) (hA : 0 ≤ A)
    (h : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal A) :
    (∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂μ) ≤ ENNReal.ofReal (A ^ p) := by
  have he (ω : Ω) : ENNReal.ofReal (f ω ^ p) = ‖f ω‖ₑ ^ p := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (hn ω) hp.le, Real.enorm_of_nonneg (hn ω)]
  simp_rw [he]
  rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hp, ← ENNReal.ofReal_rpow_of_nonneg hA hp.le]
  apply ENNReal.rpow_le_rpow _ hp.le
  rwa [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at h

/-- After weighting the error by the column square, its expectation vanishes. -/
theorem tendsto_equi_positive_error {d : ℕ} (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {γ : ℕ → ℝ} (hγ : ∀ i, 0 < γ i)
    (hγ0 : Tendsto γ atTop (𝓝 0)) {M : ℕ → ABKModel d}
    (hM : ∀ i, IsShellModel (M i) (γ i) cstar) (hRot : ∀ i, IsRotationInvariant (M i))
    {m n : ℕ → ℤ} (hn : ∀ i, n i + 2 ≤ m i) (e : Vec d) (he : vecNorm e = 1)
    {K : ℝ} (hK : ∀ᶠ i in atTop, structureFn (M i) e 4 (m i) (n i) (hn i) ≤ ENNReal.ofReal K) :
    haveI : NeZero d := ⟨by omega⟩
    Tendsto (fun i ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n i) (m i - 2)) fun y ↦
      max (vecNorm (matVecMul (cubeMatrix (M i).nu_pos (m i) 0 (cube (latticePt (n i) y) (n i)) ω) e) ^ 2 -
        (sigmaBar (M i) (m i) / sigmaBar (M i) (n i)) *
          vecDot e (matVecMul (energyTensor (M i) (m i) (cube (latticePt (n i) y) (n i)) ω) e)) 0)
          ∂(M i).P.toMeasure) atTop (𝓝 0) := by
  obtain ⟨C, c, δ, hC, hc, hδ, hmoment⟩ :=
    cubeError_moment_le d hd cstar hcstar (3 / 4) (by norm_num)
  let J := 4 * (C * Real.sqrt 2) ^ 2 + 8 * (2 * C) ^ 4
  let A := (d : ℝ) ^ 2 * max K 0
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (le_max_right _ _)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hrem : Tendsto (fun i ↦ ENNReal.ofReal (Real.sqrt (γ i) * (A + J))) atTop (𝓝 0) := by
    have ht : Tendsto (fun i ↦ Real.sqrt (γ i) * (A + J)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, zero_mul] using hγ0.sqrt.mul_const (A + J)
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rw [ENNReal.ofReal_zero] at hh
    exact hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrem
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hK, hγ0.eventually (gt_mem_nhds (lt_min hδ
    (lt_min (show 0 < c / 4 by positivity) zero_lt_one)))] with i hi hsmall
  let := neZero_of_model (M i)
  let μ := (M i).P.toMeasure
  let I := cellIndex d (n i) (m i - 2)
  let : Fintype I := (finite_cellIndex d _ _).fintype
  let : Nonempty I := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d _ _⟩⟩
  let x (y : I) := latticePt (n i) y.1
  let Q (y : I) := cube (x y) (n i)
  let X (y : I) (ω : ℤ → ShellField d) :=
    vecNorm (matVecMul (cubeMatrix (M i).nu_pos (m i) 0 (Q y) ω) e) ^ 2
  let E (y : I) := cubeError (M i) (m i) (x y) (n i) (1 / 32)
  let w (y : I) (ω : ℤ → ShellField d) := Real.sqrt 2 * E y ω + 2 * E y ω ^ 2
  let s := Real.sqrt (γ i)
  let W (y : I) (ω : ℤ → ShellField d) := w y ω / s
  have hs : 0 < s := Real.sqrt_pos.2 (hγ i)
  have hs₂ : s ^ 2 = γ i := Real.sq_sqrt (hγ i).le
  have hQ (y : I) : Q y ⊆ cube 0 (m i) := by
    have h := cell_subset_cube (hn i) (z := 0) (z' := y.1) (by simpa only [sub_zero] using y.2)
    change Q y ⊆ cube (latticePt (n i) 0) (m i) at h
    simpa only [TwoLevel.latticePt_zero] using h
  have hnm : n i ≤ m i := by have := hn i; omega
  have hE (y : I) : Measurable (E y) := Root.measurable_rootAdjustedError (M i).nu_pos
    (R := 1) (one_mem _) _ _ _ (by norm_num) (Annealed.sigmaBar (M i) (n i)).2
  have hE₀ (y : I) (ω : ℤ → ShellField d) : 0 ≤ E y ω :=
    homogErrorS_nonneg (by norm_num) _ _ _ _ _
  have hW (y : I) : Measurable (W y) :=
    (((hE y).const_mul _).add ((hE y).pow_const (2 : ℕ) |>.const_mul _)).div_const _
  have hW₀ (y : I) (ω : ℤ → ShellField d) : 0 ≤ W y ω := by
    dsimp only [W, w]
    positivity [hE₀ y ω, hs]
  have hXeq (y : I) (ω : ℤ → ShellField d) :
      X y ω = vecNorm (cubeAverage (M i).nu_pos (m i) 0 ω (Q y) e) ^ 2 := by
    dsimp only [X]
    rw [(eq_cubeMatrix_iff (M i).nu_pos (m i) 0 (Q y)
      (cube_isDomain _ _) (hQ y) ω _).1 rfl e]
  have hc' (y : I) : SecondOrder.soCentre (n i) (n i + 2) y = y.1 := by
    apply SecondOrder.soCentre_eq le_rfl
    · simp
    · simp only [sub_self, add_sub_cancel_right]
      exact Proof.recurrence_zero_mem_cellIndex d _ _
  have hXm (y : I) : Measurable (X y) := by
    change Measurable (fun ω ↦ X y ω)
    simp_rw [hXeq]
    simpa only [hc'] using
      (osc_measurable_ancestor_norm (M i) e (le_refl (n i)) (hn i) y).pow_const (2 : ℕ)
  have hX₂ : (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ X y ω ^ (2 : ℝ)) ∂μ) ≤ ENNReal.ofReal A := by
    have hh := osc_ancestor_moment_le hd hcstar (M i) (hM i) (hRot i) e he (le_refl (n i))
      (hn i) (p := 4) (by norm_num)
    simp only [hc'] at hh
    simp_rw [hXeq, Real.rpow_two, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide]
    rw [show (4 : ℝ) / 2 = 2 by norm_num] at hh
    simp_rw [Real.rpow_two, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at hh
    exact hh.trans (by
      dsimp only [A]
      rw [ENNReal.ofReal_mul (sq_nonneg _)]
      exact mul_le_mul' le_rfl (hi.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
  have hW₂ : (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ W y ω ^ (2 : ℝ)) ∂μ) ≤ ENNReal.ofReal J := by
    refine osc_lintegral_cellAvg_le μ I (fun y ↦ ?_)
      (fun y ω ↦ by rw [Real.rpow_two]; exact sq_nonneg _) ?_
    · simpa only [Real.rpow_two] using (hW y).pow_const (2 : ℕ)
    · intro y
      have hpow (p : ℕ) (hp : 1 ≤ p) (hp' : p ≤ 4) :
          (∫⁻ ω, ENNReal.ofReal (E y ω ^ p) ∂μ) ≤ ENNReal.ofReal ((C * Real.sqrt (p * γ i)) ^ p) := by
        have hpp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
        simp only [← Real.rpow_natCast]
        apply equi_error_lintegral_pow (hE y) (hE₀ y) hpp (by positivity)
        apply hmoment (γ i) (hγ i) (hsmall.le.trans (min_le_left _ _)) (M i) (hM i) (hRot i)
          (m i) (x y) (n i) hnm p (by exact_mod_cast hp)
        apply (le_div_iff₀ (hγ i)).2
        have hp₄ : (p : ℝ) ≤ 4 := by exact_mod_cast hp'
        have hγc := hsmall.le.trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith only [mul_le_mul_of_nonneg_right hp₄ (hγ i).le, hγc]
      have h₂ := hpow 2 (by decide) (by decide)
      have h₄ := hpow 4 (by decide) (by decide)
      push_cast at h₂ h₄
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h₂
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h₄
      calc
        _ ≤ ∫⁻ ω, ENNReal.ofReal ((γ i)⁻¹ * (4 * E y ω ^ 2 + 8 * E y ω ^ 4)) ∂μ := by
          apply lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
          dsimp only [W]
          rw [Real.rpow_two, div_pow, hs₂, ← div_eq_inv_mul]
          apply div_le_div_of_nonneg_right _ (hγ i).le
          dsimp only [w]
          nlinarith only [sq_nonneg (Real.sqrt 2 * E y ω - 2 * E y ω ^ 2),
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ _ := by
          simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr (hγ i).le),
            ENNReal.ofReal_add (by positivity : 0 ≤ 4 * E y _ ^ 2) (by positivity : 0 ≤ 8 * E y _ ^ 4),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
          rw [lintegral_const_mul, lintegral_add_left, lintegral_const_mul, lintegral_const_mul]
          · refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl h₂)
              (mul_le_mul' le_rfl h₄))).trans ?_
            rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ← ENNReal.ofReal_add (by positivity)
                (by positivity), ← ENNReal.ofReal_mul (inv_nonneg.mpr (hγ i).le)]
            apply ENNReal.ofReal_le_ofReal
            change (γ i)⁻¹ * (4 * (C * (Real.sqrt 2 * s)) ^ 2 +
              8 * (C * (2 * s)) ^ 4) ≤ J
            have h₄s : s ^ 4 = (γ i) ^ 2 := by rw [← hs₂]; ring
            have hγ₁ := hsmall.le.trans ((min_le_right _ _).trans (min_le_right _ _))
            calc
              _ = 4 * (C * Real.sqrt 2) ^ 2 + 8 * (2 * C) ^ 4 * γ i := by
                rw [← mul_assoc C, mul_pow _ s, hs₂, ← mul_assoc C, mul_pow _ s, h₄s]
                field_simp [(hγ i).ne']
              _ ≤ J := by
                dsimp only [J]
                simpa only [mul_one] using add_le_add (le_refl (4 * (C * Real.sqrt 2) ^ 2))
                  (mul_le_mul_of_nonneg_left hγ₁ (show 0 ≤ 8 * (2 * C) ^ 4 by positivity))
          all_goals fun_prop
  have hp := osc_product_moment_le μ I hs.le (p := 1) (by norm_num) hA hJ hXm hW
    (fun _ _ ↦ sq_nonneg _) hW₀ (by simpa only [mul_one] using hX₂)
    (by simpa only [mul_one] using hW₂)
  simp only [Real.rpow_one] at hp
  refine le_trans (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_) hp
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) (Nat.cast_nonneg _)
  let D := (sigmaBar (M i) (m i) / sigmaBar (M i) (n i)) *
    vecDot e (matVecMul (energyTensor (M i) (m i) (Q y) ω) e)
  change max (X y ω - D) 0 ≤ s * (X y ω * W y ω)
  have hcancel : s * (X y ω * W y ω) = X y ω * w y ω := by
    dsimp only [W]
    rw [← mul_div_assoc, ← mul_div_assoc, mul_comm s, mul_div_cancel_right₀ _ hs.ne']
  rw [hcancel]
  have hw : 0 ≤ w y ω := by dsimp only [w]; positivity [hE₀ y ω]
  apply max_le _ (mul_nonneg (sq_nonneg _) hw)
  have hpoint : X y ω ≤ (1 + w y ω) * D := by
    convert equi_cubeMatrix_sq_le hd (M i) (m i) (n i) (x y) (hQ y) ω e using 1
    dsimp only [w]
    ring
  rcases le_total (X y ω) D with h | h
  · exact (sub_nonpos.mpr h).trans (mul_nonneg (sq_nonneg _) hw)
  · linarith only [hpoint, mul_le_mul_of_nonneg_right h hw]

end IntermittentField
