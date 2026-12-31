module

public import QuenchedIntermittency.Separation.Growth.Errors.Affine
import AnomalousScaling.FirstOrder.OneShell3.Tools
import AnomalousScaling.Model.BlockTyping.Basic
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-! # The active-shell second forcing from the drift bounds -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.Separation

/-- The two products defining (G_2) lie in (L^2(W)). With the drift sizes
expressed at the scale of (W), the active drift costs the parent excess
and the outer drift costs the parent oscillation. In Step 2 the respective
size parameters are (C_J x_K\bar\sigma_l) and
(C_J x_K 3^{-D_s/2}\bar\sigma_l). -/
theorem qigrowA_second_forcing (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (l : ℤ)
      (u : H1Function (cube x (l + 2))) (e : Vec d), vecNorm e = 1 →
      let W := cube x l
      let V := cube x (l + 2)
      let v := u.restrict (cube_isDomain x l).1 (compare_cube_mono x (show l ≤ l + 2 by omega))
      let ξ := affineSlope W (cube_isDomain x l) (v.memL2.toLp v.toFun)
      let a := vecDot e ξ
      let E := affineExcessScaled (l + 2) V u.toFun
      0 < a → vecNorm (ξ - a • e) ≤ a / 4 → E ≤ a →
      ∀ c : ℝ, IsAffineMinimizer W v.toFun c ξ →
      ∀ (A B : ℝ), 0 ≤ A → 0 ≤ B →
      ∀ (b bout : Vec d → Vec d), Continuous b → Continuous bout →
      (∀ y ∈ W, vecNorm (b y) ≤ A * (3 : ℝ) ^ (-l)) →
      (∀ y ∈ W, vecNorm (bout y) ≤ B * (3 : ℝ) ^ (-l)) →
      let G₂ := fun y ↦ (v.toFun y - affineEval c ξ y) • b y +
        (v.toFun y - volumeAverage W v.toFun) • bout y
      MemVectorL2 W G₂ ∧ normalizedL2On W (fun y ↦ vecNorm (G₂ y)) ≤ C * (A * E + B * a) := by
  obtain ⟨Cosc, hCosc, hosc⟩ := qigrowA_parent_oscillation d
  let P := 9 * Real.sqrt ((9 : ℝ) ^ d)
  let C := P * max 1 Cosc
  have hP : 0 < P := by dsimp only [P]; positivity
  have hC : 0 < C := mul_pos hP (zero_lt_one.trans_le (le_max_left ..))
  refine ⟨C, hC, ?_⟩
  intro x l u e he W V v ξ a E ha hcone hE c hmin A B hA hB b bout hb hbout hbs houts G₂
  have hW := isBox_cube x l
  have hV := isBox_cube x (l + 2)
  have hsub : W ⊆ V := compare_cube_mono x (by omega)
  have hvol : (volume V).toReal / (volume W).toReal = (9 : ℝ) ^ d := by
    change (volume (cube x (l + 2))).toReal / (volume (cube x l)).toReal = _
    rw [(compare_cube_domain x (l + 2)).2.2.2, (compare_cube_domain x l).2.2.2,
      zpow_add₀ three_ne_zero, mul_pow, mul_div_cancel_left₀ _ (by positivity)]
    norm_num
  have hcompare :
      (3 : ℝ) ^ (l + 2 - l) * Real.sqrt ((volume V).toReal / (volume W).toReal) = P := by
    rw [add_sub_cancel_left, hvol, zpow_two]
    norm_num [P]
  have hExcess : affineExcessScaled l W v.toFun ≤ P * E := by
    have hh := excess_le_of_subset_box hV hW hsub u.memL2
    rw [hcompare] at hh
    exact hh
  have hOsc : cubeOscillation W l v.toFun ≤ P * (Cosc * a) := by
    have hh := cubeOscillation_le_of_subset_box hV hW hsub u.memL2
    rw [hcompare] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hosc x l u e he ha hcone hE) hP.le)
  let : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2 hW.isBounded.measure_lt_top.ne
  let r := fun y ↦ v.toFun y - affineEval c ξ y
  let s := fun y ↦ v.toFun y - volumeAverage W v.toFun
  have hlin : MemLp (vecDot ξ) 2 (volume.restrict W) := by
    refine MemLp.ae_eq ?_ (Model.memLp_affine_sub (U := W) (U' := W) (V := W)
      Set.Subset.rfl Set.Subset.rfl hW.isBounded ξ 0 0 0)
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.restrict W)] with y hy
    simp only [hy, Pi.zero_apply, add_zero, vecDot_zero_left, sub_zero]
  have hr : MemLp r 2 (volume.restrict W) := v.memL2.sub ((memLp_const c).add hlin)
  have hs : MemLp s 2 (volume.restrict W) := v.memL2.sub (memLp_const _)
  let R := A * (3 : ℝ) ^ (-l)
  let S := B * (3 : ℝ) ^ (-l)
  have hR : 0 ≤ R := mul_nonneg hA (by positivity)
  have hS : 0 ≤ S := mul_nonneg hB (by positivity)
  let g := fun y ↦ R * |r y| + S * |s y|
  have hg : MemLp g 2 (volume.restrict W) := (hr.norm.const_mul R).add (hs.norm.const_mul S)
  have hpoint (y : Vec d) (hy : y ∈ W) : vecNorm (G₂ y) ≤ g y := by
    refine (chain_vecNorm_add_le (r y • b y) (s y • bout y)).trans ?_
    rw [chain_vecNorm_smul, chain_vecNorm_smul]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left (hbs y hy) (abs_nonneg _)).trans_eq (mul_comm _ _))
      ((mul_le_mul_of_nonneg_left (houts y hy) (abs_nonneg _)).trans_eq (mul_comm _ _))
  have hG : MemVectorL2 W G₂ := hg.mono'
    ((hr.aestronglyMeasurable.smul hb.aestronglyMeasurable).add
      (hs.aestronglyMeasurable.smul hbout.aestronglyMeasurable))
    ((ae_restrict_mem hW.measurableSet).mono fun y hy ↦
      (ShellField.norm_vec_le_vecNorm _).trans (hpoint y hy))
  refine ⟨hG, ?_⟩
  have hv := AnomalousScaling.FirstOrder.os3_memLp_vecNorm hG
  have hle : normalizedL2On W (fun y ↦ vecNorm (G₂ y)) ≤ normalizedL2On W g := by
    rw [normalizedL2On_eq_toReal_eLpNorm_div hv, normalizedL2On_eq_toReal_eLpNorm_div hg]
    refine div_le_div_of_nonneg_right (ENNReal.toReal_mono hg.eLpNorm_ne_top ?_) (Real.sqrt_nonneg _)
    apply eLpNorm_mono_ae_real hv.aestronglyMeasurable
    exact (ae_restrict_mem hW.measurableSet).mono fun y hy ↦ by
      rw [Real.norm_of_nonneg (vecNorm_nonneg _)]
      exact hpoint y hy
  have hgsize : normalizedL2On W g ≤ R * normalizedL2On W r + S * normalizedL2On W s := by
    refine (normalizedL2On_add_le (hr.norm.const_mul R) (hs.norm.const_mul S)).trans_eq ?_
    rw [normalizedL2On_const_mul, normalizedL2On_const_mul, abs_of_nonneg hR, abs_of_nonneg hS]
    change R * normalizedL2On W (fun y ↦ ‖r y‖) + S * normalizedL2On W (fun y ↦ ‖s y‖) = _
    rw [normalizedL2On_eq_toReal_eLpNorm_div hr.norm, normalizedL2On_eq_toReal_eLpNorm_div hr,
      normalizedL2On_eq_toReal_eLpNorm_div hs.norm, normalizedL2On_eq_toReal_eLpNorm_div hs,
      eLpNorm_norm r hr.aestronglyMeasurable, eLpNorm_norm s hs.aestronglyMeasurable]
  calc
    _ ≤ R * normalizedL2On W r + S * normalizedL2On W s := hle.trans hgsize
    _ = A * affineExcessScaled l W v.toFun + B * cubeOscillation W l v.toFun := by
      have hh : normalizedL2On W r = affineExcessRaw W v.toFun := hmin
      dsimp only [R, S]
      rw [hh, affineExcessScaled, cubeOscillation]
      ring
    _ ≤ A * (P * E) + B * (P * (Cosc * a)) :=
      add_le_add (mul_le_mul_of_nonneg_left hExcess hA) (mul_le_mul_of_nonneg_left hOsc hB)
    _ ≤ C * (A * E + B * a) := by
      have hE₀ : 0 ≤ E := mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)
      have hPC : P ≤ C := (mul_one P).symm.le.trans (mul_le_mul_of_nonneg_left (le_max_left ..) hP.le)
      have hPO : P * Cosc ≤ C := mul_le_mul_of_nonneg_left (le_max_right ..) hP.le
      rw [show A * (P * E) + B * (P * (Cosc * a)) = P * (A * E) + P * Cosc * (B * a) by ring, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hPC (mul_nonneg hA hE₀))
        (mul_le_mul_of_nonneg_right hPO (mul_nonneg hB ha.le))

end QuenchedIntermittency.Separation
