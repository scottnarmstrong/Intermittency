module

public import AnomalousScaling.Model.Core.Model
public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
public import Algsuperdiff.Section3.Probability.TwoTermOrlicz
import AnomalousScaling.Prelim.HomogModel.Observables
import Algsuperdiff.Frozen.Section3.HomogenizationStep
import Algsuperdiff.Section3.Cutoff.Symmetry
import Algsuperdiff.Section3.Provider.Tail.TailSqrt
import Algsuperdiff.Section4.Provider.GoodEvents.InductionState
import Homogenization.CoarseGraining.OriginCubeOpenBridge

/-! # The common response tail below the infrared cutoff -/

public section

open MeasureTheory Homogenization Homogenization.IndependentSums
open Algsuperdiff.Section3 Cutoff
open Algsuperdiff.Section4.Provider.GoodEvents

namespace AnomalousScaling.Prelim

variable {d : ℕ}

private theorem coarseJ_le_of_directions {U : Set (Vec d)} {a : CoeffField d} {σ b : ℝ}
    (hb : 0 ≤ b) (h : ∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
      ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) a ≤ b ∧
        ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) (adjointCoeffField a) ≤ b) :
    coarseJ U a σ ≤ b := by
  unfold coarseJ
  rcases (coarseJValueSet U a σ).eq_empty_or_nonempty with hempty | hne
  · simpa only [hempty, Real.sSup_empty] using hb
  · refine csSup_le hne ?_
    rintro _ ⟨e, he, rfl⟩
    exact max_le (h e he).1 (h e he).2

/-- AZ Lemma `l.pre.homog`(c) on an arbitrary rotated cube. The witnesses control
the two-sided response for every admissible cutoff on the same full-measure event. -/
theorem homog_coarseJ_sup_tail (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C Chom γ₀ : ℝ, 1 ≤ C ∧ 8 ≤ Chom ∧ γ₀ ∈ Set.Ioc 0 (1 / 4) ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → ∀ (m : ℤ) (ε : ℝ), ε ∈ Set.Ioc 0 (1 / 2) → γ ≤ ε / C →
          ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ x : Vec d,
            ∃ Y Z : ShellSeq d → ℝ, Measurable Y ∧ Measurable Z ∧
              (∀ᵐ ω ∂M.P.toMeasure, ∀ L : ℤ, (L : ℝ) ≤ (m : ℝ) - Chom * |Real.log ε| →
                coarseJ (rotCube R x m) (coeffField M.nu L ω).toFun
                  (Annealed.sigmaBar M L) ≤ Y ω + Z ω) ∧
              IsBigOWith M.P.toMeasure (gammaSigma 1) Y (C * ε * γ) ∧
              IsBigOWith M.P.toMeasure (gammaSigma (1 / 4)) Z (C * ε * Real.exp (-1 / (C * γ))) := by
  obtain ⟨H, hH, hhom⟩ := Algsuperdiff.Frozen.Section3.homogenization_step d
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  obtain ⟨B, hB6, hB, hABK⟩ := exists_allScalesInductionState_ge d 15
  have hB0 : 0 < B := (by norm_num : (0 : ℝ) < 6).trans_le hB6
  let E₀ := B * cstar⁻¹
  have hE₀pos : 0 < E₀ := by dsimp only [E₀]; positivity
  let a := 2 * E₀⁻¹ ^ 3
  have ha : 0 < a := by dsimp only [a]; positivity
  let C := max (max 1 (H * E₀ ^ 2)) (max (6 * E₀ ^ 2) (max 162 a⁻¹))
  let Chom := max 8 H
  have hC : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC0 := zero_lt_one.trans_le hC
  have hCH : H * E₀ ^ 2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCE : 6 * E₀ ^ 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCR : 162 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCa : a⁻¹ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let gate := B⁻¹ ^ 10 * cstar ^ 10
  have hgate : 0 < gate := by dsimp only [gate]; positivity
  refine ⟨C, Chom, min (1 / 4) gate, hC, le_max_left _ _,
    ⟨lt_min (by norm_num) hgate, min_le_left _ _⟩,
    fun γ M hM hrot hg m ε hε hγε R hR x ↦ ?_⟩
  obtain ⟨hγ, hcs, _⟩ := hM
  have hγ0 : 0 < γ := hγ ▸ M.shellPrefix.gamma_pos
  have hg' : M.gamma ≤ B⁻¹ ^ 10 * (Disorder.cstar M) ^ 10 := by
    rw [hγ, hcs]
    exact hg.trans (min_le_right _ _)
  obtain ⟨E, hEval, hEγ, hall⟩ := hABK M hg'
  have hEeq : (E : ℝ) = E₀ := by rw [hEval, hcs]
  have hE := mul_cstarInv_le_of_budget M hEval hB
  have hgateε : M.gamma ≤ H⁻¹ * (E : ℝ)⁻¹ ^ 2 * ε := by
    rw [hγ, hEeq]
    calc
      γ ≤ ε / C := hγε
      _ = C⁻¹ * ε := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ (H * E₀ ^ 2)⁻¹ * ε :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hCH) hε.1.le
      _ = _ := by rw [mul_inv, inv_pow]
  obtain ⟨U, V, _, _, hA, hB', _, hUm, hVm, hdom, hU, hV⟩ :=
    hhom M m E hE hEγ (hall (m - 1)).2 ε hε hgateε
  let N := negateCutoffSample (d := d)
  have hN : MeasurePreserving N (cutoffSampleLaw M).toMeasure (cutoffSampleLaw M).toMeasure :=
    ⟨measurable_negateCutoffSample, map_negateCutoffSample_cutoffSampleLaw M⟩
  obtain ⟨T, hT, hframe⟩ := exists_homogFrameSample M hrot hR x
  have hNT := hN.comp hT
  let Y : ShellSeq d → ℝ := fun ω ↦ max 0 (U (T ω)) + max 0 (U (N (T ω)))
  let Z : ShellSeq d → ℝ := fun ω ↦ max 0 (V (T ω)) + max 0 (V (N (T ω)))
  have hY₁ := homogFrame_isBigOWith_comp hT (measurable_const.max hUm)
    (Algsuperdiff.Section3.Provider.Tail.isBigOWith_max_zero hA hU)
  have hY₂ := homogFrame_isBigOWith_comp hNT (measurable_const.max hUm)
    (Algsuperdiff.Section3.Provider.Tail.isBigOWith_max_zero hA hU)
  have hZ₁ := homogFrame_isBigOWith_comp hT (measurable_const.max hVm)
    (Algsuperdiff.Section3.Provider.Tail.isBigOWith_max_zero hB' hV)
  have hZ₂ := homogFrame_isBigOWith_comp hNT (measurable_const.max hVm)
    (Algsuperdiff.Section3.Provider.Tail.isBigOWith_max_zero hB' hV)
  refine ⟨Y, Z, (measurable_const.max (hUm.comp hT.measurable)).add
    (measurable_const.max (hUm.comp hNT.measurable)),
    (measurable_const.max (hVm.comp hT.measurable)).add
      (measurable_const.max (hVm.comp hNT.measurable)), ?_, ?_, ?_⟩
  · filter_upwards [hframe, hT.quasiMeasurePreserving.ae hdom, hNT.quasiMeasurePreserving.ae hdom,
      hT.quasiMeasurePreserving.ae (Observable.ae_forall_coefficientScale_cutoffResponseJ_eq_literal M m),
      hNT.quasiMeasurePreserving.ae (Observable.ae_forall_coefficientScale_cutoffResponseJ_eq_literal M m)]
      with ω hω hpr hadj hprEq hadjEq L hL
    rw [rotCube, cube, coarseJ_image_rigid hR, ← hω L]
    apply coarseJ_le_of_directions (by dsimp only [Y, Z]; positivity)
    intro e he
    have hLH : (L : ℝ) ≤ (m : ℝ) - H * |Real.log ε| := hL.trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_right 8 H) (abs_nonneg _)) _)
    let i := (⟨(L, ⟨e, he⟩), hLH⟩ :
      {p : ℤ × {e : Vec d // Book.Ch02.vecNorm e = 1} //
        (p.1 : ℝ) ≤ (m : ℝ) - H * |Real.log ε|})
    have hp := hpr i
    have ht := hadj i
    change Observable.cutoffResponseJ M m L e (T ω) ≤ U (T ω) + V (T ω) at hp
    change Observable.cutoffResponseJ M m L e (N (T ω)) ≤ U (N (T ω)) + V (N (T ω)) at ht
    rw [hprEq, ResponseJ_cubeSet_originCube_eq_openCubeSet] at hp
    simp only [Function.comp_apply] at hadjEq
    rw [hadjEq, ResponseJ_cubeSet_originCube_eq_openCubeSet,
      show N (T ω) = negateCutoffSample (T ω) from rfl,
      coefficientCutoff_negateCutoffSample_eq_adjoint] at ht
    have hYp : U (T ω) ≤ Y ω :=
      (le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _))
    have hVp : V (T ω) ≤ Z ω :=
      (le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _))
    have hYa : U (N (T ω)) ≤ Y ω :=
      (le_max_right _ _).trans (le_add_of_nonneg_left (le_max_left _ _))
    have hVa : V (N (T ω)) ≤ Z ω :=
      (le_max_right _ _).trans (le_add_of_nonneg_left (le_max_left _ _))
    exact ⟨hp.trans (add_le_add hYp hVp), ht.trans (add_le_add hYa hVa)⟩
  · refine (Algsuperdiff.Section3.Provider.Tail.isBigOWith_gammaSigma_add_of_nonneg
      (by norm_num : (0 : ℝ) < 1) hA.le hA.le hY₁ hY₂).mono_scale ?_
    rw [max_self, inv_one, Real.rpow_one, max_eq_left
      ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)),
      mul_one, hEeq, hγ]
    calc
      _ = (6 * E₀ ^ 2) * ε * γ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCE hε.1.le) hγ0.le
  · refine (Algsuperdiff.Section3.Provider.Tail.isBigOWith_gammaSigma_add_of_nonneg
      (by norm_num : (0 : ℝ) < 1 / 4) hB'.le hB'.le hZ₁ hZ₂).mono_scale ?_
    have hrare : Real.exp (-(a * γ⁻¹)) ≤ Real.exp (-1 / (C * γ)) := by
      rw [neg_div, one_div, mul_inv]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr ha) hCa) (by positivity)))
    rw [max_self, hEeq, hγ, max_eq_left
      ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num))]
    norm_num
    calc
      _ = 162 * ε * Real.exp (-(a * γ⁻¹)) := by dsimp only [a]; ring_nf
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hCR hε.1.le) hrare
        (Real.exp_pos _).le (mul_nonneg hC0.le hε.1.le)

end AnomalousScaling.Prelim
