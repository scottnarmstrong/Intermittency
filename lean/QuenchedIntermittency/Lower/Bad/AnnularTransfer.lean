module

public import QuenchedIntermittency.Lower.Energy.SmallCube
public import QuenchedIntermittency.Moments.Window.Resample.Defs
public import IntermittentField.Exponents.Joining.Chain.Event
public import IntermittentField.Exponents.Replacement.Setup
import QuenchedIntermittency.Moments.Annuli.Main
import QuenchedIntermittency.Moments.Window.Spatial.Det
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Exports.MatrixOperatorNormP3
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Frozen.eq_solution_iff
import IntermittentField.Exponents.Joining.Window.Pair

/-! # Exterior energy of the resampling difference

The first estimate in sections/05-lower.tex:34 follows from Lemma 5.2 on
one annulus and Lemma 7.1 on its containing cube.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Weighted IntermittentField
open QuenchedIntermittency.Moments
open scoped ENNReal
open SpontaneousStochasticity.CutoffRegularity
open Algsuperdiff.Section4.Provider.ExcessDecay (grad_ae_eq_of_toFun_ae_eq)

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

private theorem qilowB_annuli_one (hd : 2 ≤ d) :
    ∃ D : ℝ, 0 < D ∧ ∀ (M : ABKModel d) (z x : Vec d) (m i : ℤ)
      (ω η : ℤ → ShellField d) (u v : H1Function (cube z m)) (C₃ : ℝ),
      cube x (i + 2) ⊆ cube z m →
      Set.EqOn (coeffField M.nu m ω) (coeffField M.nu m η) (cube z m \ cube x i) →
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) u 0 →
      IsDivFormWeakSolutionOn (coeffField M.nu m η) (cube z m) v 0 →
      (∃ w : H10Function (cube z m), w.toH1Function = u - v) →
      qiresampleZ M (i - 2) m (fun k : Fin (exjN d + 1) ↦ exreplCentre x i (exjIdx k)) ω ≤ C₃ →
      IntegrableOn (fun p ↦ M.nu * vecNormSq ((u - v).grad p)) (cube z m \ cube x (i + 2)) ∧
        ∫ p in cube z m \ cube x (i + 2), M.nu * vecNormSq ((u - v).grad p) ≤
          D * (C₃ ^ 4 * ∫ p in exreplAnnulus x i, M.nu * vecNormSq (v.grad p)) := by
  obtain ⟨D, hD, H⟩ := qiann_energy_annuli.{0} d hd
  refine ⟨D, hD, fun M z x m i ω η u v C₃ hsub hag hu hv htrace hann ↦ ?_⟩
  let a := coeffField M.nu m ω
  let b := coeffField M.nu m η
  have hU := cube_isDomain z m
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2.1
  let centres (k : Fin (exjN d + 1)) := exreplCentre x i (exjIdx k)
  let S := volumeAverageMat (rotCube 1 (centres 0) (i - 2)) (TwoLevel.shellBand ω (i - 2) m)
  have hS := qiresample_H_skew ω (centres 0) (i - 2) m
  have hAnn := H z m i Unit (fun _ ↦ x) (fun _ ↦ hsub)
    (fun p q hpq ↦ (hpq (Subsingleton.elim p q)).elim) M.nu M.nu_pos a b ha
    (Filter.Eventually.of_forall (FirstOrder.osa_symmPart_coeffField M.nu m ω))
    (by filter_upwards [ae_restrict_mem hU.1.measurableSet] with y hy hy'
        exact hag ⟨hy, hy' ()⟩) u v hu hv htrace (fun _ ↦ S) (fun _ ↦ hS)
      (fun _ ↦ sigmaBar M (i - 2)) (fun _ ↦ C₃) (fun _ ↦ (Annealed.sigmaBar M _).2)
      (fun _ k hk ↦ by
        obtain ⟨j, rfl⟩ := exjIdx_surj hk
        exact (qiresampleZ_ge M (i - 2) m centres ω j).trans hann)
  have hUnion : (⋃ _ : Unit, cube x (i + 2)) = cube x (i + 2) := Set.iUnion_const _
  rw [hUnion, Fintype.sum_unique, Fintype.sum_unique] at hAnn
  have heNonneg : 0 ≤ ∫ p in cube x i, M.nu * vecNormSq (u.grad p) :=
    integral_nonneg fun _ ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)
  have hInt : IntegrableOn (fun p ↦ M.nu * vecNormSq ((u - v).grad p)) (cube z m) := hAnn.2.1
  exact ⟨hInt.mono_set Set.sdiff_subset, (le_add_of_nonneg_left heNonneg).trans hAnn.2.2⟩

private theorem qilowB_full_error (M : ABKModel d) (z : Vec d) (m : ℤ) (ω : ℤ → ShellField d)
    {C₃ : ℝ} (htop : qiresampleZ M m m (N := 0) (fun _ ↦ z) ω ≤ C₃) :
    1 + 2 * homogErrorS (1 / 16) 1 z m (coeffField M.nu m ω) (sigmaBar M m) ≤ 2 * C₃ := by
  have htop' := qiresampleZ_ge M m m (N := 0) (fun _ ↦ z) ω 0
  have hzero : volumeAverageMat (rotCube (1 : Mat d) z m) (TwoLevel.shellBand ω m m) = 0 := by
    ext i j
    change volumeAverage _ (fun y ↦ TwoLevel.shellBand ω m m y i j) = 0
    simp only [TwoLevel.shellBand, sub_self, Matrix.zero_apply, volumeAverage, integral_zero, mul_zero]
  have hTh := htop'.trans htop
  rw [hzero] at hTh
  simp only [sub_zero] at hTh
  change 1 + homogErrorS (1 / 32) 1 z m (coeffField M.nu m ω) (sigmaBar M m) ≤ C₃ at hTh
  have : homogErrorS (1 / 16) 1 z m (coeffField M.nu m ω) (sigmaBar M m) ≤
      homogErrorS (1 / 32) 1 z m (coeffField M.nu m ω) (sigmaBar M m) := homogErrorS_antitone (by norm_num : (0 : ℝ) < 1 / 32)
      (by norm_num : (1 / 32 : ℝ) ≤ 1 / 16) 1 z m (coeffField M.nu m ω) (sigmaBar M m)
  linarith only [this, hTh]

/-- At every sample where the depth estimate holds, agreement off the
resampled cube bounds the exterior gradient energy of the affine solutions'
difference. The annular budget uses the original coefficients. -/
theorem qilowB_annular_energy (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ (kC : ℕ) (C1 Creg Cα γSS C : ℝ), 11 ≤ kC ∧ 2 ≤ C1 ∧ 1 ≤ Creg ∧ 1 ≤ Cα ∧ 0 < γSS ∧
      γSS ≤ 1 / 32 ∧ Cα * Real.sqrt γSS ≤ 1 / 8 ∧ 0 < C ∧
      ∀ γ ≤ γSS, ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar),
        ∀ α : ℝ, 0 < α → α ≤ 1 - Cα * Real.sqrt γ → ∀ (z : Vec d) (m : ℤ),
        let X := literalCutoffDepth (ivbridge_shellLaw M hM hcstar) ⟨M.nu, M.nu_pos⟩ C1 α kC m z
        Measurable X ∧
        (∀ j : ℕ, M.P.toMeasure {η | j ≤ X η} ≤
          ENNReal.ofReal (Creg * Real.exp (2 * Creg) * Real.exp (-(2 * j)))) ∧
        ∀ᵐ η ∂M.P.toMeasure, ∀ (ω : ℤ → ShellField d) (ξ x : Vec d) (i : ℤ) (C₃ : ℝ),
          x ∈ cube z (m - 1) → cube x (i + 2) ⊆ cube z m →
          (X η : ℤ) ≤ m - i - 2 → vecNorm ξ = 1 →
          Set.EqOn (coeffField M.nu m ω) (coeffField M.nu m η) (cube z m \ cube x i) →
          qiresampleZ M m m (N := 0) (fun _ ↦ z) η ≤ C₃ →
          qiresampleZ M (i - 2) m
            (fun k : Fin (exjN d + 1) ↦ exreplCentre x i (exjIdx k)) ω ≤ C₃ →
          let a := coeffField M.nu m ω
          let b := coeffField M.nu m η
          ∃ u v : H1Function (cube z m),
            IsDivFormWeakSolutionOn a (cube z m) u 0 ∧ IsDivFormWeakSolutionOn b (cube z m) v 0 ∧
            u.grad =ᵐ[volume.restrict (cube z m)] solutionGrad (cube z m) (cube_isDomain z m) a
              (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain z m).2.1) ξ 0 ∧
            v.grad =ᵐ[volume.restrict (cube z m)] solutionGrad (cube z m) (cube_isDomain z m) b
              (coeffField_isUniformlyElliptic M.nu_pos m η (cube_isDomain z m).2.1) ξ 0 ∧
            IntegrableOn (fun y ↦ M.nu * vecNormSq ((u - v).grad y)) (cube z m \ cube x (i + 2)) ∧
            ∫ y in cube z m \ cube x (i + 2), M.nu * vecNormSq ((u - v).grad y) ≤
              C * C₃ ^ 6 * (3 : ℝ) ^ (-((d : ℝ) - 2 + 2 * α) * ((m - i - 2 : ℤ) : ℝ)) *
                (3 : ℝ) ^ ((d : ℝ) * (m : ℝ)) * sigmaBar M m := by
  obtain ⟨kC, C1, Creg, Cα, γSS, hkC, hC1, hCreg, hCα, hγ, hγ₁, hγ₂, Hdepth⟩ :=
    qienergy_small_cube d cstar hcstar
  obtain ⟨D, hD, Hann⟩ := qilowB_annuli_one hd
  refine ⟨kC, C1, Creg, Cα, γSS, 4 * D * Creg ^ 2, hkC, hC1, hCreg,
    hCreg.trans (hCα ▸ le_max_left _ _), hγ, hγ₁, hγ₂, by positivity, ?_⟩
  intro γ hγM M hM α hα hα₁ z m X
  obtain ⟨hXm, hXt, H⟩ := Hdepth γ hγM M hM α hα hα₁ z m
  refine ⟨hXm, hXt, ?_⟩
  filter_upwards [H] with η hη
  intro ω ξ x i C₃ hx hsub hdepth hξ hag htop hann a b
  let U := cube z m
  have hU := cube_isDomain z m
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2.1
  have hb := coeffField_isUniformlyElliptic M.nu_pos m η hU.2.1
  obtain ⟨u, v, hu, hv, htrace, -, hug, hvf⟩ := exjwin_pair_cube z m a b ha hb ξ
  have hconv := isOpenBoundedConvexDomain_rotCube (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) z m
  rw [compare_rotCube_one] at hconv
  obtain ⟨v', -, hvf', hvg', -⟩ := Weighted.exists_h1_of_isWeakSolution hconv
    ((eq_solution_iff U hU b hb ξ 0 _).1 rfl)
  have hvg := (grad_ae_eq_of_toFun_ae_eq hU.1 v v' (hvf.trans hvf'.symm)).trans hvg'
  obtain ⟨hInt, hE⟩ := Hann M z x m i ω η u v C₃ hsub hag hu hv htrace hann
  obtain ⟨hvI, hE'⟩ := hη ξ x hx (m - i - 2) hdepth
  rw [show m - (m - i - 2) = i + 2 by omega] at hvI hE'
  have hannsub := exreplAnnulus_subset x i
  have hmon := setIntegral_mono_set hvI (Filter.Eventually.of_forall
    (fun p ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)))
    (Filter.Eventually.of_forall hannsub)
  have hvEq : (fun y ↦ M.nu * vecNormSq (v.grad y)) =ᵐ[volume.restrict (exreplAnnulus x i)] _ :=
    (ae_restrict_of_ae_restrict_of_subset (hannsub.trans hsub) hvg).mono
      fun _ hy ↦ congrArg (fun q ↦ M.nu * vecNormSq q) hy
  rw [integral_congr_ae hvEq] at hE
  have hR := qilowB_full_error M z m η htop
  have hR₀ : 0 ≤ 1 + 2 * homogErrorS (1 / 16) 1 z m b (sigmaBar M m) :=
    le_trans zero_le_one (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (homogErrorS_nonneg (by norm_num) _ _ _ _ _)))
  have hξ' : vecNormSq ξ = 1 := by rw [← vecNorm_sq_eq_vecNormSq, hξ]; norm_num
  have hbound := mul_le_mul_of_nonneg_left (hmon.trans hE')
    (mul_nonneg hD.le (pow_nonneg (zero_le_one.trans ((qiresampleZ_one_le M (i - 2) m _ ω).trans hann)) 4))
  rw [← mul_assoc] at hE
  refine ⟨u, v, hu, hv, hug, hvg, hInt, hE.trans (hbound.trans ?_)⟩
  simp only [hξ', mul_one]
  calc
    _ ≤ D * C₃ ^ 4 *
        (Creg ^ 2 * (3 : ℝ) ^ (-((d : ℝ) - 2 + 2 * α) * ((m - i - 2 : ℤ) : ℝ)) *
        (3 : ℝ) ^ ((d : ℝ) * (m : ℝ)) * sigmaBar M m * (2 * C₃) ^ 2) := by
      have hbase : 0 ≤ Creg ^ 2 * (3 : ℝ) ^ (-((d : ℝ) - 2 + 2 * α) *
          ((m - i - 2 : ℤ) : ℝ)) * (3 : ℝ) ^ ((d : ℝ) * (m : ℝ)) * sigmaBar M m :=
        mul_nonneg (by positivity) (Annealed.sigmaBar M m).2.le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀ hR 2) hbase)
        (mul_nonneg hD.le (pow_nonneg (zero_le_one.trans
          ((qiresampleZ_one_le M (i - 2) m _ ω).trans hann)) 4))
    _ = _ := by ring

end QuenchedIntermittency
