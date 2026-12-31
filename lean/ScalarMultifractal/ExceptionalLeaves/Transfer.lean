module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Exponents.Joining.Chain.Event
public import IntermittentField.Exponents.Replacement.Setup
public import QuenchedIntermittency.Moments.Window.Resample.Defs
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.MatrixOperatorNormP3
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Weighted.Basic.Homogeneity
import IntermittentField.Exponents.Joining.Window.Pair
import QuenchedIntermittency.Lower.Energy.SmallCube
import QuenchedIntermittency.Moments.Annuli.Main
import QuenchedIntermittency.Moments.Window.Spatial.Det

/-! # The energies of the original and the resampled solutions (Lemma 5.6, (iv))

Source: `sections/05-dimension.tex:254-257`. The coefficient fields of two samples `ω`, `η` coincide
on the window `V = z + □_m` outside the cube `x + □_i`. The energy of the difference of the affine
solutions outside `x + □_{i+2}` and the energy of the solution for `ω` in `x + □_{i+2}` are bounded by
the energy of the solution for `η` in `x + □_{i+4}` (*Quenched intermittency*, Lemma 5.2), which is small by
*Quenched intermittency*, Lemma 7.1. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Weighted IntermittentField
open QuenchedIntermittency QuenchedIntermittency.Moments
open SpontaneousStochasticity.CutoffRegularity
open Algsuperdiff.Section4.Provider.ExcessDecay (grad_ae_eq_of_toFun_ae_eq)
open scoped ENNReal

namespace ScalarMultifractal.ExceptionalLeaves

variable {d : ℕ} [NeZero d]

/-- For equal scales `qiresampleZ` is one plus the error of the cube. -/
theorem qiresampleZ_self (M : ABKModel d) (z : Vec d) (m : ℤ) (ω : ℤ → ShellField d) :
    qiresampleZ M m m (N := 0) (fun _ ↦ z) ω =
      1 + homogErrorS (1 / 32) 1 z m (coeffField M.nu m ω) (Annealed.sigmaBar M m) := by
  have h0 : volumeAverageMat (rotCube (1 : Mat d) z m) (TwoLevel.shellBand ω m m) = 0 := by
    ext i j
    simp [volumeAverageMat, volumeAverage, TwoLevel.shellBand]
  simp only [qiresampleZ, h0, sub_zero, ciSup_const]

/-- The energy density `ν |∇F(z + □_m, ξ, 0; a_m)|²` of the affine solution of slope `ξ`. -/
@[expose] noncomputable def affineEnergy (M : ABKModel d) (z : Vec d) (m : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) (y : Vec d) : ℝ :=
  M.nu * vecNormSq (solutionGrad (cube z m) (cube_isDomain z m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain z m).2.1) ξ 0 y)

/-- The energy density of the difference of the affine solutions for `ω` and `η`. -/
@[expose] noncomputable def affineEnergyDiff (M : ABKModel d) (z : Vec d) (m : ℤ) (ξ : Vec d)
    (ω η : ℤ → ShellField d) (y : Vec d) : ℝ :=
  M.nu * vecNormSq (solutionGrad (cube z m) (cube_isDomain z m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain z m).2.1) ξ 0 y -
      solutionGrad (cube z m) (cube_isDomain z m) (coeffField M.nu m η)
        (coeffField_isUniformlyElliptic M.nu_pos m η (cube_isDomain z m).2.1) ξ 0 y)

theorem affineEnergy_nonneg (M : ABKModel d) (z : Vec d) (m : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) (y : Vec d) : 0 ≤ affineEnergy M z m ξ ω y :=
  mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)

theorem affineEnergyDiff_nonneg (M : ABKModel d) (z : Vec d) (m : ℤ) (ξ : Vec d)
    (ω η : ℤ → ShellField d) (y : Vec d) : 0 ≤ affineEnergyDiff M z m ξ ω η y :=
  mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)

/-- *Quenched intermittency*, Lemma 5.2, with the single cube `x + □_i`, for the affine solutions of two
samples with the same field outside `x + □_i`. -/
private theorem exists_affineEnergy_annulus (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ D : ℝ, 0 < D ∧ ∀ (M : ABKModel d) (z ξ x : Vec d) (m i : ℤ) (ω η : ℤ → ShellField d) (C₃ : ℝ),
      cube x (i + 2) ⊆ cube z m →
      Set.EqOn (coeffField M.nu m ω) (coeffField M.nu m η) (cube z m \ cube x i) →
      qiresampleZ M (i - 2) m
        (fun k : Fin (exjN d + 1) ↦ exreplCentre x i (exjIdx k)) ω ≤ C₃ →
      IntegrableOn (affineEnergy M z m ξ ω) (cube z m) ∧
      IntegrableOn (affineEnergyDiff M z m ξ ω η) (cube z m) ∧
      (∫ y in cube x i, affineEnergy M z m ξ ω y) +
          (∫ y in cube z m \ cube x (i + 2), affineEnergyDiff M z m ξ ω η y) ≤
        D * (C₃ ^ 4 * ∫ y in exreplAnnulus x i, affineEnergy M z m ξ η y) := by
  obtain ⟨D, hD, Hann⟩ := qiann_energy_annuli.{0} d hd
  refine ⟨D, hD, fun M z ξ x m i ω η C₃ hsub hag hann ↦ ?_⟩
  have hU := cube_isDomain z m
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2.1
  have hb := coeffField_isUniformlyElliptic M.nu_pos m η hU.2.1
  obtain ⟨u, v, hu, hv, htrace, -, hug, hvf⟩ := exjwin_pair_cube z m _ _ ha hb ξ
  obtain ⟨v', -, hvf', hvg', -⟩ := Weighted.exists_h1_of_isWeakSolution
    (compare_cube_domain z m).1 ((eq_solution_iff _ hU _ hb ξ 0 _).1 rfl)
  have hvg : v.grad =ᵐ[volume.restrict (cube z m)]
      solutionGrad (cube z m) hU (coeffField M.nu m η) hb ξ 0 :=
    (grad_ae_eq_of_toFun_ae_eq hU.1 v v' (hvf.trans hvf'.symm)).trans hvg'
  let S := volumeAverageMat (rotCube 1 (exreplCentre x i (exjIdx 0)) (i - 2))
    (TwoLevel.shellBand ω (i - 2) m)
  have hS := qiresample_H_skew ω (exreplCentre x i (exjIdx 0)) (i - 2) m
  have hag' : ∀ᵐ y ∂volume.restrict (cube z m), (∀ _ : Unit, y ∉ cube x i) →
      coeffField M.nu m ω y = coeffField M.nu m η y :=
    (ae_restrict_mem hU.1.measurableSet).mono fun y hy hy' ↦ hag ⟨hy, hy' ()⟩
  have hZ : ∀ _ : Unit, ∀ k ∈ exreplIdx d, 1 + homogErrorS (1 / 32) 1 (exreplCentre x i k) (i - 2)
      (fun p ↦ coeffField M.nu m ω p - S) (sigmaBar M (i - 2)) ≤ C₃ := fun _ k hk ↦ by
    obtain ⟨j, rfl⟩ := exjIdx_surj hk
    exact (qiresampleZ_ge M (i - 2) m (fun k : Fin (exjN d + 1) ↦ exreplCentre x i (exjIdx k))
      ω j).trans hann
  have hE := Hann z m i Unit (fun _ ↦ x) (fun _ ↦ hsub)
    (fun p q hpq ↦ (hpq (Subsingleton.elim p q)).elim) M.nu M.nu_pos (coeffField M.nu m ω)
    (coeffField M.nu m η) ha (.of_forall (FirstOrder.osa_symmPart_coeffField M.nu m ω)) hag'
    u v hu hv htrace (fun _ ↦ S) (fun _ ↦ hS) (fun _ ↦ sigmaBar M (i - 2)) (fun _ ↦ C₃)
    (fun _ ↦ (Annealed.sigmaBar M _).2) hZ
  obtain ⟨hI, hJ, hE⟩ := hE
  have h₁ : (fun y ↦ M.nu * vecNormSq (u.grad y)) =ᵐ[volume.restrict (cube z m)]
      affineEnergy M z m ξ ω := hug.mono fun _ hy ↦ congrArg (fun q ↦ M.nu * vecNormSq q) hy
  have h₂ : (fun y ↦ M.nu * vecNormSq (v.grad y)) =ᵐ[volume.restrict (cube z m)]
      affineEnergy M z m ξ η := hvg.mono fun _ hy ↦ congrArg (fun q ↦ M.nu * vecNormSq q) hy
  have h₃ : (fun y ↦ M.nu * vecNormSq ((u - v).grad y)) =ᵐ[volume.restrict (cube z m)]
      affineEnergyDiff M z m ξ ω η := by
    filter_upwards [hug, hvg] with y hy hy'
    have h : (u - v).grad y = u.grad y - v.grad y := congrFun (H1Function.sub_grad u v) y
    rw [h, hy, hy']
    rfl
  have hcub : cube x i ⊆ cube z m := (TwoLevel.chainA_cube_subset x (by lia)).trans hsub
  have hann' : exreplAnnulus x i ⊆ cube z m := (exreplAnnulus_subset x i).trans hsub
  rw [Fintype.sum_unique, Fintype.sum_unique, Set.iUnion_const,
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hcub h₁),
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hann' h₂),
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset h₃)] at hE
  exact ⟨hI.congr h₁, hJ.congr h₃, hE⟩

/-- **The replacement estimate of Lemma 5.6, (iv).** There is a depth `X` with an exponential tail
such that for almost every `η` with `X(η) ≤ m - i - 4` and every `ω` with the same field on
`V = z + □_m` outside `x + □_i`: if the errors of the window (for `η`) and of the two annuli around
`x + □_i` and `x + □_{i+2}` (for `ω`) are at most `C₃`, then the energy of the affine solution for `ω`
in `x + □_{i+2}` and that of the difference outside `x + □_{i+2}` are at most
`C C₃⁶ 3^{-(7/4)(m-i-4)} |V| σ̄_m`. -/
theorem exists_replacement_energy (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar) :
    ∃ Creg γS C : ℝ, 1 ≤ Creg ∧ 0 < γS ∧ 0 < C ∧
      ∀ γ ≤ γS, ∀ (M : ABKModel d), IsShellModel M γ cstar → ∀ (z : Vec d) (m : ℤ),
        ∃ X : (ℤ → ShellField d) → ℕ, Measurable X ∧
        (∀ j : ℕ, M.P.toMeasure {η | j ≤ X η} ≤
          ENNReal.ofReal (Creg * Real.exp (2 * Creg) * Real.exp (-(2 * j)))) ∧
        ∀ᵐ η ∂M.P.toMeasure, ∀ (ω : ℤ → ShellField d) (x : Vec d) (i : ℤ) (C₃ : ℝ),
          x ∈ cube z (m - 1) → cube x (i + 4) ⊆ cube z m → (X η : ℤ) ≤ m - i - 4 →
          Set.EqOn (coeffField M.nu m ω) (coeffField M.nu m η) (cube z m \ cube x i) →
          qiresampleZ M m m (N := 0) (fun _ ↦ z) η ≤ C₃ →
          qiresampleZ M (i - 2) m
            (fun k : Fin (exjN d + 1) ↦ exreplCentre x i (exjIdx k)) ω ≤ C₃ →
          qiresampleZ M (i + 2 - 2) m
            (fun k : Fin (exjN d + 1) ↦ exreplCentre x (i + 2) (exjIdx k)) ω ≤ C₃ →
          ∀ ξ : Vec d, vecNorm ξ = 1 →
          IntegrableOn (affineEnergy M z m ξ ω) (cube z m) ∧
          IntegrableOn (affineEnergy M z m ξ η) (cube z m) ∧
          IntegrableOn (affineEnergyDiff M z m ξ ω η) (cube z m) ∧
          (∫ y in cube x (i + 2), affineEnergy M z m ξ ω y) +
              (∫ y in cube z m \ cube x (i + 2), affineEnergyDiff M z m ξ ω η y) ≤
            C * C₃ ^ 6 * (3 : ℝ) ^ (-(7 / 4 : ℝ) * ((m - i - 4 : ℤ) : ℝ)) *
              (3 : ℝ) ^ ((d : ℝ) * (m : ℝ)) * sigmaBar M m := by
  obtain ⟨kC, C1, Creg, Cα, γS, -, -, hCreg, hCα, hγ, -, hγ₂, Hdepth⟩ :=
    qienergy_small_cube d cstar hcstar
  obtain ⟨D, hD, Hann⟩ := exists_affineEnergy_annulus d hd
  refine ⟨Creg, γS, 8 * D * Creg ^ 2, hCreg, hγ, by positivity, ?_⟩
  intro γ hγM M hM z m
  have hα : (7 / 8 : ℝ) ≤ 1 - Cα * Real.sqrt γ := by
    have h0 : 0 ≤ Cα := zero_le_one.trans (hCreg.trans (hCα ▸ le_max_left _ _))
    linarith only [hγ₂, mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγM) h0]
  obtain ⟨hXm, hXt, H⟩ := Hdepth γ hγM M hM (7 / 8) (by norm_num) hα z m
  refine ⟨_, hXm, hXt, ?_⟩
  filter_upwards [H] with η hη
  intro ω x i C₃ hx hsub hdepth hag htop hann hann' ξ hξ
  have hC₃ : 1 ≤ C₃ := (qiresampleZ_one_le M (i - 2) m _ ω).trans hann
  have h24 : cube x (i + 2) ⊆ cube x (i + 4) := TwoLevel.chainA_cube_subset x (by lia)
  have h02 : cube x i ⊆ cube x (i + 2) := TwoLevel.chainA_cube_subset x (by lia)
  obtain ⟨hI, hJ, hE⟩ := Hann M z ξ x m i ω η C₃ (h24.trans hsub) hag hann
  obtain ⟨-, -, hE'⟩ := Hann M z ξ x m (i + 2) ω η C₃ (by rwa [add_assoc])
    (hag.mono (Set.sdiff_subset_sdiff_right h02)) hann'
  obtain ⟨hvI, hE₂⟩ := hη ξ x hx (m - i - 4) hdepth
  rw [show m - (m - i - 4) = i + 4 by ring] at hvI hE₂
  change IntegrableOn (affineEnergy M z m ξ η) (cube x (i + 4)) at hvI
  change ∫ y in cube x (i + 4), affineEnergy M z m ξ η y ≤ _ at hE₂
  have hA {A : Set (Vec d)} (h : A ⊆ cube x (i + 4)) :=
    (setIntegral_mono_set hvI (.of_forall fun y ↦ affineEnergy_nonneg M z m ξ η y)
      (.of_forall h)).trans hE₂
  have hA₁ := hA ((exreplAnnulus_subset x i).trans h24)
  have hA₂ := hA ((exreplAnnulus_subset x (i + 2)).trans_eq (by rw [add_assoc]; norm_num))
  have hR : 1 + 2 * homogErrorS (1 / 16) 1 z m (coeffField M.nu m η) (sigmaBar M m) ≤ 2 * C₃ := by
    rw [qiresampleZ_self] at htop
    change 1 + homogErrorS (1 / 32) 1 z m (coeffField M.nu m η) (sigmaBar M m) ≤ C₃ at htop
    have := homogErrorS_antitone (by norm_num : (0 : ℝ) < 1 / 32) (by norm_num : (1 / 32 : ℝ) ≤ 1 / 16)
      1 z m (coeffField M.nu m η) (sigmaBar M m)
    linarith only [this, htop]
  have hR₀ : 0 ≤ 1 + 2 * homogErrorS (1 / 16) 1 z m (coeffField M.nu m η) (sigmaBar M m) :=
    add_nonneg zero_le_one (mul_nonneg zero_le_two (homogErrorS_nonneg (by norm_num) _ _ _ _ _))
  have hξ' : vecNormSq ξ = 1 := by rw [← vecNorm_sq_eq_vecNormSq, hξ, one_pow]
  refine ⟨hI, (Hann M z ξ x m i η η _ (h24.trans hsub) (fun _ _ ↦ rfl) le_rfl).1, hJ, ?_⟩
  have hσ : 0 ≤ sigmaBar M m := (Annealed.sigmaBar M m).2.le
  have hj : (0 : ℝ) ≤ ((m - i - 4 : ℤ) : ℝ) :=
    Int.cast_nonneg ((Int.natCast_nonneg _).trans hdepth)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp : (3 : ℝ) ^ (-((d : ℝ) - 2 + 2 * (7 / 8)) * ((m - i - 4 : ℤ) : ℝ)) ≤
      (3 : ℝ) ^ (-(7 / 4 : ℝ) * ((m - i - 4 : ℤ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith only [hd2]) hj)
  set P : ℝ := (3 : ℝ) ^ (-(7 / 4 : ℝ) * ((m - i - 4 : ℤ) : ℝ)) * (3 : ℝ) ^ ((d : ℝ) * (m : ℝ)) *
    sigmaBar M m with hP
  have hB : Creg ^ 2 * (3 : ℝ) ^ (-((d : ℝ) - 2 + 2 * (7 / 8)) * ((m - i - 4 : ℤ) : ℝ)) *
      (3 : ℝ) ^ ((d : ℝ) * (m : ℝ)) * sigmaBar M m *
      (1 + 2 * homogErrorS (1 / 16) 1 z m (coeffField M.nu m η) (sigmaBar M m)) ^ 2 *
      vecNormSq ξ ≤ Creg ^ 2 * P * (2 * C₃) ^ 2 := by
    rw [hξ', mul_one, hP]
    refine mul_le_mul ?_ (pow_le_pow_left₀ hR₀ hR 2) (sq_nonneg _) (by positivity)
    rw [mul_assoc, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp (by positivity)) (sq_nonneg _)
  have hK : 0 ≤ D * C₃ ^ 4 := by positivity
  have i₁ : 0 ≤ ∫ y in cube x i, affineEnergy M z m ξ ω y :=
    integral_nonneg fun y ↦ affineEnergy_nonneg M z m ξ ω y
  have i₂ : 0 ≤ ∫ y in cube z m \ cube x (i + 2 + 2), affineEnergyDiff M z m ξ ω η y :=
    integral_nonneg fun y ↦ affineEnergyDiff_nonneg M z m ξ ω η y
  have j₁ := mul_le_mul_of_nonneg_left (hA₁.trans hB) hK
  have j₂ := mul_le_mul_of_nonneg_left (hA₂.trans hB) hK
  rw [← mul_assoc] at hE hE'
  calc _ ≤ D * C₃ ^ 4 * (Creg ^ 2 * P * (2 * C₃) ^ 2) + D * C₃ ^ 4 * (Creg ^ 2 * P * (2 * C₃) ^ 2) := by
        linarith only [hE, hE', i₁, i₂, j₁, j₂]
    _ = _ := by rw [hP]; ring

end ScalarMultifractal.ExceptionalLeaves
