module

public import ScalarMultifractal.ExceptionalLeaves.Transfer
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.A2.Scaling
import LagrangianIntermittency.Brownian.Gauss.Project

/-! # The energy in a central cell after a replacement (Section 14.1, Step 6a)

Source: `sections/14b-one.tex:158-184`. The sample `ω` on the window `W = x + □_m` is replaced by a copy
`η` which has the same field outside a small cube. The energy of the affine solution for `ω` in the
small cube and the energy of the difference of the two solutions outside it are at most `B |W| σ̄_m` for
slopes of length one. Only the upper bound of the energy for `ω` by that for `η` is used later. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.TwoLevel
open ScalarMultifractal.ExceptionalLeaves

namespace ScalarMultifractal.One.Doubling

variable {d : ℕ} [NeZero d]

/-- The replacement of `ω` by `η` on the window `x + □_m` costs an energy at most `B |W| σ̄_m`: the
energy of the affine solution for `ω` in a set `U` and the energy of the difference outside `U`. -/
@[expose] def IsReplaced (M : ABKModel d) (B : ℝ) (x : Vec d) (m : ℤ) (ω η : ℤ → ShellField d) : Prop :=
  ∃ U : Set (Vec d), MeasurableSet U ∧ U ⊆ cube x m ∧ ∀ ξ : Vec d, vecNorm ξ = 1 →
    IntegrableOn (affineEnergy M x m ξ ω) (cube x m) ∧
    IntegrableOn (affineEnergy M x m ξ η) (cube x m) ∧
    IntegrableOn (affineEnergyDiff M x m ξ ω η) (cube x m) ∧
    (∫ y in U, affineEnergy M x m ξ ω y) + (∫ y in cube x m \ U, affineEnergyDiff M x m ξ ω η y) ≤
      B * (volume (cube x m)).toReal * sigmaBar M m

/-- The energies are homogeneous of degree two in the slope. -/
private theorem affineEnergy_smul (M : ABKModel d) (x : Vec d) (m : ℤ) (ω η : ℤ → ShellField d) (t : ℝ)
    (e : Vec d) : (affineEnergy M x m (t • e) ω =ᵐ[volume.restrict (cube x m)]
        fun y ↦ t ^ 2 * affineEnergy M x m e ω y) ∧
      affineEnergyDiff M x m (t • e) ω η =ᵐ[volume.restrict (cube x m)]
        fun y ↦ t ^ 2 * affineEnergyDiff M x m e ω η y := by
  have h (ω : ℤ → ShellField d) := (twoLevel_solution_smul (cube_isDomain x m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x m).2.1) t e).2
  constructor
  · filter_upwards [h ω] with y hy
    rw [affineEnergy, affineEnergy, hy, vecNormSq_smul]
    ring
  · filter_upwards [h ω, h η] with y hy hy'
    rw [affineEnergyDiff, affineEnergyDiff, hy, hy', ← smul_sub, vecNormSq_smul]
    ring

/-- The replacement for a slope of any length. -/
private theorem replaced_slope {M : ABKModel d} {B : ℝ} {x : Vec d} {m : ℤ} {ω η : ℤ → ShellField d}
    {U : Set (Vec d)} (hU : U ⊆ cube x m)
    (h : ∀ ξ : Vec d, vecNorm ξ = 1 →
      IntegrableOn (affineEnergy M x m ξ ω) (cube x m) ∧
      IntegrableOn (affineEnergy M x m ξ η) (cube x m) ∧
      IntegrableOn (affineEnergyDiff M x m ξ ω η) (cube x m) ∧
      (∫ y in U, affineEnergy M x m ξ ω y) + (∫ y in cube x m \ U, affineEnergyDiff M x m ξ ω η y) ≤
        B * (volume (cube x m)).toReal * sigmaBar M m) (ζ : Vec d) :
    IntegrableOn (affineEnergy M x m ζ ω) (cube x m) ∧
    IntegrableOn (affineEnergy M x m ζ η) (cube x m) ∧
    IntegrableOn (affineEnergyDiff M x m ζ ω η) (cube x m) ∧
    (∫ y in U, affineEnergy M x m ζ ω y) + (∫ y in cube x m \ U, affineEnergyDiff M x m ζ ω η y) ≤
      vecNorm ζ ^ 2 * (B * (volume (cube x m)).toReal * sigmaBar M m) := by
  obtain ⟨e, he, hζ⟩ : ∃ e : Vec d, vecNorm e = 1 ∧ ζ = vecNorm ζ • e := by
    by_cases h0 : ζ = 0
    · refine ⟨_, LagrangianIntermittency.Brownian.llgauss_vecNorm_inv_smul
        (one_ne_zero : (1 : Vec d) ≠ 0), ?_⟩
      have h1 : vecNorm ζ = 0 := by
        rw [← sq_eq_zero_iff, vecNorm_sq_eq_vecNormSq, vecNormSq_eq_zero_iff, h0]
      rw [h1, zero_smul, h0]
    · refine ⟨_, LagrangianIntermittency.Brownian.llgauss_vecNorm_inv_smul h0, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ (LagrangianIntermittency.Brownian.llgauss_vecNorm_ne_zero h0), one_smul]
  obtain ⟨h1, h2, h3, h4⟩ := h e he
  obtain ⟨e1, e2⟩ := affineEnergy_smul M x m ω η (vecNorm ζ) e
  have e3 := (affineEnergy_smul M x m η ω (vecNorm ζ) e).1
  rw [← hζ] at e1 e2 e3
  refine ⟨(h1.const_mul _).congr e1.symm, (h2.const_mul _).congr e3.symm,
    (h3.const_mul _).congr e2.symm, ?_⟩
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hU e1),
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset e2),
    integral_const_mul, integral_const_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)

omit [NeZero d] in
private theorem vecNormSq_three {χ ν : ℝ} (hν : 0 ≤ ν) (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (g f h : Vec d) :
    χ * (ν * vecNormSq g) ≤ 2 * (χ * (ν * vecNormSq h)) + 4 * (ν * vecNormSq (g - f)) +
      4 * (ν * vecNormSq (f - h)) := by
  have e1 := Homogenization.vecNormSq_add_le h (g - h)
  have e2 := Homogenization.vecNormSq_add_le (g - f) (f - h)
  rw [add_sub_cancel] at e1
  rw [sub_add_sub_cancel] at e2
  have hp := vecNormSq_nonneg (g - h)
  have e3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 hν) h0
  have e5 := mul_le_of_le_one_left (mul_nonneg hν hp) h1
  have e4 := mul_le_mul_of_nonneg_left e2 hν
  linarith

omit [NeZero d] in
private theorem vecNormSq_two {χ ν : ℝ} (hν : 0 ≤ ν) (h1 : χ ≤ 1) (g f : Vec d) :
    χ * (ν * vecNormSq g) ≤ 2 * (ν * vecNormSq f) + 2 * (ν * vecNormSq (g - f)) := by
  have e1 := Homogenization.vecNormSq_add_le f (g - f)
  rw [add_sub_cancel] at e1
  have e2 := mul_le_mul_of_nonneg_left e1 hν
  have := mul_le_of_le_one_left (mul_nonneg hν (vecNormSq_nonneg g)) h1
  linarith

/-- **One slope.** If the gradient `G` is close to that of the affine solution of slope `ζ` for `ω` on a
cell `I ⊆ W`, then its energy on `I`, weighted with a function `0 ≤ χ ≤ 1`, is at most twice the
weighted energy of the affine solution for the copy `η`, up to small errors. -/
theorem replaced_energy_le {M : ABKModel d} {B : ℝ} {x : Vec d} {m : ℤ} {ω η : ℤ → ShellField d}
    (h : IsReplaced M B x m ω η) {I : Set (Vec d)} (hI : MeasurableSet I) (hIW : I ⊆ cube x m)
    {χ : Vec d → ℝ} (hχ : Continuous χ) (hχ01 : ∀ y, χ y ∈ Set.Icc 0 1) {G : Vec d → Vec d} (ζ : Vec d)
    (hG : IntegrableOn (fun y ↦ M.nu * vecNormSq (G y)) I)
    (hGF : IntegrableOn (fun y ↦ M.nu * vecNormSq (G y - solutionGrad (cube x m) (cube_isDomain x m)
      (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x m).2.1)
      ζ 0 y)) I) :
    ∫ y in I, χ y * (M.nu * vecNormSq (G y)) ≤
      2 * (∫ y in cube x m, χ y * affineEnergy M x m ζ η y) +
      4 * (∫ y in I, M.nu * vecNormSq (G y - solutionGrad (cube x m) (cube_isDomain x m)
        (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x m).2.1)
        ζ 0 y)) +
      4 * (vecNorm ζ ^ 2 * (B * (volume (cube x m)).toReal * sigmaBar M m)) := by
  obtain ⟨U, hUm, hU, h⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := replaced_slope hU h ζ
  have hW : MeasurableSet (cube x m) := (cube_isDomain x m).1.measurableSet
  have hbd {f : Vec d → ℝ} {S : Set (Vec d)} (hf : IntegrableOn f S volume) :
      IntegrableOn (fun y ↦ χ y * f y) S volume :=
    Integrable.bdd_mul (c := 1) hf hχ.aestronglyMeasurable (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hχ01 y).1]; exact (hχ01 y).2)
  set r : Vec d → ℝ := fun y ↦ M.nu * vecNormSq (G y - solutionGrad (cube x m) (cube_isDomain x m)
    (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x m).2.1) ζ 0 y)
  set a := affineEnergy M x m ζ ω
  set a' := affineEnergy M x m ζ η
  set δ := affineEnergyDiff M x m ζ ω η
  have ha (y : Vec d) : 0 ≤ a y := affineEnergy_nonneg M x m ζ ω y
  have ha' (y : Vec d) : 0 ≤ a' y := affineEnergy_nonneg M x m ζ η y
  have hδ (y : Vec d) : 0 ≤ δ y := affineEnergyDiff_nonneg M x m ζ ω η y
  have hr (y : Vec d) : 0 ≤ r y := mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)
  have i1 : IntegrableOn (U.indicator a) (cube x m) := h1.indicator hUm
  have i2 : IntegrableOn ((cube x m \ U).indicator δ) (cube x m) := h3.indicator (hW.diff hUm)
  have hle : ∀ y ∈ I, χ y * (M.nu * vecNormSq (G y)) ≤ 2 * (χ y * a' y) + 4 * r y +
      4 * (U.indicator a y + (cube x m \ U).indicator δ y) := by
    intro y hy
    by_cases hyU : y ∈ U
    · rw [Set.indicator_of_mem hyU, Set.indicator_of_notMem fun h ↦ h.2 hyU, add_zero]
      have h5 : χ y * (M.nu * vecNormSq (G y)) ≤ 2 * a y + 2 * r y :=
        vecNormSq_two M.nu_pos.le (hχ01 y).2 _ _
      linarith [ha y, hr y, mul_nonneg (hχ01 y).1 (ha' y)]
    · rw [Set.indicator_of_notMem hyU, Set.indicator_of_mem (show y ∈ cube x m \ U from ⟨hIW hy, hyU⟩), zero_add]
      exact vecNormSq_three M.nu_pos.le (hχ01 y).1 (hχ01 y).2 _ _ _
  have j1 : IntegrableOn (fun y ↦ 2 * (χ y * a' y)) I := (hbd (h2.mono_set hIW)).const_mul 2
  have j2 : IntegrableOn (fun y ↦ 4 * r y) I := hGF.const_mul 4
  have j3 : IntegrableOn (fun y ↦ 4 * (U.indicator a y + (cube x m \ U).indicator δ y)) I :=
    ((i1.add i2).mono_set hIW).const_mul 4
  refine (setIntegral_mono_on (hbd hG) ((j1.add j2).add j3) hI hle).trans ?_
  rw [integral_add' (j1.add j2) j3, integral_add' j1 j2]
  simp only [integral_const_mul]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) le_rfl)
    (mul_le_mul_of_nonneg_left (le_trans ?_ h4) zero_le_four)
  · exact setIntegral_mono_set (hbd h2) (.of_forall fun y ↦ mul_nonneg (hχ01 y).1 (ha' y))
      (.of_forall hIW)
  · refine (setIntegral_mono_set (i1.add i2) (.of_forall fun y ↦ add_nonneg
      (Set.indicator_nonneg (fun y _ ↦ ha y) y) (Set.indicator_nonneg (fun y _ ↦ hδ y) y))
      (.of_forall hIW)).trans_eq ?_
    rw [integral_add' i1 i2, setIntegral_indicator hUm, setIntegral_indicator (hW.diff hUm),
      Set.inter_eq_self_of_subset_right hU, Set.inter_eq_self_of_subset_right Set.sdiff_subset]

end ScalarMultifractal.One.Doubling
