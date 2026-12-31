module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import ScalarMultifractal.Dimension.Local.Setting.Objects
public import ScalarMultifractal.Frozen.Defs.cubeCells
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.LinearSlope
import QuenchedIntermittency.Common.Rates.PowerMean
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Dimension.Local.Summation
import ScalarMultifractal.WeightedRecursion.Main

/-! # The summation over the cells, for one field (Lemma 13.7, Step 4)

Source: `sections/14-forced.tex:237`. Let `v ∈ L²(W)` on the window `W = x + □_m` and
`F = F(W, ζ, 0; a_m)`. On a cell `Q`, `⨍_Q ν|v|² ≤ 2 ⨍_Q ν|∇F|² + 2 ⨍_Q ν|v - ∇F|²`, and
`⨍_Q ν|∇F|² = σ̄_m ζ · 𝕐^{(W)}_Q ζ ≤ σ̄_m |ζ|² tr 𝕐^{(W)}_Q`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- **Step 4 of Lemma 13.7.** Let `v ∈ L²(W)`, `W = x + □_m`, `x = 3^l z`, `l ≤ m`, and
`F = F(W, ζ, 0; a_m)`. If `σ̄_m |ζ|² ≤ A` and `⨍_I ν|v - ∇F|² ≤ B`, then the average of
`(⨍_Q ν|v|²)^q` over the cells `Q` of `I = x + □_l` is at most `(2A)^q` times that of
`(tr 𝕐^{(W)}_Q)^q` plus `(2B)^q`. -/
theorem average_energy_rpow_le [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) {l m n : ℤ}
    (hn : n ≤ l)
    (hm : l ≤ m) (z : Fin d → ℤ) {v : Vec d → Vec d} (hv : MemVectorL2 (cube (latticePt l z) m) v)
    (ζ : Vec d)
    {A B q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hA : sigmaBar M m * vecNormSq ζ ≤ A)
    (hB : volumeAverage (cube (latticePt l z) l) (fun y ↦ M.nu * vecNormSq (v y - solutionGrad
        (cube (latticePt l z) m) (cube_isDomain (latticePt l z) m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain (latticePt l z) m).2.1) ζ
          0 y)) ≤ B) :
    ((cubeCells z l n hn).card : ℝ)⁻¹ *
        ∑ Q ∈ cubeCells z l n hn, volumeAverage Q (fun y ↦ M.nu * vecNormSq (v y)) ^ q ≤
      (2 * A) ^ q * (((cubeCells z l n hn).card : ℝ)⁻¹ *
        ∑ Q ∈ cubeCells z l n hn, Matrix.trace (windowEnergyTensor M (latticePt l z) m Q ω) ^ q) +
      (2 * B) ^ q := by
  set x := latticePt l z
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  set G := solutionGrad (cube x m) (cube_isDomain x m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x m).2.1) ζ 0
  have hG : MemVectorL2 (cube x m) G := TwoLevel.memLp_slope_add_grad x m ζ _
  have hIW : cube x l ⊆ cube x m := TwoLevel.chainA_cube_subset x hm
  have hi {w : Vec d → Vec d} (hw : MemVectorL2 (cube x m) w) :
      IntegrableOn (fun y ↦ M.nu * vecNormSq (w y)) (cube x m) :=
    (compare_integrable_vecNormSq hw).const_mul M.nu
  have hav (w : Vec d → Vec d) (Q : Set (Vec d)) : 0 ≤ volumeAverage Q fun y ↦
    M.nu * vecNormSq (w y) :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg fun y ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))
  have hA₀ : 0 ≤ A := (mul_nonneg hσ.le (vecNormSq_nonneg ζ)).trans hA
  let R (Q : Set (Vec d)) : ℝ := volumeAverage Q fun y ↦ M.nu * vecNormSq ((v - G) y)
  -- the energy on a cell
  have hcell {Q : Set (Vec d)} (hQ : Q ⊆ cube x m)
    : volumeAverage Q (fun y ↦ M.nu * vecNormSq (v y)) ≤
      2 * A * Matrix.trace (windowEnergyTensor M x m Q ω) + 2 * R Q := by
    have h₂ (y : Vec d) : M.nu * vecNormSq (v y) ≤
        2 * (M.nu * vecNormSq (G y)) + 2 * (M.nu * vecNormSq ((v - G) y)) := by
      have h := mul_le_mul_of_nonneg_left (vecNormSq_add_le (G y) (v y - G y)) M.nu_pos.le
      rw [add_sub_cancel] at h
      exact h.trans_eq (by rw [Pi.sub_apply]; ring)
    have hi₁ := ((hi hG).mono_set hQ).const_mul 2
    have hi₂ := ((hi (hv.sub hG)).mono_set hQ).const_mul 2
    have h₃ := mul_le_mul_of_nonneg_left (integral_mono ((hi hv).mono_set hQ) (hi₁.add hi₂) h₂)
      (inv_nonneg.2 (ENNReal.toReal_nonneg (a := volume Q)))
    simp only [Pi.add_apply] at h₃
    rw [integral_add hi₁ hi₂, integral_const_mul (2 : ℝ), integral_const_mul (2 : ℝ)] at h₃
    have h₅ := volumeAverage_window_energy_le M x m hQ ω ζ
    have h₆ := mul_le_mul_of_nonneg_right hA (trace_windowEnergyTensor_nonneg M x m Q ω)
    simp only [volumeAverage, R] at h₃ h₅ ⊢
    linarith only [h₃, h₅, h₆]
  have hsub {Q : Set (Vec d)} (hQ : Q ∈ cubeCells z l n hn) : Q ⊆ cube x m :=
    (Cells.subset_of_mem_cubeCells hQ).trans hIW
  have hq0 := hq.1.le
  -- the average of the remainders, by Jensen
  have hJ : ((cubeCells z l n hn).card : ℝ)⁻¹ * ∑ Q ∈ cubeCells z l n hn, (2 * R Q) ^ q ≤
    (2 * B) ^ q := by
    have hpart := volumeAverage_cube_eq_cellAvg hn x ((hi (hv.sub hG)).mono_set hIW)
    have hj := QuenchedIntermittency.Common.qicommon_cellAvg_rpow_le (cellIndex d n l)
      (fun y ↦ R (cube (x + latticePt n y) n)) (fun y ↦ hav _ _) hq.1 hq.2.le
    simp only [Real.rpow_one] at hj
    have hR0 (Q : Set (Vec d)) : 0 ≤ R Q := hav _ Q
    have h2 (Q : Set (Vec d)) : (2 * R Q) ^ q = 2 ^ q * R Q ^ q := Real.mul_rpow zero_le_two (hR0 Q)
    simp only [h2, ← Finset.mul_sum]
    rw [mul_left_comm, WeightedRecursion.average_cubeCells_eq_cellAvg z hn fun Q ↦ R Q ^ q,
      Real.mul_rpow zero_le_two ((hR0 (cube x l)).trans hB)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hc : 0 ≤ cellAvg (cellIndex d n l) fun y ↦ R (cube (x + latticePt n y) n) ^ q := by
      rw [← WeightedRecursion.average_cubeCells_eq_cellAvg z hn fun Q ↦ R Q ^ q]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun Q _ ↦ Real.rpow_nonneg (hR0 Q) q)
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hc _) (hj.trans (hpart.symm.trans_le hB)) hq0
    rwa [← Real.rpow_mul hc, one_div_mul_cancel hq.1.ne', Real.rpow_one] at h
  have h₁ : ∑ Q ∈ cubeCells z l n hn, volumeAverage Q (fun y ↦ M.nu * vecNormSq (v y)) ^ q ≤
      (2 * A) ^ q * ∑ Q ∈ cubeCells z l n hn, Matrix.trace (windowEnergyTensor M x m Q ω) ^ q +
        ∑ Q ∈ cubeCells z l n hn, (2 * R Q) ^ q := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun Q hQ ↦ ?_
    have ht := trace_windowEnergyTensor_nonneg M x m Q ω
    rw [← Real.mul_rpow (mul_nonneg zero_le_two hA₀) ht]
    exact (Real.rpow_le_rpow (hav v Q) (hcell (hsub hQ)) hq0).trans (Real.rpow_add_le_add_rpow
      (mul_nonneg (mul_nonneg zero_le_two hA₀) ht) (mul_nonneg zero_le_two (hav _ Q)) hq0 hq.2.le)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (inv_nonneg.2 (Nat.cast_nonneg (cubeCells z l n hn).card))
  linarith only [hJ, h₃]

end ScalarMultifractal.Forced
