module

public import ScalarMultifractal.Dimension.Local.Setting.Objects
public import ScalarMultifractal.Frozen.Defs.cubeCells
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.LinearSlope
import LagrangianIntermittency.Peclet.Upper.Pathwise
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Frozen.cubeCells_nonempty

/-! # The summation over the cells (Lemma 5.3, Step 4)

Source: `sections/05-dimension.tex:169-175`. On each cell `Q` of `I` the energy of the solution `u_a`
is at most twice the energy of `F_a = F(W_I, ζ_a, 0; a_{l+2})`, which is read off the trace of the
window energy tensor, plus twice the energy of the remainder. The power `q ∈ (0, 1)` is subadditive,
and Jensen's inequality bounds the average of the remainders over the cells. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.Dimension.Local

variable {d : ℕ}

/-- `|J ζ|² ≤ |ζ|² ∑_k |J e_k|²` almost everywhere, for the gradients of the solutions. -/
private theorem vecNormSq_solutionGrad_le [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (ζ : Vec d) :
    ∀ᵐ y ∂volume.restrict U, vecNormSq (solutionGrad U hU a ha ζ 0 y) ≤
      vecNormSq ζ * ∑ k, vecNormSq (solutionGrad U hU a ha (Pi.single k 1) 0 y) := by
  filter_upwards [LagrangianIntermittency.lipeu_solutionGrad_norm_le hU ha ζ] with y hy
  have h := (pow_le_pow_left₀ (vecNorm_nonneg _) hy 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
  simp only [vecNorm_sq_eq_vecNormSq, sq_abs] at h
  refine h.trans_eq (congrArg (· * _) ?_)
  simp only [vecNormSq, vecDot, sq]

/-- `⨍_Q ν|∇F(W, ζ, 0; a_m)|² ≤ σ̄_m |ζ|² tr 𝕐^{(W)}_Q` for `Q ⊆ W = x + □_m`. -/
theorem volumeAverage_window_energy_le [NeZero d] (M : ABKModel d) (x : Vec d) (m : ℤ)
    {Q : Set (Vec d)} (hQ : Q ⊆ cube x m) (ω : ℤ → ShellField d) (ζ : Vec d) :
    volumeAverage Q (fun y ↦ M.nu * vecNormSq (solutionGrad (cube x m) (cube_isDomain x m)
        (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x m).2.1)
        ζ 0 y)) ≤
      sigmaBar M m * vecNormSq ζ * Matrix.trace (windowEnergyTensor M x m Q ω) := by
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  set G := solutionGrad (cube x m) (cube_isDomain x m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x m).2.1) with hG
  have hint (ξ : Vec d) : IntegrableOn (fun y ↦ M.nu * vecNormSq (G ξ 0 y)) Q :=
    ((compare_integrable_vecNormSq (TwoLevel.memLp_slope_add_grad x m ξ _)).mono_set hQ).const_mul _
  have hle : ∀ᵐ y ∂volume.restrict Q, M.nu * vecNormSq (G ζ 0 y) ≤
      vecNormSq ζ * ∑ k, M.nu * vecNormSq (G (Pi.single k 1) 0 y) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ (vecNormSq_solutionGrad_le
      (cube_isDomain x m) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x m).2.1) ζ)]
      with y hy
    rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hy M.nu_pos.le
  have h := integral_mono_ae (hint ζ)
    ((integrable_finsetSum Finset.univ fun k _ ↦ hint (Pi.single k 1)).const_mul (vecNormSq ζ)) hle
  rw [integral_const_mul (vecNormSq ζ), integral_finsetSum _ fun k _ ↦ hint (Pi.single k 1)] at h
  rw [trace_windowEnergyTensor, mul_right_comm, mul_inv_cancel_left₀ hσ.ne']
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.2 ENNReal.toReal_nonneg)).trans_eq ?_
  simp only [volumeAverage, ← Finset.mul_sum]
  ring

/-- The average over a lattice cube is the average over its cells of the averages. -/
private theorem average_cubeCells {z : Fin d → ℤ} {l n : ℤ} (hn : n ≤ l) {f : Vec d → ℝ}
    (hf : IntegrableOn f (cube (latticePt l z) l)) :
    ((cubeCells z l n hn).card : ℝ)⁻¹ * ∑ Q ∈ cubeCells z l n hn, volumeAverage Q f =
      volumeAverage (cube (latticePt l z) l) f := by
  have := (finite_cellIndex d n l).fintype
  have hcard : (cubeCells z l n hn).card = Nat.card (cellIndex d n l) := by
    rw [Finset.card_eq_sum_ones, Cells.sum_cubeCells, ← Finset.card_eq_sum_ones,
      ← Set.ncard_eq_toFinset_card _ (finite_cellIndex d n l)]
    rfl
  rw [volumeAverage_cube_eq_cellAvg hn _ hf, cellAvg, finsum_eq_sum_of_fintype, hcard,
    Cells.sum_cubeCells, inv_mul_eq_div]
  exact congrArg (· / _) (Finset.sum_subtype _ (fun _ ↦ Set.Finite.mem_toFinset _) _)

/-- Subadditivity and Jensen: if `y ≤ A t + r` on a finite family, then the average of `y^q` is at
most `A^q` times the average of `t^q` plus the `q`th power of the average of `r`. -/
private theorem average_rpow_le {ι : Type*} {S : Finset ι} (hS : S.Nonempty) {y t r : ι → ℝ}
    {A q : ℝ} (hA : 0 ≤ A) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hy : ∀ i ∈ S, 0 ≤ y i)
    (ht : ∀ i ∈ S, 0 ≤ t i) (hr : ∀ i ∈ S, 0 ≤ r i) (h : ∀ i ∈ S, y i ≤ A * t i + r i) :
    (S.card : ℝ)⁻¹ * ∑ i ∈ S, y i ^ q ≤
      A ^ q * ((S.card : ℝ)⁻¹ * ∑ i ∈ S, t i ^ q) + ((S.card : ℝ)⁻¹ * ∑ i ∈ S, r i) ^ q := by
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  have h₁ : ∑ i ∈ S, y i ^ q ≤ A ^ q * ∑ i ∈ S, t i ^ q + ∑ i ∈ S, r i ^ q := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← Real.mul_rpow hA (ht i hi)]
    exact (Real.rpow_le_rpow (hy i hi) (h i hi) hq.1.le).trans
      (Real.rpow_add_le_add_rpow (mul_nonneg hA (ht i hi)) (hr i hi) hq.1.le hq.2.le)
  have h₂ := (Real.concaveOn_rpow hq.1.le hq.2.le).le_map_sum (t := S)
    (w := fun _ ↦ (S.card : ℝ)⁻¹) (p := r) (fun _ _ ↦ inv_nonneg.2 hc.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']) hr
  simp only [smul_eq_mul, ← Finset.mul_sum] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ (inv_nonneg.2 hc.le)
  linarith only [h₂, h₃]

/-- **Step 4 of Lemma 5.3.** Let `v_a` be the gradients of the solutions `u_a` on the window
`W = x + □_m`, `x = 3^l z`, `l ≤ m`, and let `F_a = F(W, ζ_a, 0; a_m)`. If
`σ̄_0⁻¹ ∑_a σ̄_m |ζ_a|² ≤ A` and `σ̄_0⁻¹ ∑_a ⨍_I ν|v_a - ∇F_a|² ≤ B`, then the average of
`(tr 𝕐_Q)^q` over the cells `Q` of `I = x + □_l` is at most `(2A)^q` times that of
`(tr 𝕐^{(W)}_Q)^q` plus `(2B)^q`. -/
theorem average_trace_energyTensor_rpow_le [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d)
    {l m n : ℤ} (hn : n ≤ l) (hm : l ≤ m) (z : Fin d → ℤ)
    (hW : cube (latticePt l z) m ⊆ cube 0 0) {v : Fin d → Vec d → Vec d}
    (hv : ∀ a, v a =ᵐ[volume.restrict (cube (latticePt l z) m)]
      solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (Pi.single a 1) 0)
    (ζ : Fin d → Vec d) {A B q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hA : (sigmaBar M 0)⁻¹ * ∑ a, sigmaBar M m * vecNormSq (ζ a) ≤ A)
    (hB : (sigmaBar M 0)⁻¹ * ∑ a, volumeAverage (cube (latticePt l z) l) (fun y ↦
      M.nu * vecNormSq (v a y - solutionGrad (cube (latticePt l z) m)
        (cube_isDomain (latticePt l z) m) (coeffField M.nu m ω) (coeffField_isUniformlyElliptic
          M.nu_pos m ω (cube_isDomain (latticePt l z) m).2.1) (ζ a) 0 y)) ≤ B) :
    ((cubeCells z l n hn).card : ℝ)⁻¹ *
        ∑ Q ∈ cubeCells z l n hn, Matrix.trace (energyTensor M 0 Q ω) ^ q ≤
      (2 * A) ^ q * (((cubeCells z l n hn).card : ℝ)⁻¹ *
        ∑ Q ∈ cubeCells z l n hn, Matrix.trace (windowEnergyTensor M (latticePt l z) m Q ω) ^ q) +
      (2 * B) ^ q := by
  set x := latticePt l z
  have hσ (r : ℤ) : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have hσ₀ := inv_nonneg.2 (hσ 0).le
  set G : Fin d → Vec d → Vec d := fun a ↦ solutionGrad (cube x m) (cube_isDomain x m)
    (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x m).2.1)
    (ζ a) 0 with hG
  have hIW : cube x l ⊆ cube x m := TwoLevel.chainA_cube_subset x hm
  have hvL (a : Fin d) : MemVectorL2 (cube x m) (v a) :=
    ((TwoLevel.memLp_slope_add_grad 0 0 (Pi.single a 1) _).mono_measure
      (Measure.restrict_mono hW le_rfl)).ae_eq (hv a).symm
  have hGL (a : Fin d) : MemVectorL2 (cube x m) (G a) := TwoLevel.memLp_slope_add_grad x m (ζ a) _
  have hiv (a : Fin d) : IntegrableOn (fun y ↦ M.nu * vecNormSq (v a y)) (cube x m) :=
    (compare_integrable_vecNormSq (hvL a)).const_mul M.nu
  have hiG (a : Fin d) : IntegrableOn (fun y ↦ M.nu * vecNormSq (G a y)) (cube x m) :=
    (compare_integrable_vecNormSq (hGL a)).const_mul M.nu
  have hir (a : Fin d) : IntegrableOn (fun y ↦ M.nu * vecNormSq (v a y - G a y)) (cube x m) :=
    (compare_integrable_vecNormSq ((hvL a).sub (hGL a))).const_mul M.nu
  have hA₀ : 0 ≤ A := (mul_nonneg hσ₀ (Finset.sum_nonneg fun a _ ↦
    mul_nonneg (hσ m).le (vecNormSq_nonneg _))).trans hA
  have hav {f : Vec d → ℝ} (hf : ∀ y, 0 ≤ f y) (Q : Set (Vec d)) : 0 ≤ volumeAverage Q f :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg hf)
  have hrem (a : Fin d) (y : Vec d) : 0 ≤ M.nu * vecNormSq (v a y - G a y) :=
    mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)
  let R (Q : Set (Vec d)) : ℝ := 2 * ((sigmaBar M 0)⁻¹ * ∑ a, volumeAverage Q fun y ↦
    M.nu * vecNormSq (v a y - G a y))
  have hR (Q : Set (Vec d)) : 0 ≤ R Q :=
    mul_nonneg zero_le_two (mul_nonneg hσ₀ (Finset.sum_nonneg fun a _ ↦ hav (hrem a) Q))
  -- the energy of `u_a` on a cell
  have hcell (Q : Set (Vec d)) (hQ : Q ⊆ cube x m) :
      Matrix.trace (energyTensor M 0 Q ω) ≤
        2 * A * Matrix.trace (windowEnergyTensor M x m Q ω) + R Q := by
    have hT := trace_windowEnergyTensor_nonneg M x m Q ω
    have hone (a : Fin d) : volumeAverage Q (fun y ↦ M.nu * vecNormSq (solutionGrad (cube 0 0)
        (cube_isDomain 0 0) (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω
          (cube_isDomain 0 0).2.1) (Pi.single a 1) 0 y)) ≤
        2 * (sigmaBar M m * vecNormSq (ζ a) * Matrix.trace (windowEnergyTensor M x m Q ω)) +
          2 * volumeAverage Q fun y ↦ M.nu * vecNormSq (v a y - G a y) := by
      have h₁ : ∀ᵐ y ∂volume.restrict Q, M.nu * vecNormSq (solutionGrad (cube 0 0)
          (cube_isDomain 0 0) (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω
            (cube_isDomain 0 0).2.1) (Pi.single a 1) 0 y) = M.nu * vecNormSq (v a y) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ (hv a)] with y hy
        rw [hy]
      have h₂ (y : Vec d) : M.nu * vecNormSq (v a y) ≤
          2 * (M.nu * vecNormSq (G a y)) + 2 * (M.nu * vecNormSq (v a y - G a y)) := by
        have h := mul_le_mul_of_nonneg_left (vecNormSq_add_le (G a y) (v a y - G a y)) M.nu_pos.le
        rw [add_sub_cancel] at h
        linarith only [h]
      have hi₁ := ((hiG a).mono_set hQ).const_mul 2
      have hi₂ := ((hir a).mono_set hQ).const_mul 2
      have h₃ := integral_mono ((hiv a).mono_set hQ) (hi₁.add hi₂) h₂
      simp only [Pi.add_apply] at h₃
      rw [integral_add hi₁ hi₂, integral_const_mul (2 : ℝ), integral_const_mul (2 : ℝ)] at h₃
      have h₄ := mul_le_mul_of_nonneg_left h₃ (inv_nonneg.2 (ENNReal.toReal_nonneg (a := volume Q)))
      have h₅ := volumeAverage_window_energy_le M x m hQ ω (ζ a)
      simp only [volumeAverage] at h₅ ⊢
      rw [integral_congr_ae h₁]
      linarith only [h₄, h₅]
    rw [← windowEnergyTensor_zero, trace_windowEnergyTensor]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hone a) hσ₀).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    have h := mul_le_mul_of_nonneg_right hA hT
    simp only [R]
    linarith only [h]
  have hsub {Q : Set (Vec d)} (hQ : Q ∈ cubeCells z l n hn) : Q ⊆ cube x m :=
    (Cells.subset_of_mem_cubeCells hQ).trans hIW
  have hmain := average_rpow_le (cubeCells_nonempty z l n hn) (mul_nonneg zero_le_two hA₀) hq
    (fun Q _ ↦ by rw [← windowEnergyTensor_zero]; exact trace_windowEnergyTensor_nonneg M 0 0 Q ω)
    (fun Q _ ↦ trace_windowEnergyTensor_nonneg M x m Q ω) (fun Q _ ↦ hR Q)
    fun Q hQ ↦ hcell Q (hsub hQ)
  -- the average of the remainders over the cells is their average over `I`
  have hRav : ((cubeCells z l n hn).card : ℝ)⁻¹ * ∑ Q ∈ cubeCells z l n hn, R Q = R (cube x l) := by
    simp only [R, ← Finset.mul_sum]
    rw [Finset.sum_comm, mul_left_comm, mul_left_comm _ (sigmaBar M 0)⁻¹, Finset.mul_sum]
    refine congrArg (2 * ((sigmaBar M 0)⁻¹ * ·)) (Finset.sum_congr rfl fun a _ ↦ ?_)
    exact average_cubeCells hn ((hir a).mono_set hIW)
  rw [hRav] at hmain
  exact hmain.trans (add_le_add le_rfl (Real.rpow_le_rpow (hR _)
    (mul_le_mul_of_nonneg_left hB zero_le_two) hq.1.le))

end ScalarMultifractal.Dimension.Local
