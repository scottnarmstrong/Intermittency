module

public import IntermittentField.Frozen.Defs.structureFn
public import IntermittentField.Exponents.Joining.Main.Meas
import AnomalousScaling.Frozen.eq_cellMatrix_iff
import AnomalousScaling.Frozen.Defs.cellAvg
import AnomalousScaling.Prelim.Compare.OffGrid
import Mathlib.Analysis.MeanInequalities

/-!
# Joining, Step 2: `𝒮^ν_p(0;n)` against the cell moments of the base window (08:226)

`|𝔹ᵗ e'|^p ≤ d^{p-1} ∑_a |e'·𝔹 e_a|^p` cell by cell, and `e'·𝔹_Q e_a` is the average of `∇u^ν_0[e_a]` over `Q`
(`eq_cellMatrix_iff`): `𝒮^ν_p(0;n) ≤ d^{p-1} ∑_a E 𝒞_{w_0}(∇u^ν_0[e_a])` (`exjmain_structureFn_le`), `w_0 = (I,0,0)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem exjmain_vecNorm_le_sum (v : Vec d) : vecNorm v ≤ ∑ i, |v i| := by
  refine (pow_le_pow_iff_left₀ (vecNorm_nonneg _) (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) two_ne_zero).1 ?_
  rw [vecNorm_sq_eq_vecNormSq]
  change ∑ i, v i * v i ≤ _
  simp only [← abs_mul_abs_self (v _), ← sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (v i)

theorem exjmain_cell_pt (M : ABKModel d) {n : ℤ} (hn : n + 2 ≤ 0) (e' : Vec d) {p : ℝ} (hp : 1 ≤ p)
    (ω : ℤ → ShellField d) {y : Fin d → ℤ} (hy : y ∈ cellIndex d n (0 - 2)) :
    vecNorm (matVecMul (matTranspose (cellMatrix M.nu_pos hn (z := 0) (z' := y) (by simpa using hy) ω)) e') ^ p ≤
      (d : ℝ) ^ (p - 1) * ∑ a : Fin d, |vecDot e' (volumeAverageVec (cube ((3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n)
        (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
          (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (Pi.single a 1) 0))| ^ p := by
  set B := cellMatrix M.nu_pos hn (z := 0) (z' := y) (by simpa using hy) ω with hB
  have hxe : (3 : ℝ) ^ n • (fun i : Fin d ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = 0 := by
    funext i
    simp
  have hcol : ∀ a : Fin d, vecDot e' (volumeAverageVec (cube ((3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n)
      (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (Pi.single a 1) 0)) =
      matVecMul (matTranspose B) e' a := fun a ↦ by
    have h := (eq_cellMatrix_iff M.nu_pos hn (z := 0) (z' := y) (by simpa using hy) ω B).1 rfl (Pi.single a 1)
    rw [hxe] at h
    have h' : volumeAverageVec (cube ((3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n) (solutionGrad (cube 0 0)
        (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (Pi.single a 1) 0) =
        matVecMul B (Pi.single a 1) := h.symm
    rw [h']
    simp [vecDot, matVecMul, matTranspose, Pi.single_apply, mul_comm]
  simp only [hcol]
  calc vecNorm (matVecMul (matTranspose B) e') ^ p ≤ (∑ a, |matVecMul (matTranspose B) e' a|) ^ p :=
        Real.rpow_le_rpow (vecNorm_nonneg _) (exjmain_vecNorm_le_sum _) (by linarith)
    _ ≤ (Finset.univ.card : ℝ) ^ (p - 1) * ∑ a, |matVecMul (matTranspose B) e' a| ^ p :=
        Real.rpow_sum_le_const_mul_sum_rpow _ _ hp
    _ = _ := by simp

/-- `𝒮^ν_p(0;n) ≤ d^{p-1} ∑_a E 𝒞_{w_0}(∇u^ν_0[e_a])`. -/
theorem exjmain_structureFn_le (M : ABKModel d) {n : ℤ} (hn : n + 2 ≤ 0) (e' : Vec d) {p : ℝ} (hp : 1 ≤ p) :
    structureFn M e' p 0 n hn ≤ ENNReal.ofReal ((d : ℝ) ^ (p - 1)) * ∑ a : Fin d,
      ∫⁻ ω, ENNReal.ofReal (windowCellMoment n e' p (baseWindow d 0) (solutionGrad (cube 0 0)
        (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (Pi.single a 1) 0))
        ∂M.P.toMeasure := by
  have hfin := finite_cellIndex_window (d := d) (show n ≤ (0 : ℤ) - 2 by omega)
  have hmeas : ∀ a : Fin d, Measurable fun ω : ℤ → ShellField d ↦ windowCellMoment n e' p (baseWindow d 0)
      (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (Pi.single a 1) 0) := fun a ↦
    exjmain_measurable_wcm M rfl hn (by simp [baseWindow, Window.carrier, compare_rotCube_one]) e' _ p
  have hm' : ∀ a : Fin d, Measurable fun ω : ℤ → ShellField d ↦ ENNReal.ofReal (windowCellMoment n e' p
      (baseWindow d 0) (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (Pi.single a 1) 0)) := fun a ↦
    ENNReal.measurable_ofReal.comp (hmeas a)
  rw [← lintegral_finsetSum _ fun a _ ↦ hm' a,
    ← lintegral_const_mul _ (Finset.measurable_sum _ fun a _ ↦ hm' a)]
  unfold structureFn
  refine lintegral_mono fun ω ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ windowCellMoment_nonneg _ _ _ _ _,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set S := cellIndex d n (0 - 2) with hS
  have := hfin.fintype
  have hrot : ((baseWindow d 0).rot : Mat d) = 1 := rfl
  have hw : ∀ a : Fin d, windowCellMoment n e' p (baseWindow d 0) (solutionGrad (cube 0 0) (cube_isDomain 0 0)
      (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1)
      (Pi.single a 1) 0) = (∑ y : S, |vecDot e' (volumeAverageVec (cube ((3 : ℝ) ^ n • fun i ↦ (y.1 i : ℝ)) n)
        (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
          (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (Pi.single a 1) 0))| ^ p) /
        S.ncard := fun a ↦ by
    rw [windowCellMoment, show (baseWindow d 0).scale = 0 from rfl, ← finsum_subtype_eq_finsum_cond,
      finsum_eq_sum_of_fintype]
    refine congrArg (· / _) (Finset.sum_congr rfl fun y _ ↦ ?_)
    rw [hrot, compare_rotCube_one, show matVecMul (1 : Mat d) e' = e' from Matrix.one_mulVec e',
      show (baseWindow d 0).centre = 0 from rfl, zero_add]
  simp only [hw, cellAvg, finsum_eq_sum_of_fintype, Nat.card_coe_set_eq]
  rw [← Finset.sum_div, Finset.sum_comm, ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) (Nat.cast_nonneg _)
  exact exjmain_cell_pt M hn e' hp ω y.2

end IntermittentField
