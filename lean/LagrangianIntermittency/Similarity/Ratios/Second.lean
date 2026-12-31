module

public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.dissipation
public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.Defs.cubeError
import IntermittentField.Exponents.Oscillation.Sum.Sum
import LagrangianIntermittency.Similarity.Ratios.Cell
import LagrangianIntermittency.Similarity.Ratios.First
import LagrangianIntermittency.Cubes.Local.Shift
import AnomalousScaling.LocalStability.Chain.OneCube
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.FirstOrder.Good.Cubes

/-!
# The second ratio, pointwise

`3^n M_n(Q) / (τ_n D_Q[ξ])^{1/2} ≤ C (1 + ℰ)²` for `Q = y + □_n ⊆ □_m` and `ℰ = ℰ_{1/32}(Q)`: the
fractional Sobolev inequality (C.14) and the coarse Poincaré inequality, in the form of AZ's
`exists_chain_oscillation_le_energy` for the field `a_m - (𝕜_m - 𝕜_n)_Q` with symmetric part `ν I`
and forcing `0` (`04:56`). The quotient is `0` when `D_Q[ξ] = 0`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling.Root Homogenization.Book.Ch02

namespace LagrangianIntermittency

variable {d : ℕ}

/-- AZ's interior-oscillation bound, for the skew-shifted field and zero forcing, on `cube x n`. -/
private theorem liratio_osc_le [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (n : ℤ) (b : CoeffField d), IsUniformlyElliptic (cube x n) b →
      ∀ σ : ℝ, 0 < σ → ∀ w : H1Function (cube x n), IsDivFormWeakSolutionOn b (cube x n) w 0 →
        cubeOscillation (cube x n) n w.toFun ≤ C * (1 + homogErrorS (1 / 32) 1 x n b σ) ^ 2 *
          ((Real.sqrt σ)⁻¹ * Real.sqrt (volumeAverage (cube x n)
            fun p ↦ vecDot (w.grad p) (matVecMul (b p) (w.grad p)))) := by
  obtain ⟨C, hC, H⟩ := LocalStability.exists_chain_oscillation_le_energy d
  refine ⟨C, hC, fun x n b hb σ hσ ↦ ?_⟩
  have key : ∀ V : Set (Vec d), rotCube 1 x n = V → ∀ w : H1Function V,
      IsUniformlyElliptic V b → IsDivFormWeakSolutionOn b V w 0 →
      cubeOscillation V n w.toFun ≤ C * (1 + homogErrorS (1 / 32) 1 x n b σ) ^ 2 *
          ((Real.sqrt σ)⁻¹ * Real.sqrt (volumeAverage V
            fun p ↦ vecDot (w.grad p) (matVecMul (b p) (w.grad p)))) := by
    rintro V rfl w hb' hw
    have hfrac : fracSeminorm (1 / 8) (rotCube 1 x n) (0 : Vec d → Vec d) = 0 :=
      FirstOrder.foGood_fracSeminorm_zero _ _
    have h := H x n b hb' σ hσ 0 MemLp.zero (by rw [hfrac]; exact ENNReal.zero_ne_top) w hw
    rw [hfrac, ENNReal.toReal_zero, mul_zero, mul_zero, add_zero] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_self_add.trans h)
  exact fun w hw ↦ key _ (compare_rotCube_one x n) w hb hw

/-- The second ratio of Proposition 3.10, pointwise. -/
theorem liratio_second (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) {m n : ℤ} {y : Fin d → ℤ},
      cube (latticePt n y) n ⊆ cube 0 m → ∀ (ξ : Vec d) (ω : ℤ → ShellField d),
      (3 : ℝ) ^ n * chainOscillation M m ξ n y n ω /
          Real.sqrt (diffusiveTime M n * dissipation M m (cube (latticePt n y) n) ξ ω) ≤
        C * (1 + cubeError M m (latticePt n y) n (1 / 32) ω) ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, H⟩ := liratio_osc_le (d := d)
  refine ⟨C, hC, fun M m n y hQ ξ ω ↦ ?_⟩
  obtain ⟨w, hw, -, hD, hosc⟩ := liratio_exists_restrict M m hQ ξ ω
  obtain ⟨hell, hsym, hwb⟩ := licube_shift_solution M m (latticePt n y) n ω w hw
  have hs0 : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have h := H _ n _ hell (sigmaBar M n) hs0 w hwb
  have hq : ∀ᵐ p ∂volume.restrict (cube (latticePt n y) n),
      vecDot (w.grad p) (matVecMul (coeffField M.nu m ω p - rootCutoffShift M.nu 1 (latticePt n y) n m ω)
        (w.grad p)) = M.nu * vecNormSq (w.grad p) := by
    filter_upwards [hsym] with p hp
    rw [← vecDot_matVecMul_symmPart, hp, smul_matVecMul, vecDot_smul_right]
    have : matVecMul (1 : Mat d) (w.grad p) = w.grad p := by
      funext i
      simp [matVecMul, Matrix.one_apply]
    rw [this]
    rfl
  have havg : volumeAverage (cube (latticePt n y) n) (fun p ↦ vecDot (w.grad p)
      (matVecMul (coeffField M.nu m ω p - rootCutoffShift M.nu 1 (latticePt n y) n m ω)
        (w.grad p))) = dissipation M m (cube (latticePt n y) n) ξ ω := by
    rw [hD _ subset_rfl]
    unfold volumeAverage
    rw [integral_congr_ae hq, integral_const_mul]
    ring
  rw [havg] at h
  have hD0 : 0 ≤ dissipation M m (cube (latticePt n y) n) ξ ω := by
    rw [hD _ subset_rfl]
    exact mul_nonneg M.nu_pos.le (compare_average_nonneg fun p ↦ vecNormSq_nonneg _)
  have hosc0 := exosc_cubeOscillation_nonneg (cube (latticePt n y) n) n w.toFun
  have hch : chainOscillation M m ξ n y n ω = cubeOscillation (cube (latticePt n y) n) n w.toFun :=
    hosc.symm
  set D := dissipation M m (cube (latticePt n y) n) ξ ω
  set E := cubeError M m (latticePt n y) n (1 / 32) ω
  have hR : cubeOscillation (cube (latticePt n y) n) n w.toFun ^ 2 ≤
      (C * (1 + E) ^ 2) ^ 2 * ((sigmaBar M n)⁻¹ * D) := by
    calc _ ≤ (C * (1 + E) ^ 2 * ((Real.sqrt (sigmaBar M n))⁻¹ * Real.sqrt D)) ^ 2 :=
          pow_le_pow_left₀ hosc0 h 2
      _ = _ := by
        rw [mul_pow, mul_pow (Real.sqrt (sigmaBar M n))⁻¹, inv_pow, Real.sq_sqrt hs0.le,
          Real.sq_sqrt hD0]
  rw [hch]
  refine liratio_div_sqrt_le (mul_nonneg (zpow_nonneg (by norm_num) _) hosc0)
    (mul_nonneg hC.le (sq_nonneg _)) (mul_nonneg (div_nonneg (zpow_nonneg (by norm_num) _) hs0.le)
      hD0) ?_
  rw [mul_pow, liratio_three_sq]
  calc _ ≤ (3 : ℝ) ^ (2 * n) * ((C * (1 + E) ^ 2) ^ 2 * ((sigmaBar M n)⁻¹ * D)) :=
        mul_le_mul_of_nonneg_left hR (zpow_nonneg (by norm_num) _)
    _ = _ := by unfold diffusiveTime; ring

end LagrangianIntermittency
