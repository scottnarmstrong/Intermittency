module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.cubeError
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Ext.Increment.CellSlope
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Projections.Coefficients
import IntermittentField.Local.Base.Comparison
import ScalarMultifractal.Dimension.Local.Oscillation
import ScalarMultifractal.Dimension.Local.Setting.Affine

/-! # The energy and the mean gradient of a solution on a good cube (Section 11.3)

Source: `sections/11-increments.tex`, proof of Proposition 11.4. For a solution with the cutoff `0`, the energy on
a smaller cube is at most the square of the oscillation, and the mean of the gradient on a cube is close to the
slope of the affine function closest to the solution. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField

namespace ScalarMultifractal.Viscous

variable {d : ℕ}

/-- **The Caccioppoli inequality.** If `e(x + □_r; 0) ≤ 1`, the energy on `y + □_{r-2}` of a solution with the
cutoff `0` on `x + □_r` is at most `C σ_r M(x + □_r; u)²`, if `y` is at most `3^r/3` from the centre. -/
theorem exists_energy_le_oscillation (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) (r : ℤ),
      cubeError M 0 x r (1 / 32) ω ≤ 1 → ∀ u : H1Function (cube x r),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube x r) u 0 → ∀ y : Vec d, ‖y - x‖ ≤ (3 : ℝ) ^ r / 3 →
      M.nu * volumeAverage (cube y (r - 2)) (fun p ↦ vecNormSq (u.grad p)) ≤
        C * sigmaBar M r * cubeOscillation (cube x r) r u.toFun ^ 2 := by
  obtain ⟨C, hC, H⟩ := exproj_cacc (d := d)
  refine ⟨C * 2 ^ 4, by positivity, fun M ω x r he u hu y hy ↦ ?_⟩
  rw [show rotCube (1 : Mat d) = cube from funext₂ compare_rotCube_one] at H
  have h := H x r (coeffField M.nu 0 ω)
  exact h (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain x r).2.1) M.nu M.nu_pos
    (.of_forall fun p ↦ FirstOrder.osa_symmPart_coeffField M.nu 0 ω p) _
    (Root.rootCutoffShift_isSkew M.nu 1 x r 0 ω) (sigmaBar M r) 2 (Annealed.sigmaBar M r).2
    (by change 1 + cubeError M 0 x r (1 / 32) ω ≤ 2; linarith only [he]) u hu y hy

/-- **The mean gradient and the affine slope.** On a cube `x + □_k`, the mean gradient of a solution with the
cutoff `0` is close to the slope `ζ` of the affine function closest to it on `x + □_{k+2}`. -/
theorem exists_mean_gradient_sub_slope_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (ω : ℤ → ShellField d) (x : Vec d) (k : ℤ), cubeError M 0 x (k + 3) (1 / 32) ω ≤ 1 →
      ∀ u : H1Function (cube x (k + 3)), IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube x (k + 3)) u 0 →
      ∀ (c : ℝ) (ζ : Vec d), IsAffineMinimizer (cube x (k + 2)) u.toFun c ζ →
      vecNorm (volumeAverageVec (cube x k) u.grad - ζ) ≤
        C * (affineExcessScaled (k + 2) (cube x (k + 2)) u.toFun +
          cubeError M 0 x (k + 1) (1 / 32) ω * cubeOscillation (cube x (k + 3)) (k + 3) u.toFun) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_energy_le_oscillation d
  obtain ⟨C₂, hC₂, H₂⟩ := inc_cell_slope_comparison d hd
  obtain ⟨_, _, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γ₀, hγ₀, hdiff⟩ := hdiff cstar hcstar
  let A : ℝ := 3 * Real.sqrt ((3 : ℝ) ^ d)
  let B : ℝ := Real.sqrt (18 * C₁)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨C₂ * (A + B), γ₀, mul_pos hC₂ (by positivity), hγ₀.1, ?_⟩
  intro γ M hM hγ ω x k he u hu c ζ hζ
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hσ (r : ℤ) : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have h₁₂ : cube x (k + 1) ⊆ cube x (k + 2) := chainA_cube_subset x (by omega)
  have h₁₃ : cube x (k + 1) ⊆ cube x (k + 3) := chainA_cube_subset x (by omega)
  have h₂₃ : cube x (k + 2) ⊆ cube x (k + 3) := chainA_cube_subset x (by omega)
  let v := u.restrict (cube_isDomain x (k + 1)).1 h₁₃
  have hv := isDivFormWeakSolutionOn_restrict (cube_isDomain x (k + 1)).1 h₁₃ hu
  let S := Root.rootCutoffShift M.nu 1 x (k + 1) 0 ω
  have hS : matTranspose S = -S := Root.rootCutoffShift_isSkew M.nu 1 x (k + 1) 0 ω
  have hell := coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain x (k + 1)).2.1
  have : IsFiniteMeasure (volume.restrict (cube x (k + 1))) :=
    isFiniteMeasure_restrict.2 (cube_isDomain x (k + 1)).2.1.measure_lt_top.ne
  have hellS : IsUniformlyElliptic (cube x (k + 1)) (fun p ↦ coeffField M.nu 0 ω p - S) := by
    simp only [sub_eq_add_neg]
    refine AnomalousScaling.IsUniformlyElliptic.add_constant_skew hell ?_
    exact (Matrix.transpose_neg S).trans (congrArg Neg.neg hS)
  have hmain := H₂ x k (fun p ↦ coeffField M.nu 0 ω p - S)
    hellS M.nu M.nu_pos
    (.of_forall fun p ↦ (Algsuperdiff.Section4.Provider.ExcessDecay.symmPart_sub_const_of_skew hS _).trans
      (FirstOrder.osa_symmPart_coeffField M.nu 0 ω p))
    (sigmaBar M (k + 1)) (hσ _) v ((localBase_solution_sub_skew hS v).2 hv) c ζ
  refine hmain.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₂.le
  have hosc : 0 ≤ cubeOscillation (cube x (k + 3)) (k + 3) u.toFun :=
    mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hE : 0 ≤ affineExcessScaled (k + 2) (cube x (k + 2)) u.toFun :=
    mul_nonneg (by positivity) (affineExcessRaw_nonneg _ _)
  have he₀ : 0 ≤ cubeError M 0 x (k + 1) (1 / 32) ω := homogErrorS_nonneg (by norm_num) _ _ _ _ _
  have ha : (3 : ℝ) ^ (-(k + 1)) * affineDistOn (cube x (k + 1)) v.toFun c ζ ≤
      A * affineExcessScaled (k + 2) (cube x (k + 2)) u.toFun := by
    have hvol (r : ℤ) : 0 < (volume (cube x r)).toReal := by rw [chain_volume_cube]; positivity
    have h := normalizedL2On_le_of_subset (f := fun y ↦ u.toFun y - affineEval c ζ y) h₁₂ (hvol _) (hvol _)
      (((u.memL2.mono_measure (Measure.restrict_mono h₂₃ le_rfl)).sub (Dimension.Local.memLp_affineEval c ζ x (k + 2))).integrable_sq)
    have hr : (volume (cube x (k + 2))).toReal / (volume (cube x (k + 1))).toReal = (3 : ℝ) ^ d := by
      rw [chain_volume_cube, chain_volume_cube, ← div_pow, ← zpow_sub₀ three_ne_zero]
      norm_num
    rw [hr] at h
    have hz : (3 : ℝ) ^ (-(k + 1)) = 3 * (3 : ℝ) ^ (-(k + 2)) := by
      rw [← zpow_one_add₀ three_ne_zero]
      congr 1
      ring
    change affineDistOn (cube x (k + 1)) v.toFun c ζ ≤ _ * affineDistOn (cube x (k + 2)) u.toFun c ζ at h
    rw [show affineDistOn (cube x (k + 2)) u.toFun c ζ = affineExcessRaw (cube x (k + 2)) u.toFun from hζ] at h
    rw [hz, affineExcessScaled]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    dsimp only [A]
    ring
  have hb : homogErrorS (1 / 16) 1 x (k + 1) (fun p ↦ coeffField M.nu 0 ω p - S) (sigmaBar M (k + 1)) ≤
      cubeError M 0 x (k + 1) (1 / 32) ω :=
    homogErrorS_antitone (by norm_num) (by norm_num) 1 x (k + 1) _ _
  have hen : FirstOrder.foEnergy (sigmaBar M (k + 1)) M.nu (cube x (k + 1)) v.grad ≤
      B * cubeOscillation (cube x (k + 3)) (k + 3) u.toFun := by
    have h := H₁ M ω x (k + 3) he u hu x (by rw [sub_self, norm_zero]; positivity)
    rw [show k + 3 - 2 = k + 1 by ring] at h
    have hs : sigmaBar M (k + 3) ≤ 18 * sigmaBar M (k + 1) := by
      refine ((hdiff γ M hM).2 hγ (k + 1) (k + 3) (by omega)).2.1.trans
        (mul_le_mul_of_nonneg_right ?_ (hσ _).le)
      have : (3 : ℝ) ^ (γ * (((k + 3 : ℤ) : ℝ) - ((k + 1 : ℤ) : ℝ))) ≤ (3 : ℝ) ^ (2 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast
        linarith only [hγ, hγ₀.2]
      norm_num at this ⊢
      linarith only [this]
    have h' : M.nu * volumeAverage (cube x (k + 1)) (fun p ↦ vecNormSq (u.grad p)) ≤
        sigmaBar M (k + 1) * (B * cubeOscillation (cube x (k + 3)) (k + 3) u.toFun) ^ 2 := by
      refine h.trans ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have := mul_le_mul_of_nonneg_left hs
        (by positivity : 0 ≤ C₁ * cubeOscillation (cube x (k + 3)) (k + 3) u.toFun ^ 2)
      linarith only [this]
    have hq : normalizedL2On (cube x (k + 1)) (fun y ↦ vecNorm (v.grad y)) =
        Real.sqrt (volumeAverage (cube x (k + 1)) fun p ↦ vecNormSq (u.grad p)) := by
      unfold normalizedL2On
      simp only [vecNorm_sq_eq_vecNormSq]
      rfl
    unfold FirstOrder.foEnergy
    rw [hq, ← Real.sqrt_mul M.nu_pos.le, inv_mul_le_iff₀ (Real.sqrt_pos.2 (hσ _))]
    refine (Real.sqrt_le_sqrt h').trans_eq ?_
    rw [Real.sqrt_mul (hσ _).le, Real.sqrt_sq (by positivity)]
  have hprod := mul_le_mul hb hen (FirstOrder.foEnergy_nonneg _ _ _ _) he₀
  have x₁ := mul_nonneg hB hE
  have x₂ := mul_nonneg hA (mul_nonneg he₀ hosc)
  linarith only [ha, hprod, x₁, x₂]

end ScalarMultifractal.Viscous
