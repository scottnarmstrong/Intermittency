module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Exports.ABKInputsP3
import IntermittentField.Exponents.Projections.Coefficients
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet2.FracFromGrad

/-!
# Fractional control on an observation cube

Step 2, `08-separation.tex:97`. Apply Caccioppoli on the enlarged cube,
then the gradient Besov estimate and the gradient-to-function estimate on
the smaller cube. The seminorm is expressed in the original coordinates.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Separation

/-- On the cube two scales below the observation domain, the scale-normalized
fractional seminorm is controlled by the parent oscillation. The choice
`t = 2/3` is the fractional bound used in Step 2. -/
theorem qigrowA_fractional (d : ℕ) [NeZero d] {t : ℝ} (ht : 0 < t) (ht' : t < 3 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (l : ℤ) (a : CoeffField d),
      let W := rotCube 1 x l
      let V := rotCube 1 x (l + 2)
      IsUniformlyElliptic V a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict V, symmPart (a p) = ν • (1 : Mat d)) →
      ∀ H Hplus : Mat d, matTranspose H = -H → matTranspose Hplus = -Hplus →
      ∀ σ σplus : ℝ, 0 < σ → 0 < σplus → σplus ≤ 2 * σ →
      homogErrorS (1 / 64) 1 x l (fun p ↦ a p - H) σ ≤ 1 →
      homogErrorS (1 / 64) 1 x (l + 2) (fun p ↦ a p - Hplus) σplus ≤ 1 →
      ∀ u : H1Function V, IsDivFormWeakSolutionOn a V u 0 →
        fracSeminorm t W (fun p ↦ Pi.single (0 : Fin d) (u.toFun p)) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ ((1 - t) * (l : ℝ)) * cubeOscillation V (l + 2) u.toFun) := by
  obtain ⟨A, hA, hCacc⟩ := IntermittentField.exproj_cacc (d := d)
  obtain ⟨B, hB, hBesov⟩ := IntermittentField.exproj_besov (d := d)
  obtain ⟨F, hF, hFrac⟩ := exists_fracSeminorm_le_besovNegSeminorm_grad d ht ht'
    (by norm_num : (3 / 4 : ℝ) < 1)
  let D := B * 2 ^ 2 * (A * 2 ^ 4 * 2)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨F * Real.sqrt D, mul_pos hF (Real.sqrt_pos.2 hD), ?_⟩
  intro x l a W V ha ν hν hsym H Hplus hH hHplus σ σplus hσ hσplus hratio herr herrplus u hu
  have hsub : W ⊆ V := by
    change rotCube 1 x l ⊆ rotCube 1 x (l + 2)
    rw [compare_rotCube_one, compare_rotCube_one]
    exact compare_cube_mono x (by omega)
  have hW : IsOpen W := (rotCube_isDomain (one_mem _) x l).1
  let v := u.restrict hW hsub
  have hv := isDivFormWeakSolutionOn_restrict hW hsub hu
  have h16 : (0 : ℝ) < 1 / 64 := by norm_num
  have h32 : (1 / 64 : ℝ) ≤ 1 / 32 := by norm_num
  have he := (homogErrorS_antitone h16 h32 1 x l (fun p ↦ a p - H) σ).trans herr
  have heplus :=
    (homogErrorS_antitone h16 h32 1 x (l + 2) (fun p ↦ a p - Hplus) σplus).trans herrplus
  let M := cubeOscillation V (l + 2) u.toFun
  have hM : 0 ≤ M := mul_nonneg (zpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
  have hgrad := hCacc x (l + 2) a ha ν hν hsym Hplus hHplus σplus 2 hσplus
    (by linarith only [heplus]) u hu x (by
      rw [sub_self, norm_zero]
      exact div_nonneg (zpow_nonneg three_pos.le _) (by norm_num))
  simp only [add_sub_cancel_right] at hgrad
  have hgrad' : ν * volumeAverage W (fun p ↦ vecNormSq (u.grad p)) ≤
      (A * 2 ^ 4 * 2) * σ * M ^ 2 := by
    refine hgrad.trans ?_
    change A * 2 ^ 4 * σplus * M ^ 2 ≤ _
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hratio (mul_nonneg hA.le (by norm_num : (0 : ℝ) ≤ 2 ^ 4))) (sq_nonneg M)
    exact h.trans_eq (by ring)
  have hbes := hBesov x l a (compare_isUniformlyElliptic_mono ha hsub) ν hν
    (ae_restrict_of_ae_restrict_of_subset hsub hsym) H hH σ 2 hσ
    (by linarith only [he]) v hv
  let X := besovNegSeminorm (1 / 4) 1 x l v.grad
  let R := (3 : ℝ) ^ ((1 / 4 : ℝ) * (l : ℝ))
  have hR : 0 < R := Real.rpow_pos_of_pos three_pos _
  have hA₀ : 0 ≤ B * (2 : ℝ) ^ 2 := by positivity
  have hmain : ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 2 : ℝ) * l)) * (ENNReal.ofReal σ * X ^ 2) ≤
      ENNReal.ofReal (D * σ * M ^ 2) := by
    refine (mul_le_mul_right le_self_add _).trans (hbes.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left hgrad' hA₀).trans_eq (by dsimp only [D]; ring)
  have hX : X ≤ ENNReal.ofReal (Real.sqrt D * R * M) := by
    apply (ENNReal.pow_le_pow_left_iff (n := 2) (by decide)).1
    have hpos : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ) * l) * σ :=
      mul_pos (Real.rpow_pos_of_pos three_pos _) hσ
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hpos)
      ENNReal.ofReal_ne_top).mp
    rw [ENNReal.ofReal_mul (le_of_lt (Real.rpow_pos_of_pos three_pos _)), mul_assoc]
    refine hmain.trans_eq ?_
    rw [← ENNReal.ofReal_mul (le_of_lt (Real.rpow_pos_of_pos three_pos _)),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hpos.le]
    congr 1
    have hscale : (3 : ℝ) ^ (-(1 / 2 : ℝ) * l) * R ^ 2 = 1 := by
      dsimp only [R]
      rw [← Real.rpow_natCast, ← Real.rpow_mul three_pos.le, ← Real.rpow_add three_pos]
      rw [show -(1 / 2 : ℝ) * l + (1 / 4 : ℝ) * l * ((2 : ℕ) : ℝ) = 0 by push_cast; ring,
        Real.rpow_zero]
    rw [mul_pow, mul_pow, Real.sq_sqrt hD.le]
    linear_combination -(D * σ * M ^ 2) * hscale
  have hF' := hFrac 1 (one_mem _) x l v
  norm_num only [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at hF'
  refine hF'.trans ((mul_le_mul_right hX _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [R]
  rw [show (1 - t) * (l : ℝ) = (3 / 4 - t) * l + (1 / 4 : ℝ) * l by ring,
    Real.rpow_add three_pos]
  ring

end QuenchedIntermittency.Separation
