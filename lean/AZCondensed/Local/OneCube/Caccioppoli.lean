module

public import AZCondensed.Prelim.Fractional.Norms
public import AZCondensed.Frozen.Defs.homogenizationError
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import AZCondensed.Local.OneCube.CaccioppoliUnit
import AZCondensed.Local.OneCube.SpatialRescale
import AZCondensed.Local.OneCube.FractionalScale
import AZCondensed.Local.OneCube.ForcingBesov
import AZCondensed.Prelim.LocalCube.Rescale
import AZCondensed.Model.Basic.Domains
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation

/-! # Forced interior Caccioppoli on a translated triadic cube -/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch01 (volumeAverage_translateSet_smul_set_comp_affine_of_pos)
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise

namespace AZCondensed

open Local.OneCube

/-- Equation (3.34). The interior gradient on the cube two triadic scales down is controlled by the
parent oscillation and the fractional seminorm of the forcing. -/
theorem forced_caccioppoli_on_cube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
    ∀ a : CoeffField d,
    (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
    (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
    ∀ (w : H1Function (cube y n)) (g : VectorL2 (cube y n)),
      Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
      IsDivFormWeakSolutionOn a (cube y n) w g →
      Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y (n - 2)) w.grad ≤
        C * (1 + homogenizationError y n (1 / 16) a σ) ^ 4 *
          (oscillationScaled n (cube y n) w.toFun +
            (3 : ℝ) ^ ((n : ℝ) / 4) / σ * (Prelim.fracSeminorm (1 / 4) (cube y n) g).toReal) := by
  obtain ⟨C, hC, h⟩ := exists_unitCube_forced_caccioppoli d
  refine ⟨C, hC, ?_⟩
  intro y n ν σ hν hσ a ha hs w g hg hw
  let Q := cube y n
  let U := cube (0 : Vec d) 0
  let r : ℝ := (3 : ℝ) ^ n
  let T := fun x : Vec d ↦ r • x + y
  let g₀ := fun x ↦ g (T x) - volumeAverageVec Q g
  let b := fun x ↦ a (T x)
  have hr : 0 < r := by dsimp [r]; positivity
  have hQ : Q = translateSet y (r • U) := by
    rw [cube_affine_scale, smul_zero, zero_add, add_zero]
  have hcore : cube y (n-2) = translateSet y (r • cube (0 : Vec d) (-2)) := by
    rw [cube_affine_scale, smul_zero, zero_add]
    rfl
  have hfin : volume Q ≠ ∞ := (Model.cube_isDomain y n).2.1.measure_lt_top.ne
  have hgL : MemVectorL2 Q g := Lp.memLp g
  have hg' := memLp_gagliardoKernel_of_fracSeminorm_lt_top
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hfin hgL hg
  obtain ⟨w₀, hw₀, hwg, hm, hgm, hg₀, _, hw₀sol⟩ :=
    Prelim.exists_meanZero_unitCube_solution y n a w g hgL hg' hw
  have hT : Measurable T := (measurable_const_smul r).add_const y
  have hmap : Measure.map T (volume.restrict U) =
      ENNReal.ofReal ((r ^ d)⁻¹) • volume.restrict Q := by
    change Measure.map ((fun x : Vec d ↦ x+y) ∘ fun x ↦ r • x) _ = _
    have ht : Measurable (fun x : Vec d ↦ x+y) := measurable_add_const y
    rw [← Measure.map_map ht (measurable_const_smul r), map_smul_volume_restrict hr,
      Measure.map_smul (hf := ht.aemeasurable),
      (measurePreserving_addRight_restrict_translateSet y (r • U)).map_eq, ← hQ]
  have hb (i j : Fin d) : MemLp (fun x ↦ b x i j) ⊤ (volume.restrict U) := by
    have hmem : MemLp (fun x ↦ a x i j) ⊤ (Measure.map T (volume.restrict U)) := by
      rw [hmap]
      exact (ha i j).smul_measure ENNReal.ofReal_ne_top
    exact hmem.comp_of_map hT.aemeasurable
  have hs₀ : ∀ᵐ x ∂volume.restrict U, symmPart (b x) = ν • (1 : Mat d) := by
    have hsym : ∀ᵐ x ∂Measure.map T (volume.restrict U), symmPart (a x) = ν • (1 : Mat d) := by
      rw [hmap]
      refine Measure.ae_smul_measure ?_ _
      filter_upwards [hs] with x hx
      rw [symmPart_eq_smul_add_transpose, hx, smul_smul]
      congr 1
      ring
    exact ae_of_ae_map hT.aemeasurable hsym
  have hfrac : Prelim.fracSeminorm (1 / 4) U g₀ =
      ENNReal.ofReal (r ^ (1 / 4 : ℝ)) * Prelim.fracSeminorm (1 / 4) Q g := by
    rw [hQ]
    exact fracSeminorm_quarter_pullback_unit y hr g (volumeAverageVec Q g)
  have hg₀frac : Prelim.fracSeminorm (1 / 4) U g₀ < ⊤ := by
    rw [hfrac]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg
  have h₀ := h b ν σ hν hσ hb hs₀ w₀ g₀ hg₀ hg₀frac hm hgm hw₀sol
  have hgrad : vectorNormalizedL2On (cube (0 : Vec d) (-2)) w₀.grad =
      vectorNormalizedL2On (cube y (n-2)) w.grad := by
    unfold vectorNormalizedL2On normalizedL2On
    simp_rw [euclideanNorm_sq, hwg]
    rw [hcore, volumeAverage_translateSet_smul_set_comp_affine_of_pos hr]
  have hosc : oscillationScaled 0 U w₀.toFun = oscillationScaled n Q w.toFun := by
    unfold oscillationScaled normalizedL2On
    have hmU : volumeAverage U w₀.toFun = 0 := hm
    simp only [hmU, neg_zero, zpow_zero, one_mul, sub_zero, hw₀, mul_pow]
    change Real.sqrt (volumeAverage U (fun x ↦ r⁻¹ ^ 2 *
      (w.toFun (T x) - volumeAverage Q w.toFun) ^ 2)) = _
    have hmean (f : Vec d → ℝ) : volumeAverage U (fun x ↦ f (T x)) = volumeAverage Q f := by
      rw [hQ, volumeAverage_translateSet_smul_set_comp_affine_of_pos hr]
    rw [show (fun x ↦ r⁻¹ ^ 2 * (w.toFun (T x) - volumeAverage Q w.toFun) ^ 2) =
      r⁻¹ ^ 2 • (fun x ↦ (w.toFun (T x) - volumeAverage Q w.toFun) ^ 2) from rfl,
      volumeAverage_smul, hmean (fun x ↦ (w.toFun x - volumeAverage Q w.toFun) ^ 2),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hr.le),
      zpow_neg]
  have hfracR : (Prelim.fracSeminorm (1 / 4) U g₀).toReal =
      (3 : ℝ) ^ ((n : ℝ) / 4) * (Prelim.fracSeminorm (1 / 4) Q g).toReal := by
    rw [hfrac, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rw [show r = (3 : ℝ) ^ n from rfl, ← Real.rpow_intCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 2
    ring
  change Real.sqrt (ν / σ) * vectorNormalizedL2On (cube (0 : Vec d) (-2)) w₀.grad ≤
    C * (1 + homogenizationError 0 0 (1 / 16) b σ) ^ (10 / 3 : ℝ) *
      (oscillationScaled 0 U w₀.toFun + σ⁻¹ * (Prelim.fracSeminorm (1 / 4) U g₀).toReal) at h₀
  rw [hgrad, hosc, hfracR, ← homogenizationError_pullback_unit y n a (1 / 16) σ] at h₀
  have hscale : σ⁻¹ * ((3 : ℝ) ^ ((n : ℝ) / 4) *
      (Prelim.fracSeminorm (1 / 4) Q g).toReal) =
      (3 : ℝ) ^ ((n : ℝ) / 4) / σ * (Prelim.fracSeminorm (1 / 4) Q g).toReal := by ring
  rw [hscale] at h₀
  have hpow : (1 + homogenizationError y n (1 / 16) a σ) ^ (10 / 3 : ℝ) ≤
      (1 + homogenizationError y n (1 / 16) a σ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (by norm_num)
  have hM := oscillationScaled_nonneg n Q w.toFun
  exact h₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le)
    (add_nonneg hM (mul_nonneg (by positivity) ENNReal.toReal_nonneg)))

end AZCondensed
