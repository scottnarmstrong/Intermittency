module

public import AnomalousScaling.LocalStability.Exact.Readout
public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section4.Support.Dirichlet
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.LocalStability.Chain.OneCube
import AnomalousScaling.LocalStability.Far.Readout
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# Oscillation of an adjoint on one chain cube

AZ `sections/12-local-stability.tex:371–374`. The bound for either adjoint
uses the energy cap at the readout scale and the fractional norm of the
readout flux. The coefficient argument is the centered transposed field.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open scoped ENNReal

namespace AnomalousScaling.LocalStability

/-- Each adjoint's oscillation and fractional seminorm on (U_l), when its energy is
bounded by (4(arsigma_{L'}|W'|)^{-1}) and its centered field has error at most one. -/
theorem exists_loc_far_readout_oscillation_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (L' l : ℤ), L' ≤ l →
      ∀ (b : CoeffField d), IsUniformlyElliptic (cube z l) b →
      ∀ (σ σ' : ℝ), 0 < σ → 0 < σ' → σ' ≤ 2 * σ →
      homogErrorS (1 / 32) 1 z l b σ ≤ 1 →
      ∀ (ζ : Vec d), vecNormSq ζ = 1 → ∀ u : H1Function (cube z l),
      IsDivFormWeakSolutionOn b (cube z l) u (readoutFlux z L' ζ) →
      let V := cube z l
      let v := (volume V).toReal
      let w := (volume (cube z L')).toReal
      volumeAverage V (fun x ↦ vecDot (u.grad x) (matVecMul (b x) (u.grad x))) ≤
        4 * (σ' * w)⁻¹ * v⁻¹ →
      ENNReal.ofReal (cubeOscillation V l u.toFun) +
          ENNReal.ofReal ((3 : ℝ) ^ (-(7 / 8 : ℝ) * l)) *
            fracSeminorm (1 / 8) V (fun x ↦ Pi.single (0 : Fin d) (u.toFun x)) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (((l : ℝ) - L') / 8) *
          (Real.sqrt (σ * v))⁻¹ * (Real.sqrt (σ' * w))⁻¹) := by
  obtain ⟨K, hK, hchain⟩ := exists_chain_oscillation_le_energy d
  obtain ⟨A, hA, hflux⟩ := exists_far_readoutFlux_frac_le d
  refine ⟨4 * K * (2 + 2 * A), by positivity, ?_⟩
  intro z L' l hl b hb σ σ' hσ hσ' hratio he ζ hζ u hu V v w hen
  have hv : 0 < v := by
    change 0 < (volume (cube z l)).toReal
    rw [(compare_cube_domain z l).2.2.2]
    positivity
  have hw : 0 < w := by
    change 0 < (volume (cube z L')).toReal
    rw [(compare_cube_domain z L').2.2.2]
    positivity
  let T := (3 : ℝ) ^ (((l : ℝ) - L') / 8)
  let Y := (Real.sqrt (σ * v))⁻¹ * (Real.sqrt (σ' * w))⁻¹
  have hT : 1 ≤ T := Real.one_le_rpow (by norm_num)
    (div_nonneg (sub_nonneg.2 (by exact_mod_cast hl)) (by norm_num))
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  let g := readoutFlux z L' ζ
  have hf := hflux z L' l ζ hζ
  change ENNReal.ofReal ((3 : ℝ) ^ ((l : ℝ) / 8)) * fracSeminorm (1 / 8) V g ≤
    ENNReal.ofReal (A * T * (Real.sqrt (v * w))⁻¹) at hf
  have hfin : fracSeminorm (1 / 8) V g ≠ ∞ := by
    intro ht
    rw [ht, ENNReal.mul_top ((ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos three_pos _)).ne')] at hf
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hf)
  have hgR : (3 : ℝ) ^ ((l : ℝ) / 8) * (fracSeminorm (1 / 8) V g).toReal ≤
      A * T * (Real.sqrt (v * w))⁻¹ := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_three _),
      ENNReal.toReal_ofReal (by positivity)] at hh
  have hσcmp : Real.sqrt σ' ≤ 2 * Real.sqrt σ := by
    refine (Real.sqrt_le_sqrt hratio).trans ?_
    rw [Real.sqrt_mul zero_le_two]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
  have hcoef : σ⁻¹ * (Real.sqrt (v * w))⁻¹ ≤ 2 * Y := by
    have hσs := Real.sqrt_pos.2 hσ
    have hσ's := Real.sqrt_pos.2 hσ'
    have hvs := Real.sqrt_pos.2 hv
    have hws := Real.sqrt_pos.2 hw
    dsimp [Y]
    rw [Real.sqrt_mul hv.le, Real.sqrt_mul hσ.le, Real.sqrt_mul hσ'.le, mul_inv, mul_inv, mul_inv]
    nth_rw 1 [← Real.sq_sqrt hσ.le]
    field_simp
    rw [mul_comm (Real.sqrt σ) (2 : ℝ)]
    exact hσcmp
  have hforce : σ⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * l) * (fracSeminorm (1 / 8) V g).toReal) ≤
      2 * A * (T * Y) := by
    rw [show (1 / 8 : ℝ) * (l : ℝ) = (l : ℝ) / 8 by ring]
    refine (mul_le_mul_of_nonneg_left hgR (inv_nonneg.2 hσ.le)).trans ?_
    have hh := mul_le_mul_of_nonneg_left hcoef (show 0 ≤ A * T by positivity)
    linarith only [hh]
  have henergy : (Real.sqrt σ)⁻¹ * Real.sqrt
      (volumeAverage V (fun x ↦ vecDot (u.grad x) (matVecMul (b x) (u.grad x)))) ≤ 2 * Y := by
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hen) (by positivity)).trans_eq ?_
    dsimp [Y]
    rw [Real.sqrt_mul (mul_nonneg zero_le_four (inv_nonneg.2 (mul_nonneg hσ'.le hw.le))),
      Real.sqrt_mul zero_le_four, show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      Real.sqrt_inv, Real.sqrt_inv, Real.sqrt_mul hσ.le, mul_inv]
    ring
  have he0 := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) 1 z l b σ
  have heu : K * (1 + homogErrorS (1 / 32) 1 z l b σ) ^ 2 ≤ 4 * K := by
    have hh : (1 + homogErrorS (1 / 32) 1 z l b σ) ^ 2 ≤ (2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [he0]) (by linarith only [he]) 2
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm 4 K] using
      mul_le_mul_of_nonneg_left hh hK.le
  have hpos : 0 ≤ (Real.sqrt σ)⁻¹ * Real.sqrt
      (volumeAverage V (fun x ↦ vecDot (u.grad x) (matVecMul (b x) (u.grad x)))) +
        σ⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * l) * (fracSeminorm (1 / 8) V g).toReal) := by positivity
  have h1 := mul_le_mul_of_nonneg_right heu hpos
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (henergy.trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hY hT) (by norm_num))) hforce)
    (show 0 ≤ 4 * K by positivity)
  have hfinal (Q : Set (Vec d)) (u : H1Function Q) (hQ : Q = cube z l)
      (hb : IsUniformlyElliptic Q b) (hu : IsDivFormWeakSolutionOn b Q u g) :
      ENNReal.ofReal (cubeOscillation Q l u.toFun) +
          ENNReal.ofReal ((3 : ℝ) ^ (-(7 / 8 : ℝ) * l)) *
            fracSeminorm (1 / 8) Q (fun x ↦ Pi.single (0 : Fin d) (u.toFun x)) ≤
        ENNReal.ofReal (K * (1 + homogErrorS (1 / 32) 1 z l b σ) ^ 2 *
          ((Real.sqrt σ)⁻¹ * Real.sqrt (volumeAverage Q
            (fun x ↦ vecDot (u.grad x) (matVecMul (b x) (u.grad x)))) +
            σ⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * l) * (fracSeminorm (1 / 8) Q g).toReal))) := by
    have h : Q = rotCube 1 z l := hQ.trans (compare_rotCube_one z l).symm
    subst h
    refine hchain z l b hb σ hσ g ((memLp_readoutFlux z L' ζ).restrict _) ?_ u hu
    rwa [compare_rotCube_one]
  refine (hfinal V u rfl hb hu).trans (ENNReal.ofReal_le_ofReal ?_)
  change _ ≤ (4 * K * (2 + 2 * A)) * T * (Real.sqrt (σ * v))⁻¹ * (Real.sqrt (σ' * w))⁻¹
  dsimp [Y] at h2
  linarith only [h1, h2]

end AnomalousScaling.LocalStability
