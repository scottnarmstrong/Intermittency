module

public import Homogenization.Sobolev.Foundations.AxisCube
public import Homogenization.Sobolev.Foundations.CoerciveH1
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
import AnomalousScaling.Prelim.ShellDecay.Harmonic
import AnomalousScaling.Prelim.ShellLocal.Fold
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
import Homogenization.Sobolev.Foundations.CoerciveH1Translation
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.AxisCubeHarmonicCovariance
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.LocalScaledDatumEnergy

/-!
# The harmonic adjoint bound on an arbitrary cube
-/

public section

open Homogenization MeasureTheory Set Filter
open scoped ENNReal Pointwise

namespace AnomalousScaling.Prelim.ShellDecay

/-- Transport the unit-cube harmonic estimate to a cube of arbitrary side.
The derivative scaling and volume scaling leave the factor `t^(-d/2)`. -/
theorem exists_dirichletDivergence_harmonicBound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : Vec d) (S : ℝ), 0 < S →
        ∀ (u : H10Function (axisCube b S)) {η : Vec d → Vec d},
          MemVectorL2 (axisCube b S) η →
          (∀ φ : H10Function (axisCube b S),
            ∫ y in axisCube b S, vecDot (u.grad y) (φ.grad y) =
              -(∫ y in axisCube b S, vecDot (η y) (φ.grad y))) →
          ∀ x ∈ axisCube b S, ∀ t : ℝ, 0 < t →
            4 * (d : ℝ) * t ≤ S / 2 →
            (∀ᵐ y ∂volume.restrict (axisCube b S ∩
              euclideanBall x (4 * (d : ℝ) * t)), η y = 0) →
            ∀ᵐ y ∂volume.restrict (axisCube b S ∩ euclideanBall x t),
              ‖HilbertVec.ofVec (u.grad y)‖ ≤
                C * t ^ (-(d : ℝ) / 2) * ‖u.toH1Function.gradToHilbertVectorL2‖ := by
  obtain ⟨C, hC, hunit⟩ := exists_unitDirichletDivergence_harmonicBound d
  refine ⟨C, hC, ?_⟩
  intro b S hS
  let c := CubeCalderonZygmund.axisCubeCenter b S
  let W₀ := openCubeSet (originCube d 0)
  have hW : axisCube b S = translateSet c (S • W₀) :=
    CubeCalderonZygmund.axisCube_eq_translateSet_smul_openCubeSet_originCube_zero b S hS
  rw [hW]
  intro u η hη heq x hx t ht htmax hη0
  let W := translateSet c (S • W₀)
  let Φ : Vec d → Vec d := fun y => S • y + c
  let Ψ : Vec d → Vec d := fun y => S⁻¹ • (y - c)
  have hinv (y : Vec d) : Φ (Ψ y) = y := by
    simp [Φ, Ψ, smul_inv_smul₀ hS.ne']
  have hpre : Φ ⁻¹' W = W₀ := by
    ext y
    simp [Φ, W, mem_translateSet_iff_sub_mem, Set.mem_smul_set_iff_inv_smul_mem₀ hS.ne',
      inv_smul_smul₀ hS.ne']
  have hx₀ : Ψ x ∈ W₀ := by
    rw [← hpre, mem_preimage, hinv]
    exact hx
  have hball (R : ℝ) : Φ ⁻¹' (W ∩ euclideanBall x R) =
      W₀ ∩ euclideanBall (Ψ x) (R / S) := by
    rw [preimage_inter, hpre]
    congr 1
    ext y
    change euclideanSqDist (Φ y) x < R ^ 2 ↔ euclideanSqDist y (Ψ x) < (R / S) ^ 2
    have hh : euclideanSqDist (Φ y) x = S ^ 2 * euclideanSqDist y (Ψ x) := calc
      _ = euclideanSqDist (Φ y) (Φ (Ψ x)) := by rw [hinv]
      _ = _ := by
        dsimp only [Φ]
        rw [euclideanSqDist_add_right, euclideanSqDist_smul_smul]
    rw [hh, div_pow, lt_div_iff₀' (by positivity)]
  let k := ENNReal.ofReal ((S ^ d)⁻¹)
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hemb : MeasurableEmbedding Φ := (AnomalousScaling.Prelim.ShellLocal.map_affine_restrict hS c W).1
  have hmap (A : Set (Vec d)) : Measure.map Φ (volume.restrict (Φ ⁻¹' A)) =
      k • volume.restrict A := (AnomalousScaling.Prelim.ShellLocal.map_affine_restrict hS c A).2
  have hae (A : Set (Vec d)) (p : Vec d → Prop) :
      (∀ᵐ y ∂volume.restrict (Φ ⁻¹' A), p (Φ y)) ↔ ∀ᵐ y ∂volume.restrict A, p y := by
    rw [← hemb.ae_map_iff, hmap, Measure.ae_ennreal_smul_measure_iff hk]
  have hint (f : Vec d → ℝ) : (∫ y in W₀, f (Φ y)) = k.toReal * ∫ y in W, f y := by
    rw [← hpre, ← hemb.integral_map, hmap, integral_smul_measure, smul_eq_mul]
  let w := (H10Function.untranslate c u).unscale hS
  let H : Vec d → Vec d := fun y => S • η (Φ y)
  have hg (y : Vec d) : w.grad y = S • u.grad (Φ y) := rfl
  have hH : MemVectorL2 W₀ H := by
    have hηm : MemLp η 2 (Measure.map Φ (volume.restrict W₀)) := by
      rw [← hpre, hmap]
      exact hη.of_measure_le_smul (c := k) ENNReal.ofReal_ne_top le_rfl
    exact ((hemb.memLp_map_measure_iff.1 hηm).const_smul S)
  have hw (φ : H10Function W₀) :
      (∫ y in W₀, vecDot (w.grad y) (φ.grad y)) =
        -(∫ y in W₀, vecDot (H y) (φ.grad y)) := by
    have hset : W₀ = S⁻¹ • (S • W₀) := by
      rw [smul_smul, inv_mul_cancel₀ hS.ne', one_smul]
    have key : ∀ W', W' = S⁻¹ • (S • W₀) → ∀ φ' : H10Function W',
        ∃ ψ' : H10Function (S • W₀), ∀ z, ψ'.grad z = S⁻¹ • φ'.grad (S⁻¹ • z) := by
      rintro W' rfl φ'
      exact ⟨φ'.unscale (inv_pos.mpr hS), fun _ => rfl⟩
    obtain ⟨ψ₀, hψ₀⟩ := key W₀ hset φ
    let ψ := ψ₀.translate c
    have hψ (y : Vec d) : ψ.grad (Φ y) = S⁻¹ • φ.grad y := by
      change ψ₀.grad (S • y + c - c) = _
      rw [hψ₀, add_sub_cancel_right, inv_smul_smul₀ hS.ne']
    have hconvert (F : Vec d → Vec d) (y : Vec d) :
        vecDot (S • F (Φ y)) (φ.grad y) =
          S ^ 2 * vecDot (F (Φ y)) (ψ.grad (Φ y)) := by
      rw [hψ, vecDot_smul_left, vecDot_smul_right]
      field_simp
    simp only [hg, H, hconvert, integral_const_mul]
    rw [hint (fun z => vecDot (u.grad z) (ψ.grad z)),
      hint (fun z => vecDot (η z) (ψ.grad z)), heq ψ, mul_neg, mul_neg]
  have hτ : 0 < t / S := div_pos ht hS
  have hτmax : 4 * (d : ℝ) * (t / S) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hS]
    linarith only [htmax]
  have hH₀ : ∀ᵐ y ∂volume.restrict (W₀ ∩ euclideanBall (Ψ x) (4 * (d : ℝ) * (t / S))),
      H y = 0 := by
    rw [← mul_div_assoc, ← hball]
    exact ((hae _ _).2 hη0).mono fun y hy => by change S • η (Φ y) = 0; rw [hy, smul_zero]
  have hbound := hunit w hH hw (Ψ x) hx₀ (t / S) hτ hτmax hH₀
  have henergy : ‖w.toH1Function.gradToHilbertVectorL2‖ =
      S * S ^ (-(d : ℝ) / 2) * ‖u.toH1Function.gradToHilbertVectorL2‖ := by
    have hn (a : H1Function W₀) := congrArg ENNReal.toReal
      (CubeCalderonZygmund.eLpNorm_hilbertify_grad_two_eq_ofReal_norm_gradToHilbertVectorL2 a)
    have hnorm := hn w.toH1Function
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hnorm
    rw [← hnorm]
    have hfun : hilbertifyVecField w.grad =
        S • (hilbertifyVecField u.grad ∘ Φ) := by
      funext y
      rw [hilbertifyVecField, hg]
      rfl
    have hchange : eLpNorm (hilbertifyVecField u.grad ∘ Φ) 2 (volume.restrict W₀) =
        eLpNorm (hilbertifyVecField u.grad) 2 (k • volume.restrict W) := by
      rw [← congrArg (volume.restrict) hpre, ← hemb.eLpNorm_map_measure, hmap]
    rw [hfun, eLpNorm_const_smul, Real.enorm_eq_ofReal hS.le, hchange,
      eLpNorm_smul_measure_of_ne_zero hk,
      smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      CubeCalderonZygmund.eLpNorm_hilbertify_grad_two_eq_ofReal_norm_gradToHilbertVectorL2]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hS.le, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (norm_nonneg _)]
    dsimp only [k]
    rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_neg hS.le, ← Real.rpow_mul hS.le]
    rw [show -(d : ℝ) * (1 / 2) = -(d : ℝ) / 2 by ring, mul_assoc]
  have hpow : (t / S) ^ (-(d : ℝ) / 2) * S ^ (-(d : ℝ) / 2) = t ^ (-(d : ℝ) / 2) := by
    rw [Real.div_rpow ht.le hS.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS _).ne']
  refine (hae _ _).1 ?_
  rw [hball]
  filter_upwards [hbound] with y hy
  rw [hg, henergy] at hy
  change ‖S • HilbertVec.ofVec (u.grad (Φ y))‖ ≤ _ at hy
  rw [norm_smul, Real.norm_of_nonneg hS.le] at hy
  apply (mul_le_mul_iff_right₀ hS).1
  refine hy.trans_eq ?_
  calc
    _ = (C * S * ‖u.toH1Function.gradToHilbertVectorL2‖) *
        ((t / S) ^ (-(d : ℝ) / 2) * S ^ (-(d : ℝ) / 2)) := by ring
    _ = _ := by rw [hpow]; ring

end AnomalousScaling.Prelim.ShellDecay
