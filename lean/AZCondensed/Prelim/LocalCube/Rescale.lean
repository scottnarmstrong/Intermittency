module

public import AZCondensed.Frozen.Defs.cube
public import Algsuperdiff.Section4.Support.Dirichlet
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Geometry.TriadicCubeTranslation
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
import Homogenization.Sobolev.Foundations.MeanZero

/-! # Mean-zero pullback of a forced divergence-form equation -/

public section

namespace AZCondensed.Prelim

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open Homogenization.Book.Ch01
open scoped ENNReal Pointwise

variable {d : ℕ}

private theorem cube_eq_translateSet_smul_unit (y : Vec d) (n : ℤ) :
    cube y n = translateSet y ((3 : ℝ) ^ n • cube (0 : Vec d) 0) := by
  rw [cube, cube, zero_vadd, openCubeSet_originCube_eq_smul_originCube_zero]
  ext x
  simp [translateSet, Set.mem_vadd_set, cubeScaleFactor, originCube, eq_comm, add_comm]

private theorem cast_h1_fun {U V : Set (Vec d)} (h : U = V) (w : H1Function U) :
    (h ▸ w : H1Function V).toFun = w.toFun := by
  subst V
  rfl

private theorem cast_h1_grad {U V : Set (Vec d)} (h : U = V) (w : H1Function U) :
    (h ▸ w : H1Function V).grad = w.grad := by
  subst V
  rfl

private theorem cast_h10_grad {U V : Set (Vec d)} (h : U = V) (w : H10Function U) :
    (h ▸ w : H10Function V).toH1Function.grad = w.toH1Function.grad := by
  subst V
  rfl

private theorem map_affine_restrict {r : ℝ} (hr : 0 < r) (y : Vec d) (U : Set (Vec d)) :
    Measure.map (fun x : Vec d ↦ r • x + y) (volume.restrict U) =
      ENNReal.ofReal ((r ^ d)⁻¹) • volume.restrict (translateSet y (r • U)) := by
  change Measure.map ((fun x : Vec d ↦ x + y) ∘ (fun x : Vec d ↦ r • x)) _ = _
  have hadd : Measurable (fun x : Vec d ↦ x + y) := measurable_id.add_const y
  rw [← Measure.map_map hadd (measurable_const_smul r),
    map_smul_volume_restrict hr, Measure.map_smul (hf := hadd.aemeasurable),
    (measurePreserving_addRight_restrict_translateSet y (r • U)).map_eq]

private theorem average_sub_mean_eq_zero {U : Set (Vec d)} (hU : (volume U).toReal ≠ 0)
    (f : Vec d → ℝ) (hf : IntegrableOn f U) (hfin : volume U ≠ ∞) :
    volumeAverage U (fun x ↦ f x - volumeAverage U f) = 0 := by
  unfold volumeAverage
  rw [integral_sub hf (integrableOn_const hfin), setIntegral_const]
  simp only [smul_eq_mul]
  change (volume U).toReal⁻¹ * (_ - (volume U).toReal * _) = 0
  field_simp
  ring

private theorem pullback_fractional_mem {r : ℝ} (hr : 0 < r) (y : Vec d)
    (U : Set (Vec d)) (g : Vec d → Vec d) (c : Vec d) (s : ℝ)
    (hg : MemLp (Gagliardo.gagliardoKernel s 2 g) 2
      ((volume.restrict (translateSet y (r • U))).prod
        (volume.restrict (translateSet y (r • U))))) :
    MemLp (Gagliardo.gagliardoKernel s 2 (fun x ↦ g (r • x + y) - c)) 2
      ((volume.restrict U).prod (volume.restrict U)) := by
  let T : Vec d → Vec d := fun x ↦ r • x + y
  have hT : Measurable T := (measurable_const_smul r).add_const y
  have hmap := map_affine_restrict hr y U
  have hprod :
      Measure.map (Prod.map T T) ((volume.restrict U).prod (volume.restrict U)) =
        (ENNReal.ofReal ((r ^ d)⁻¹) * ENNReal.ofReal ((r ^ d)⁻¹)) •
          ((volume.restrict (translateSet y (r • U))).prod
            (volume.restrict (translateSet y (r • U)))) := by
    rw [← Measure.map_prod_map _ _ hT hT, show Measure.map T (volume.restrict U) = _ from hmap,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have hcomp := ((hprod.symm ▸ hg.smul_measure
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))).comp_of_map
      (hT.prodMap hT).aemeasurable
  have heq : Gagliardo.gagliardoKernel s 2 (fun x ↦ g (r • x + y) - c) =
      r ^ (Gagliardo.kernelExponent d s 2) •
        (Gagliardo.gagliardoKernel s 2 g ∘ Prod.map T T) := by
    funext z
    change dist z.1 z.2 ^ (-Gagliardo.kernelExponent d s 2) •
        (g (T z.1) - c - (g (T z.2) - c)) =
      r ^ (Gagliardo.kernelExponent d s 2) •
        (dist (T z.1) (T z.2) ^ (-Gagliardo.kernelExponent d s 2) •
          (g (T z.1) - g (T z.2)))
    simp only [T, sub_sub_sub_cancel_right, dist_add_right, dist_smul₀, Real.norm_eq_abs,
      abs_of_pos hr, Real.mul_rpow hr.le dist_nonneg, smul_smul]
    rw [← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [heq]
  exact hcomp.const_smul _

/-- Lemma 3.6 (caccioppoli rescale). Pull back to the unit cube with both means removed. The value
is divided by the side length so the weak gradient and the forcing have the same scaling in the
equation. -/
theorem exists_meanZero_unitCube_solution (y : Vec d) (n : ℤ)
    (a : CoeffField d) (w : H1Function (cube y n)) (g : Vec d → Vec d)
    (hg : MemVectorL2 (cube y n) g)
    (hgfrac : MemLp (Gagliardo.gagliardoKernel (1 / 4) 2 g) 2
      ((volume.restrict (cube y n)).prod (volume.restrict (cube y n))))
    (hw : IsDivFormWeakSolutionOn a (cube y n) w g) :
    let Q := cube y n
    let U := cube (0 : Vec d) 0
    let r : ℝ := (3 : ℝ) ^ n
    let T : Vec d → Vec d := fun x ↦ r • x + y
    let g₀ := fun x ↦ g (T x) - volumeAverageVec Q g
    ∃ w₀ : H1Function U,
      (∀ x, w₀.toFun x = r⁻¹ * (w.toFun (T x) - volumeAverage Q w.toFun)) ∧
      (∀ x, w₀.grad x = w.grad (T x)) ∧
      volumeAverage U w₀.toFun = 0 ∧ volumeAverageVec U g₀ = 0 ∧
      MemVectorL2 U g₀ ∧
      MemLp (Gagliardo.gagliardoKernel (1 / 4) 2 g₀) 2
        ((volume.restrict U).prod (volume.restrict U)) ∧
      IsDivFormWeakSolutionOn (fun x ↦ a (T x)) U w₀ g₀ := by
  dsimp only
  set U := cube (0 : Vec d) 0
  let Q := cube y n
  set r : ℝ := (3 : ℝ) ^ n
  set T : Vec d → Vec d := fun x ↦ r • x + y
  have hr : 0 < r := by positivity
  have hQ : Q = translateSet y (r • U) := cube_eq_translateSet_smul_unit y n
  have hU : U = openCubeSet (originCube d 0) := by simp [U, cube]
  have hv : (volume U).toReal = 1 := by rw [hU, volume_openCubeSet_toReal]; simp [cubeVolume, cubeScaleFactor, originCube]
  have hfin : volume U ≠ ∞ := by rw [hU]; exact (volume_openCubeSet_lt_top _).ne
  have : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.2 hfin
  let v : H1Function U := ((hQ ▸ w : H1Function (translateSet y (r • U))).untranslate y).undilateSet hr rfl
  have hvf (x : Vec d) : v.toFun x = r⁻¹ * w.toFun (T x) := by
    simp only [v, H1Function.undilateSet_toFun, H1Function.untranslate_toFun, cast_h1_fun, T]
  have hvg (x : Vec d) : v.grad x = w.grad (T x) := by
    simp only [v, H1Function.undilateSet_grad, H1Function.untranslate_grad, cast_h1_grad, T]
  have hmean (f : Vec d → ℝ) :
      volumeAverage U (fun x ↦ f (T x)) = volumeAverage Q f := by
    rw [hQ, volumeAverage_translateSet_smul_set_comp_affine_of_pos hr y U f]
  have hmap := map_affine_restrict hr y U
  rw [← hQ] at hmap
  have hgp : MemVectorL2 U (fun x ↦ g (T x)) := by
    exact (hmap.symm ▸ hg.smul_measure ENNReal.ofReal_ne_top).comp_of_map
      ((measurable_const_smul r).add_const y).aemeasurable
  let g₀ : Vec d → Vec d := fun x ↦ g (T x) - volumeAverageVec Q g
  have hg₀ : MemVectorL2 U g₀ := hgp.sub (memLp_const _)
  let w₀ := v.addConst (-r⁻¹ * volumeAverage Q w.toFun)
  refine ⟨w₀, ?_, ?_, ?_, ?_, hg₀, ?_, ?_⟩
  · intro x
    rw [H1Function.addConst_apply]
    rw [hvf]
    ring
  · intro x
    rw [H1Function.grad_addConst, hvg]
  · have hm : volumeAverage U v.toFun = r⁻¹ * volumeAverage Q w.toFun := by
      rw [show v.toFun = r⁻¹ • (fun x ↦ w.toFun (T x)) from funext hvf,
        volumeAverage_smul, hmean]
    have h := average_sub_mean_eq_zero (U := U) (by simp [hv]) v.toFun
      v.integrableOn hfin
    rw [hm] at h
    convert h using 2
    funext x
    rw [H1Function.addConst_apply]
    ring
  · ext i
    change volumeAverage U (fun x ↦ g (T x) i - volumeAverage Q (fun x ↦ g x i)) = 0
    have hi : IntegrableOn (fun x ↦ g (T x) i) U :=
      (hgp.eval i).integrable (by norm_num)
    rw [← hmean]
    exact average_sub_mean_eq_zero (by simp [hv]) _ hi hfin
  · change MemLp (Gagliardo.gagliardoKernel (1 / 4) 2 g) 2
      ((volume.restrict Q).prod (volume.restrict Q)) at hgfrac
    rw [hQ] at hgfrac
    exact pullback_fractional_mem hr y U g (volumeAverageVec Q g) _ hgfrac
  · intro φ
    have hpre : U = r⁻¹ • (r • U) := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    let ψ : H10Function Q := hQ.symm ▸
      ((H10Function.unscale (inv_pos.mpr hr) (hpre ▸ φ)).translate y)
    have hψ (x : Vec d) : ψ.toH1Function.grad (T x) = r⁻¹ • φ.toH1Function.grad x := by
      simp only [ψ, cast_h10_grad, H10Function.translate_toH1Function, H1Function.translate_grad,
        H10Function.unscale_toH1Function, H1Function.unscale_grad, T, add_sub_cancel_right,
        smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have htest := hw ψ
    let F : Vec d → ℝ := fun x ↦ vecDot (matVecMul (a x) (w.grad x)) (ψ.toH1Function.grad x)
    let G : Vec d → ℝ := fun x ↦ vecDot (g x) (ψ.toH1Function.grad x)
    change (∫ x in Q, F x) = -∫ x in Q, G x at htest
    rw [hQ, setIntegral_translateSet_smul_set_eq_comp_affine_of_pos hr y U,
      setIntegral_translateSet_smul_set_eq_comp_affine_of_pos hr y U] at htest
    change (r ^ d) • (∫ x in U, F (T x)) = -((r ^ d) • ∫ x in U, G (T x)) at htest
    simp only [F, G, hψ, vecDot_smul_right, integral_const_mul, smul_eq_mul] at htest
    have hnorm : (r ^ d) * r⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero _ hr.ne') (inv_ne_zero hr.ne')
    have htest' : (∫ x in U, vecDot (matVecMul (a (T x)) (w.grad (T x)))
        (φ.toH1Function.grad x)) = -∫ x in U, vecDot (g (T x)) (φ.toH1Function.grad x) := by
      apply mul_left_cancel₀ hnorm
      linear_combination htest
    change (∫ x in U, vecDot (matVecMul (a (T x)) (w₀.grad x))
      (φ.toH1Function.grad x)) = -∫ x in U, vecDot (g (T x) - volumeAverageVec Q g)
        (φ.toH1Function.grad x)
    have hw₀grad (x : Vec d) : w₀.grad x = w.grad (T x) := by
      rw [H1Function.grad_addConst, hvg]
    simp only [hw₀grad, integral_vecDot_sub_const_zeroTraceGrad_eq hgp]
    exact htest'

end AZCondensed.Prelim
