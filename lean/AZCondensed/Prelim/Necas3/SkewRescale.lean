module

public import AZCondensed.Frozen.Defs.cube
public import Algsuperdiff.Frozen.Section24.UnitCubeSkewW2Infinity.GradientW1Infinity
public import Algsuperdiff.Frozen.Section24.UnitCubeSkewW2Infinity.ValueL2
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.UnitCube
import Algsuperdiff.Section24.UnitCubeSkewW2Infinity.ValueL2
import Algsuperdiff.Section24.Sensitivity.Provider.Lambda.CubeRatio
import Algsuperdiff.Section5.Support.CubeCarrier
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Casts
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry

/-! # Weak skew derivatives under the affine change of cube coordinates

Adapted from `AnomalousScaling/Prelim/Perturb/SmoothGauge.lean` for the unit-cube norm estimates.
The weak derivatives themselves are transported by the affine (H^1) change of variables. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz
open Algsuperdiff.Section24.UnitCubeSkewW2Infinity
open Algsuperdiff.Section24.Sensitivity.Provider.Lambda (matrixNorm_smul)
open Algsuperdiff.Section5.Support (cubeSetAt_eq_translateSet isOpenBoundedConvexDomain_cubeSetAt)
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Necas

variable {d : ℕ}

/-- A skew field in (W^{2,infty}) with weak first and second derivatives
represented by the specified linear maps. -/
@[expose] def IsSkewW2InfinityOn (U : Set (Vec d)) (H : CoeffField d)
    (D : Vec d → Vec d →L[ℝ] Mat d) (T : Vec d → Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) : Prop :=
  (∀ᵐ x ∂volumeMeasureOn U, symmPart (H x) = 0) ∧
  (∀ i j, MemLp (fun x ↦ H x i j) ⊤ (volumeMeasureOn U)) ∧
  (∀ k i j, MemLp (fun x ↦ D x (basisVec k) i j) ⊤ (volumeMeasureOn U)) ∧
  (∀ l k i j, MemLp (fun x ↦ T x (basisVec l) (basisVec k) i j) ⊤ (volumeMeasureOn U)) ∧
  (∀ k i j, HasWeakPartialDerivOn U k (fun x ↦ H x i j) (fun x ↦ D x (basisVec k) i j)) ∧
  (∀ l k i j, HasWeakPartialDerivOn U l (fun x ↦ D x (basisVec k) i j)
    (fun x ↦ T x (basisVec l) (basisVec k) i j))

/-- The sum of the (L^infty) norms of a field and its first two weak
derivatives, with the derivative terms multiplied by the corresponding
powers of the length (3^m). -/
@[expose] noncomputable def skewW2ScaleNorm (U : Set (Vec d)) (m : ℤ)
    (H : CoeffField d) (D : Vec d → Vec d →L[ℝ] Mat d)
    (T : Vec d → Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) : ℝ :=
  (eLpNorm (fun x ↦ matrixNorm (H x)) ⊤ (volumeMeasureOn U)).toReal +
    (3 : ℝ) ^ m * (eLpNorm (fun x ↦ matrixDerivativeNorm (D x)) ⊤ (volumeMeasureOn U)).toReal +
    ((3 : ℝ) ^ m) ^ 2 *
      (eLpNorm (fun x ↦ matrixSecondDerivativeNorm (T x)) ⊤ (volumeMeasureOn U)).toReal

private theorem abs_le_essentialSup {U : Set (Vec d)} {f : Vec d → ℝ}
    (hf : MemLp f ⊤ (volumeMeasureOn U)) :
    ∀ᵐ x ∂volumeMeasureOn U, f x ≤ (eLpNorm f ⊤ (volumeMeasureOn U)).toReal :=
  (ae_abs_le_toReal_eLpNorm_top hf.eLpNorm_ne_top).mono fun x hx ↦ (le_abs_self (f x)).trans hx

private theorem lInfinity_le_of_ae_bound {U : Set (Vec d)} {f : Vec d → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ x ∂volumeMeasureOn U, 0 ≤ f x ∧ f x ≤ M) :
    (eLpNorm f ⊤ (volumeMeasureOn U)).toReal ≤ M := by
  by_cases hm : AEStronglyMeasurable f (volumeMeasureOn U)
  · rw [eLpNorm_exponent_top hm]
    exact ENNReal.toReal_le_of_le_ofReal hM (eLpNormEssSup_le_of_ae_bound
      (h.mono fun _ hx ↦ (Real.norm_of_nonneg hx.1).trans_le hx.2))
  · rw [eLpNorm_of_not_aestronglyMeasurable hm, ENNReal.toReal_top]
    exact hM

private theorem weakGrad_unit_pull (z : Vec d) (l : ℤ)
    {f : Vec d → ℝ} {g : Vec d → Vec d}
    (hf : MemLp f ⊤ (volumeMeasureOn (cube z l)))
    (hg : ∀ i, MemLp (fun x ↦ g x i) ⊤ (volumeMeasureOn (cube z l)))
    (h : HasWeakGradientOn (cube z l) f g) :
    HasWeakGradientOn (openCubeSet (originCube d 0))
      (fun x ↦ f ((3 : ℝ) ^ l • x + z)) (fun x ↦ (3 : ℝ) ^ l • g ((3 : ℝ) ^ l • x + z)) := by
  let r : ℝ := (3 : ℝ) ^ l
  let U := openCubeSet (originCube d 0)
  have hr : 0 < r := by positivity
  have hc : cube z l = translateSet z (r • U) := by
    exact (cubeSetAt_eq_translateSet z l).trans (congrArg (translateSet z)
      (openCubeSet_originCube_eq_smul_originCube_zero l))
  have : IsFiniteMeasure (volumeMeasureOn (cube z l)) :=
    (isOpenBoundedConvexDomain_cubeSetAt z l).isFiniteMeasure_restrict_volume
  let fH : H1Function (cube z l) :=
    ⟨f, g, hf.mono_exponent le_top, fun i ↦ (hg i).mono_exponent le_top, h⟩
  let G := ((Homogenization.Book.Ch03.castH1Domain hc fH).untranslate z).unscale hr
  have hfun : G.toFun = (fun x ↦ f (r • x + z)) := by
    funext x
    simp only [G, H1Function.unscale_toFun, H1Function.untranslate_toFun,
      Homogenization.Book.Ch03.castH1Domain_toFun, fH]
  have hgrad : G.grad = (fun x ↦ r • g (r • x + z)) := by
    funext x
    simp only [G, H1Function.unscale_grad, H1Function.untranslate_grad,
      Homogenization.Book.Ch03.castH1Domain_grad, fH]
  exact hfun ▸ hgrad ▸ G.hasWeakGradient

private theorem weakPartial_const_mul {U : Set (Vec d)} {i : Fin d}
    {f g : Vec d → ℝ} (h : HasWeakPartialDerivOn U i f g) (c : ℝ) :
    HasWeakPartialDerivOn U i (fun x ↦ c * f x) (fun x ↦ c * g x) := by
  intro φ hφ hc hs
  simp_rw [mul_assoc, integral_const_mul, h φ hφ hc hs, mul_neg]

private theorem derivativeNorm_smul_le (c : ℝ) (hc : 0 ≤ c) (D : Vec d →L[ℝ] Mat d) :
    matrixDerivativeNorm (c • D) ≤ c * matrixDerivativeNorm D := by
  refine csSup_le (matrixDerivativeNorm_range_nonempty (c • D)) ?_
  rintro _ ⟨v, rfl⟩
  change matrixNorm (c • D v.1) ≤ _
  rw [matrixNorm_smul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (matrixNorm_apply_le_matrixDerivativeNorm D v.1 v.2) hc

private theorem secondDerivativeNorm_smul_le (c : ℝ) (hc : 0 ≤ c)
    (T : Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) :
    matrixSecondDerivativeNorm (c • T) ≤ c * matrixSecondDerivativeNorm T := by
  refine csSup_le (matrixSecondDerivativeNorm_range_nonempty (c • T)) ?_
  rintro _ ⟨v, rfl⟩
  change matrixDerivativeNorm (c • T v.1) ≤ _
  exact (derivativeNorm_smul_le c hc (T v.1)).trans
    (mul_le_mul_of_nonneg_left (matrixDerivativeNorm_apply_le_matrixSecondDerivativeNorm T v.1 v.2) hc)

/-- Pull a skew (W^{2,infty}) field from a subcube back onto the unit
cube. The rescaled derivative and normalized value gauges are bounded by
the scaled (W^{2,infty}) norm on the parent. -/
theorem exists_unit_rescaled_skew (z y : Vec d) (m l : ℤ) (hl : l ≤ m)
    (hsub : cube y l ⊆ cube z m) (H : CoeffField d)
    (D : Vec d → Vec d →L[ℝ] Mat d) (T : Vec d → Vec d →L[ℝ] (Vec d →L[ℝ] Mat d))
    (hH : IsSkewW2InfinityOn (cube z m) H D T) :
    ∃ h : UnitCubeSkewW2Infinity d,
      h.toLInfSkewMatrixFieldOn.1.1 = (fun x ↦ H ((3 : ℝ) ^ l • x + y)) ∧
      h.gradientW1Infinity ≤ skewW2ScaleNorm (cube z m) m H D T ∧
      h.valueL2 ≤ skewW2ScaleNorm (cube z m) m H D T := by
  let U := cube z m
  let V := cube y l
  let U₀ := openCubeSet (originCube d 0)
  let r : ℝ := (3 : ℝ) ^ l
  let f : Vec d → Vec d := fun x ↦ r • x + y
  have hr : 0 < r := by positivity
  have hV : V = translateSet y (r • U₀) := by
    exact (cubeSetAt_eq_translateSet y l).trans (congrArg (translateSet y)
      (openCubeSet_originCube_eq_smul_originCube_zero l))
  have hμ := measurePreserving_addRight_restrict_translateSet y (r • U₀)
  have hs : Measure.QuasiMeasurePreserving (fun x : Vec d ↦ r • x)
      (volumeMeasureOn U₀) (volumeMeasureOn (r • U₀)) :=
    (Measure.quasiMeasurePreserving_smul (μ := volume) hr.ne').restrict
      (fun x hx ↦ Set.smul_mem_smul_set hx)
  have hpull : Measure.QuasiMeasurePreserving f (volumeMeasureOn U₀) (volumeMeasureOn U) := by
    have h := hμ.quasiMeasurePreserving.comp hs
    rw [← hV] at h
    exact h.mono_right (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set _ hsub))
  have pull {g : Vec d → ℝ} (hg : MemLp g ⊤ (volumeMeasureOn U)) :
      MemLp (fun x ↦ g (f x)) ⊤ (volumeMeasureOn U₀) := by
    have hv := hg.mono_measure (Measure.restrict_mono_set _ hsub)
    change MemLp g ⊤ (volume.restrict V) at hv
    rw [hV] at hv
    have ht := hv.comp_measurePreserving hμ
    have hmap := map_smul_volume_restrict hr U₀
    exact (show MemLp (fun x ↦ g (x + y)) ⊤
        (Measure.map (fun x : Vec d ↦ r • x) (volumeMeasureOn U₀)) by
      rw [hmap]
      exact ht.smul_measure ENNReal.ofReal_ne_top).comp_of_map
        hs.aemeasurable
  obtain ⟨hsk, hm, hd, ht, h₁, h₂⟩ := hH
  let h : UnitCubeSkewW2Infinity d := {
    toLInfSkewMatrixFieldOn := ⟨⟨fun x ↦ H (f x), fun i j ↦ pull (hm i j)⟩, hpull.ae hsk⟩
    firstDeriv := fun x ↦ r • D (f x)
    secondDeriv := fun x ↦ r ^ 2 • T (f x)
    firstDeriv_memLp := fun k i j ↦ (pull (hd k i j)).const_mul r
    secondDeriv_memLp := fun p k i j ↦ (pull (ht p k i j)).const_mul (r ^ 2)
    hasWeakPartialDeriv_value := fun k i j ↦ by
      apply weakGrad_unit_pull y l (g := fun x q ↦ D x (basisVec q) i j)
        ((hm i j).mono_measure (Measure.restrict_mono_set _ hsub))
        (fun q ↦ (hd q i j).mono_measure (Measure.restrict_mono_set _ hsub)) _ k
      exact fun q ↦ (h₁ q i j).restrict (isOpenBoundedConvexDomain_cubeSetAt y l).isOpen hsub
    hasWeakPartialDeriv_firstDeriv := fun p k i j ↦ by
      have hw := weakGrad_unit_pull y l (g := fun x q ↦ T x (basisVec q) (basisVec k) i j)
        ((hd k i j).mono_measure (Measure.restrict_mono_set _ hsub))
        (fun q ↦ (ht q k i j).mono_measure (Measure.restrict_mono_set _ hsub))
        (fun q ↦ (h₂ q k i j).restrict (isOpenBoundedConvexDomain_cubeSetAt y l).isOpen hsub) p
      change HasWeakPartialDerivOn U₀ p (fun x ↦ r * D (f x) (basisVec k) i j)
        (fun x ↦ r ^ 2 * T (f x) (basisVec p) (basisVec k) i j)
      simpa only [r, f, Pi.smul_apply, smul_eq_mul, pow_two, mul_assoc]
        using weakPartial_const_mul hw r }
  let M := (eLpNorm (fun x ↦ matrixNorm (H x)) ⊤ (volumeMeasureOn U)).toReal
  let A := (eLpNorm (fun x ↦ matrixDerivativeNorm (D x)) ⊤ (volumeMeasureOn U)).toReal
  let B := (eLpNorm (fun x ↦ matrixSecondDerivativeNorm (T x)) ⊤ (volumeMeasureOn U)).toReal
  have hm' : MemLp (fun x ↦ matrixNorm (H x)) ⊤ (volumeMeasureOn U) :=
    (memLp_pi_iff.2 fun i ↦ memLp_pi_iff.2 fun j ↦ hm i j).norm.const_mul ((d : ℝ) ^ 2)
      |>.mono' (continuous_matrixNorm.comp_aestronglyMeasurable
        (aestronglyMeasurable_of_entries fun i j ↦ (hm i j).aestronglyMeasurable))
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (matrixNorm_nonneg _)]
          exact matrixNorm_le_sq_mul_norm _)
  have hd' : MemLp (fun x ↦ matrixDerivativeNorm (D x)) ⊤ (volumeMeasureOn U) :=
    ((memLp_matrixDerivative_of_entries hd).norm.const_mul ((d : ℝ) ^ 2)).mono'
      (aestronglyMeasurable_matrixDerivativeNorm_of_memLp hd)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (matrixDerivativeNorm_nonneg _)]
        exact matrixDerivativeNorm_le_sq_mul_norm _)
  have ht' : MemLp (fun x ↦ matrixSecondDerivativeNorm (T x)) ⊤ (volumeMeasureOn U) := by
    have hb : MemLp (fun x ↦ (d : ℝ) ^ 2 *
        ∑ p : Fin d, ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          |T x (basisVec p) (basisVec k) i j|) ⊤ (volumeMeasureOn U) :=
      (memLp_finsetSum Finset.univ fun p _ ↦ memLp_finsetSum Finset.univ fun k _ ↦
        memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦
          (ht p k i j).abs).const_mul _
    refine hb.mono' (aestronglyMeasurable_matrixSecondDerivativeNorm_of_memLp ht)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (Real.norm_of_nonneg (matrixSecondDerivativeNorm_nonneg (T x))).trans_le
      (matrixSecondDerivativeNorm_le_sq_mul_sum (T x))
  have hA : (eLpNorm (fun x ↦ matrixDerivativeNorm (h.firstDeriv x)) ⊤ (volumeMeasureOn U₀)).toReal
      ≤ r * A := by
    apply lInfinity_le_of_ae_bound (by positivity)
    filter_upwards [hpull.ae (abs_le_essentialSup hd')] with x hx
    refine ⟨matrixDerivativeNorm_nonneg _, ?_⟩
    change matrixDerivativeNorm (r • D (f x)) ≤ _
    exact (derivativeNorm_smul_le r hr.le (D (f x))).trans (mul_le_mul_of_nonneg_left hx hr.le)
  have hB : (eLpNorm (fun x ↦ matrixSecondDerivativeNorm (h.secondDeriv x)) ⊤
      (volumeMeasureOn U₀)).toReal ≤ r ^ 2 * B := by
    apply lInfinity_le_of_ae_bound (by positivity)
    filter_upwards [hpull.ae (abs_le_essentialSup ht')] with x hx
    refine ⟨matrixSecondDerivativeNorm_nonneg _, ?_⟩
    change matrixSecondDerivativeNorm (r ^ 2 • T (f x)) ≤ _
    exact (secondDerivativeNorm_smul_le _ (sq_nonneg r) (T (f x))).trans
      (mul_le_mul_of_nonneg_left hx (sq_nonneg r))
  have hM : h.valueL2 ≤ M := by
    change (eLpNorm (fun x ↦ matrixNorm (H (f x))) 2 (volumeMeasureOn U₀)).toReal ≤ M
    have hme : AEStronglyMeasurable (fun x ↦ matrixNorm (H (f x))) (volumeMeasureOn U₀) :=
      hm'.aestronglyMeasurable.comp_quasiMeasurePreserving hpull
    refine ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg ?_
    have h := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hme (C := M)
      ((hpull.ae (abs_le_essentialSup hm')).mono fun x hx ↦ by
        rwa [Real.norm_of_nonneg (matrixNorm_nonneg _)])
    have hv : volumeMeasureOn U₀ Set.univ = 1 := by
      rw [volumeMeasureOn, Measure.restrict_apply_univ, volume_openCubeSet_originCube_zero]
    simpa only [hv, ENNReal.one_rpow, one_mul] using h
  have hrm : r ≤ (3 : ℝ) ^ m := zpow_le_zpow_right₀ (by norm_num) hl
  have hM₀ : 0 ≤ M := ENNReal.toReal_nonneg
  have hA₀ : 0 ≤ A := ENNReal.toReal_nonneg
  have hB₀ : 0 ≤ B := ENNReal.toReal_nonneg
  have hMA : 0 ≤ M + (3 : ℝ) ^ m * A := by positivity
  have hBM : 0 ≤ ((3 : ℝ) ^ m) ^ 2 * B := by positivity
  refine ⟨h, rfl, ?_, ?_⟩
  · apply max_le
    · exact hB.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrm 2) hB₀).trans
        (le_add_of_nonneg_left hMA))
    · exact hA.trans ((mul_le_mul_of_nonneg_right hrm hA₀).trans
        ((le_add_of_nonneg_left hM₀).trans (le_add_of_nonneg_right hBM)))
  · exact hM.trans ((le_add_of_nonneg_right (by positivity : 0 ≤ (3 : ℝ) ^ m * A)).trans
      (le_add_of_nonneg_right hBM))

end AZCondensed.Necas
