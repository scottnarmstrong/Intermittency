module

public import Homogenization.Sobolev.WeakDerivatives
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Weak derivatives of locally restricted Lipschitz fields

On the open domain, the almost-everywhere Fréchet derivative gives the weak
partial derivative used in ABK26's smooth-skew response estimates.
-/

public section

open Homogenization MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace AnomalousScaling

variable {d : ℕ}

/-- A coordinate derivative of a Lipschitz function on an open set is a bounded weak derivative. -/
theorem weakPartialDeriv_memLp_of_lipschitzOnWith {U : Set (Vec d)} (hU : IsOpen U)
    {f : Vec d → ℝ} {C : ℝ≥0} (hf : LipschitzOnWith C f U) (i : Fin d) :
    HasWeakPartialDerivOn U i f (fun x ↦ fderiv ℝ f x (basisVec i)) ∧
      MemLp (fun x ↦ fderiv ℝ f x (basisVec i)) ∞ (volume.restrict U) := by
  obtain ⟨g, hg, heq⟩ := hf.extend_real
  let v : Vec d := basisVec i
  have hd : ∀ᵐ x ∂volume, DifferentiableAt ℝ g x := hg.ae_differentiableAt
  have hlocal (x : Vec d) (hx : x ∈ U) : f =ᶠ[𝓝 x] g :=
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono fun y hy ↦ heq hy
  have hline₀ : (fun x ↦ lineDeriv ℝ g x v) =ᵐ[volume.restrict U]
      fun x ↦ fderiv ℝ f x v := by
    filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem hU.measurableSet] with x hx hxU
    rw [hx.lineDeriv_eq_fderiv, (hlocal x hxU).fderiv_eq]
  refine ⟨?_, (memLp_congr_ae hline₀).1
    ((hg.memLp_lineDeriv (μ := volume) v).mono_measure Measure.restrict_le_self)⟩
  intro φ hφsmooth hφcomp hφsub
  have hφ₁ : ContDiff ℝ 1 φ := hφsmooth.of_le (by simp)
  obtain ⟨D, hφlip⟩ := hφ₁.lipschitzWith_of_hasCompactSupport hφcomp one_ne_zero
  have hφdiff (x : Vec d) : DifferentiableAt ℝ φ x :=
    (hφ₁.differentiable (by simp)).differentiableAt
  have hz (x : Vec d) (hx : x ∉ U) : φ x = 0 ∧ fderiv ℝ φ x v = 0 := by
    have hxt : x ∉ tsupport φ := fun h ↦ hx (hφsub h)
    have hφ0 : φ =ᶠ[𝓝 x] 0 :=
      (show ∀ᶠ y in 𝓝 x, y ∈ (tsupport φ)ᶜ from
        (isClosed_tsupport (f := φ)).isOpen_compl.mem_nhds hxt).mono
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    refine ⟨image_eq_zero_of_notMem_tsupport hxt, ?_⟩
    rw [hφ0.fderiv_eq]
    simp
  have hfφ : ∫ x in U, f x * fderiv ℝ φ x v ∂volume =
      ∫ x, g x * fderiv ℝ φ x v ∂volume := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := fun x ↦ g x * fderiv ℝ φ x v) (s := U) (fun x hx ↦ by
        rw [(hz x hx).2, mul_zero])]
    exact integral_congr_ae ((ae_restrict_mem hU.measurableSet).mono
      fun x hx ↦ congrArg (· * fderiv ℝ φ x v) (heq hx))
  have hgφ : ∫ x, lineDeriv ℝ g x v * φ x ∂volume =
      ∫ x in U, fderiv ℝ f x v * φ x ∂volume := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := fun x ↦ lineDeriv ℝ g x v * φ x) (s := U) (fun x hx ↦ by
        rw [(hz x hx).1, mul_zero])]
    exact integral_congr_ae (hline₀.mono fun x hx ↦ congrArg (· * φ x) hx)
  have hibp := hg.integral_lineDeriv_mul_eq (μ := volume) hφlip hφcomp v
  simp_rw [(hφdiff _).lineDeriv_eq_fderiv, map_neg, neg_mul, mul_comm _ (g _)] at hibp
  rw [hgφ, integral_neg] at hibp
  rw [hfφ, hibp, neg_neg]

end AnomalousScaling
