module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import IntermittentField.Signed.Dual.Fourier
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Plancherel for cosine transforms (`sections/10-second.tex:134`)

For even `g, h ∈ L¹ ∩ L²(ℝ^d)` the transforms `G(z) = (2π)^{-d} ∫ cos(p·z) g(p) dp`, `H` lie in
`L²` and `∫ G H = (2π)^{-d} ∫ g h`.
-/

public section

open MeasureTheory FourierTransform Real
open scoped ENNReal InnerProductSpace

namespace IntermittentField

variable {d : ℕ}

/-- The dilation `x ↦ g(2πx)` on the Euclidean space has the cosine transform of `g` as its
Fourier transform. -/
private theorem scwit_dilate {g : (Fin d → ℝ) → ℝ} (hg : Integrable g) (hg2 : MemLp g 2)
    (heven : ∀ p, g (-p) = g p) :
    let c : ℝ := ((2 * π) ^ d)⁻¹
    let f : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (g ((2 * π) • x.ofLp) : ℂ)
    Integrable f ∧ MemLp f 2 ∧
      ∀ ξ, 𝓕 f ξ = ((c * ∫ p, cos (p ⬝ᵥ ξ.ofLp) * g p : ℝ) : ℂ) := by
  intro c f
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have mp := PiLp.volume_preserving_ofLp (Fin d)
  have hi : Integrable fun v : Fin d → ℝ ↦ g ((2 * π) • v) := hg.comp_smul h2π
  have hsq : Integrable fun v : Fin d → ℝ ↦ g ((2 * π) • v) ^ 2 := hg2.integrable_sq.comp_smul h2π
  have hm2 : MemLp (fun v : Fin d → ℝ ↦ g ((2 * π) • v)) 2 :=
    (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).2 hsq
  refine ⟨(mp.integrable_comp_of_integrable hi).ofReal, (hm2.comp_measurePreserving mp).ofReal,
    fun ξ ↦ ?_⟩
  set z := ξ.ofLp with hz
  have e1 : 𝓕 f ξ = ∫ v : Fin d → ℝ,
      Complex.exp (((-((2 * π) • v ⬝ᵥ z) : ℝ) : ℂ) * Complex.I) * (g ((2 * π) • v) : ℂ) := by
    rw [fourier_eq', ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    have hin : inner ℝ (WithLp.toLp 2 v) ξ = v ⬝ᵥ z := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [hz, mul_comm]
    simp only [f, hin, smul_dotProduct, smul_eq_mul]
    push_cast
    ring_nf
  have e2 : 𝓕 f ξ = (c : ℂ) * ∫ p : Fin d → ℝ,
      Complex.exp (((-(p ⬝ᵥ z) : ℝ) : ℂ) * Complex.I) * (g p : ℂ) := by
    rw [e1, Measure.integral_comp_smul volume (fun p : Fin d → ℝ ↦
      Complex.exp (((-(p ⬝ᵥ z) : ℝ) : ℂ) * Complex.I) * (g p : ℂ)) (2 * π),
      Module.finrank_fin_fun, abs_of_pos (by positivity), Complex.real_smul]
  have hcont : Continuous fun p : Fin d → ℝ ↦ p ⬝ᵥ z :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const
  have hc : Integrable fun p ↦ cos (p ⬝ᵥ z) * g p :=
    hg.bdd_mul (c := 1) (continuous_cos.comp hcont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ abs_cos_le_one _)
  have hs : Integrable fun p ↦ sin (p ⬝ᵥ z) * g p :=
    hg.bdd_mul (c := 1) (continuous_sin.comp hcont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ abs_sin_le_one _)
  have hs0 : ∫ p, sin (p ⬝ᵥ z) * g p = 0 := by
    have h := integral_neg_eq_self (fun p ↦ sin (p ⬝ᵥ z) * g p) (volume : Measure (Fin d → ℝ))
    simp only [neg_dotProduct, sin_neg, heven, neg_mul, integral_neg] at h
    linarith
  have e3 : (fun p : Fin d → ℝ ↦ Complex.exp (((-(p ⬝ᵥ z) : ℝ) : ℂ) * Complex.I) * (g p : ℂ)) =
      fun p ↦ ((cos (p ⬝ᵥ z) * g p : ℝ) : ℂ) - ((sin (p ⬝ᵥ z) * g p : ℝ) : ℂ) * Complex.I := by
    funext p
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]
    push_cast
    ring
  rw [e2, e3, integral_sub hc.ofReal (hs.ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal, hs0]
  push_cast
  ring

/-- Plancherel for the cosine transforms of two even functions of `L¹ ∩ L²`. -/
theorem scwit_plancherel {g h : (Fin d → ℝ) → ℝ} (hg : Integrable g) (hh : Integrable h)
    (hg2 : MemLp g 2) (hh2 : MemLp h 2) (heg : ∀ p, g (-p) = g p) (heh : ∀ p, h (-p) = h p) :
    let c : ℝ := ((2 * π) ^ d)⁻¹
    let G : (Fin d → ℝ) → ℝ := fun z ↦ c * ∫ p, cos (p ⬝ᵥ z) * g p
    let H : (Fin d → ℝ) → ℝ := fun z ↦ c * ∫ p, cos (p ⬝ᵥ z) * h p
    Integrable (fun z ↦ G z * H z) ∧ ∫ z, G z * H z = c * ∫ p, g p * h p := by
  intro c G H
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  obtain ⟨hf1, hf2, hfF⟩ := scwit_dilate hg hg2 heg
  obtain ⟨hk1, hk2, hkF⟩ := scwit_dilate hh hh2 heh
  set f : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (g ((2 * π) • x.ofLp) : ℂ) with hf
  set k : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (h ((2 * π) • x.ofLp) : ℂ) with hk
  set u := hf2.toLp f with hu
  set v := hk2.toLp k with hv
  have hGF : ((𝓕 u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun ξ ↦ (G ξ.ofLp : ℂ) :=
    (sgdual_lpFourier_ae hf1 hf2).trans (Filter.Eventually.of_forall hfF)
  have hHF : ((𝓕 v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun ξ ↦ (H ξ.ofLp : ℂ) :=
    (sgdual_lpFourier_ae hk1 hk2).trans (Filter.Eventually.of_forall hkF)
  have mem : ∀ {F : (Fin d → ℝ) → ℝ} (w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      (w : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] (fun ξ ↦ (F ξ.ofLp : ℂ)) → MemLp F 2 := by
    intro F w hw
    have h1 : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦ F ξ.ofLp) 2 :=
      ((Lp.memLp w).ae_eq hw).re
    exact h1.comp_measurePreserving (PiLp.volume_preserving_toLp (Fin d))
  refine ⟨(mem _ hGF).integrable_mul (mem _ hHF), ?_⟩
  have hinner := Lp.inner_fourier_eq u v
  rw [L2.inner_def, L2.inner_def] at hinner
  have e1 : ∫ ξ, inner ℂ ((𝓕 u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ)
      ((𝓕 v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ) =
      ((∫ z, G z * H z : ℝ) : ℂ) := by
    rw [← (PiLp.volume_preserving_ofLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding (fun z ↦ G z * H z),
      ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hGF, hHF] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal]
    exact (Complex.ofReal_mul _ _).symm.trans (congrArg _ (mul_comm _ _))
  have e2 : ∫ x, inner ℂ (u x) (v x) = ((c * ∫ p, g p * h p : ℝ) : ℂ) := by
    have h1 : ∫ x, inner ℂ (u x) (v x) = ∫ x : EuclideanSpace ℝ (Fin d),
        ((g ((2 * π) • x.ofLp) * h ((2 * π) • x.ofLp) : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp, hk2.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply]
      simp only [hf, hk, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
    rw [h1, integral_complex_ofReal, (PiLp.volume_preserving_ofLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
      (fun w ↦ g ((2 * π) • w) * h ((2 * π) • w)),
      Measure.integral_comp_smul volume (fun p : Fin d → ℝ ↦ g p * h p) (2 * π),
      Module.finrank_fin_fun, abs_of_pos (by positivity), smul_eq_mul]
  rw [e1, e2] at hinner
  exact_mod_cast hinner

end IntermittentField
