module

public import Homogenization.Ambient.Euclidean
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Integration of the Euclidean scalar product -/

public section

namespace SpontaneousStochasticity.Reversal

open Homogenization MeasureTheory
open scoped ENNReal

/-- The project scalar product is continuous on the pair of vector spaces. -/
theorem reversal_continuous_vecDot {d : ℕ} :
    Continuous (fun p : Vec d × Vec d => vecDot p.1 p.2) := by
  let e := HilbertVec.ofVecL d
  have h : Continuous fun p : Vec d × Vec d => inner ℝ (e p.1) (e p.2) :=
    (e.continuous.comp continuous_fst).inner (e.continuous.comp continuous_snd)
  simpa only [e, HilbertVec.ofVecL_apply, HilbertVec.inner_def, HilbertVec.toVec_ofVec] using h

/-- A Euclidean second moment is the (L^2) condition in the Hilbert carrier. -/
theorem reversal_memLp_ofEuclidean_square {d : ℕ} {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {f : S → Vec d} (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun x => euclideanNorm (f x) ^ (2 : ℕ)) μ) :
    MemLp (fun x => HilbertVec.ofVec (f x)) 2 μ := by
  let e := HilbertVec.ofVecL d
  have h : AEStronglyMeasurable (fun x => e (f x)) μ := e.continuous.comp_aestronglyMeasurable hf
  exact (memLp_two_iff_integrable_sq_norm h).2 (by
    simpa only [euclideanNorm_eq_norm_ofVec, e, HilbertVec.ofVecL_apply] using hi)

/-- Integration commutes with pairing against a fixed vector. -/
theorem reversal_integral_vecDot_right {d : ℕ} {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {f : S → Vec d} (hf : Integrable f μ) (x : Vec d) :
    (∫ y, vecDot x (f y) ∂μ) = vecDot x (∫ y, f y ∂μ) := by
  let e := HilbertVec.ofVecL d
  let ℓ := (innerSL ℝ (e x)).comp e
  have h (y : Vec d) : ℓ y = vecDot x y := by
    simp only [ℓ, e, ContinuousLinearMap.comp_apply, HilbertVec.ofVecL_apply, innerSL_apply_apply,
      HilbertVec.inner_def, HilbertVec.toVec_ofVec]
  simpa only [Function.comp_def, h] using ℓ.integral_comp_comm hf

/-- Cauchy–Schwarz for the integral of the Euclidean scalar product,
including absolute integrability. -/
theorem reversal_integrable_vecDot {d : ℕ} {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {f g : S → Vec d}
    (hf : MemLp (fun x => HilbertVec.ofVec (f x)) 2 μ)
    (hg : MemLp (fun x => HilbertVec.ofVec (g x)) 2 μ) :
    Integrable (fun x => vecDot (f x) (g x)) μ ∧
      |∫ x, vecDot (f x) (g x) ∂μ| ≤
        (eLpNorm (fun x => HilbertVec.ofVec (f x)) 2 μ).toReal *
        (eLpNorm (fun x => HilbertVec.ofVec (g x)) 2 μ).toReal := by
  let F := hf.toLp _
  let G := hg.toLp _
  have hFG : (fun x => inner ℝ (F x) (G x)) =ᵐ[μ] fun x => vecDot (f x) (g x) := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hFx hGx
    simp only [F, G] at *
    rw [hFx, hGx, HilbertVec.inner_def, HilbertVec.toVec_ofVec, HilbertVec.toVec_ofVec]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) F G).congr hFG, ?_⟩
  rw [← integral_congr_ae hFG, ← L2.inner_def]
  have hF := eLpNorm_congr_ae (p := 2) hf.coeFn_toLp
  have hG := eLpNorm_congr_ae (p := 2) hg.coeFn_toLp
  simpa only [F, G, Lp.norm_def, hF, hG] using abs_real_inner_le_norm F G

end SpontaneousStochasticity.Reversal
