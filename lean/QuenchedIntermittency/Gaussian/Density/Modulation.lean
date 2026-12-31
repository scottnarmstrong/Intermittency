module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Density from pointwise spans of Fourier symbols

The orthogonal complement of all modulations of a continuous family of symbols
is characterized by pointwise orthogonality to that family.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped FourierTransform SchwartzMap

namespace QuenchedIntermittency.Gaussian

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem memLp_fourierPhase {f : V → F} (hf : MemLp f 2) (y : V) :
    MemLp (fun ξ ↦ Real.fourierChar (-(inner ℝ ξ y)) • f ξ) 2 := by
  refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun ξ ↦ ?_)
  · exact (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
      |>.aestronglyMeasurable.smul hf.aestronglyMeasurable
  · rw [Circle.norm_smul]

/-- Multiplication by the Fourier phase associated with a translation by `y`. -/
noncomputable def fourierModulation {f : V → F} (hf : MemLp f 2) (y : V) :
    Lp F 2 (volume : Measure V) :=
  (memLp_fourierPhase hf y).toLp _

omit [CompleteSpace F] in
/-- The modulation agrees almost everywhere with multiplication by the character. -/
theorem fourierModulation_ae {f : V → F} (hf : MemLp f 2) (y : V) :
    fourierModulation hf y =ᵐ[volume] (fun ξ ↦ Real.fourierChar (-(inner ℝ ξ y)) • f ξ) :=
  (memLp_fourierPhase hf y).coeFn_toLp

private theorem ae_zero_of_fourier_zero {f : V → ℂ} (hf : Integrable f)
    (hzero : 𝓕 f = 0) : f =ᵐ[volume] 0 := by
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable locallyIntegrable_zero
  intro g hgc hgs
  let φ : 𝓢(V, ℂ) := (hgs.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hgc)
  let ψ : 𝓢(V, ℂ) := 𝓕⁻ φ
  have hψ : 𝓕 (⇑ψ) = ⇑φ := by
    rw [← SchwartzMap.fourier_coe]
    exact congrArg DFunLike.coe (FourierTransform.fourier_fourierInv_eq φ)
  have he := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := (volume : Measure V)) (ν := (volume : Measure V)) (L := innerₗ V)
    Real.continuous_fourierChar continuous_inner ψ.integrable hf
  have hflip : (innerₗ V).flip = innerₗ V := by
    ext x y
    exact real_inner_comm _ _
  rw [hflip] at he
  change (∫ x, (𝓕 (⇑ψ)) x • f x) = ∫ x, ψ x • (𝓕 f) x at he
  rw [hψ, hzero] at he
  have hφ (x : V) : φ x = (g x : ℂ) := rfl
  simpa only [hφ, Pi.zero_apply, smul_zero, integral_zero, Complex.real_smul, smul_eq_mul, mul_zero] using he

/-- A square-integrable symbol lies in the closed complex span of the modulations of a
family if it lies in the closed pointwise span at almost every frequency. -/
theorem mem_closure_span_fourierModulation {A : Type*} [TopologicalSpace A] [SeparableSpace A]
    {a : A → V → F} (ha : ∀ t, MemLp (a t) 2)
    (hac : ∀ ξ, Continuous (fun t ↦ a t ξ)) {b : V → F} (hb : MemLp b 2 (volume : Measure V))
    (hpoint : ∀ᵐ ξ ∂volume, ∀ w : F, (∀ t, inner ℂ w (a t ξ) = 0) → inner ℂ w (b ξ) = 0) :
    hb.toLp b ∈ (Submodule.span ℂ (range fun p : A × V ↦
      fourierModulation (ha p.1) p.2)).topologicalClosure := by
  let K := Submodule.span ℂ (range fun p : A × V ↦ fourierModulation (ha p.1) p.2)
  change hb.toLp b ∈ K.topologicalClosure
  rw [← K.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro w hw
  have hzero (t : A) : (fun ξ ↦ inner ℂ (w ξ) (a t ξ)) =ᵐ[volume] 0 := by
    apply ae_zero_of_fourier_zero
    · refine (L2.integrable_inner (𝕜 := ℂ) w ((ha t).toLp _)).congr ?_
      filter_upwards [(ha t).coeFn_toLp] with ξ hξ using congrArg (inner ℂ (w ξ)) hξ
    · funext y
      have hy : inner ℂ w (fourierModulation (ha t) y) = 0 :=
        (K.mem_orthogonal' w).mp hw _ (Submodule.subset_span ⟨(t, y), rfl⟩)
      change 𝓕 (fun ξ ↦ inner ℂ (w ξ) (a t ξ)) y = 0
      rw [← hy, L2.inner_def, Real.fourier_eq]
      refine integral_congr_ae ?_
      filter_upwards [fourierModulation_ae (ha t) y] with ξ hξ
      rw [hξ]
      change _ = inner ℂ (w ξ) ((Real.fourierChar (-(inner ℝ ξ y)) : ℂ) • a t ξ)
      rw [inner_smul_right]
      rfl
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense A
  have hDzero : ∀ᵐ ξ ∂volume, ∀ t ∈ D, inner ℂ (w ξ) (a t ξ) = 0 :=
    (ae_ball_iff hDc).2 fun t _ ↦ hzero t
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hDzero, hpoint, hb.coeFn_toLp] with ξ hξ hp hξb
  rw [hξb]
  apply hp
  have hc : Continuous (fun t ↦ inner ℂ (w ξ) (a t ξ)) :=
    continuous_const.inner (hac ξ)
  intro t
  exact closure_minimal hξ (isClosed_eq hc continuous_const) (hD t)

end QuenchedIntermittency.Gaussian

end
