module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import QuenchedIntermittency.Gaussian.Density.Sobolev

/-!
# Weighted Fourier transforms of Schwartz functions

A Schwartz field has a square-integrable Fourier transform with any Sobolev weight.
-/

public section

open MeasureTheory
open scoped FourierTransform SchwartzMap

namespace QuenchedIntermittency.Gaussian

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Weight the Fourier transform of a Schwartz function by the Sobolev multiplier of order `s`. -/
noncomputable def weightedFourier (s : ℝ) : 𝓢(V, F) →L[ℂ] 𝓢(V, F) :=
  (SchwartzMap.smulLeftCLM F (fun ξ : V ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))).comp
    (FourierTransform.fourierCLM ℂ 𝓢(V, F))

omit [CompleteSpace F] in
/-- The weighted Schwartz transform agrees pointwise with the weighted Fourier integral. -/
theorem weightedFourier_apply (s : ℝ) (f : 𝓢(V, F)) (ξ : V) :
    weightedFourier s f ξ = (1 + ‖ξ‖ ^ 2) ^ (s / 2) • 𝓕 (⇑f) ξ := by
  have hw : (fun ξ : V ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  rw [weightedFourier, ContinuousLinearMap.comp_apply, SchwartzMap.smulLeftCLM_apply_apply hw,
    FourierTransform.fourierCLM_apply, SchwartzMap.fourier_coe]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm

/-- The (L^2) norm of the weighted Fourier transform controls all uniform derivative
norms through order `m` when `s > m + dim(V)/2`. -/
theorem iteratedFDeriv_le_norm_weightedFourier (m : ℕ) (s : ℝ)
    (hs : (Module.finrank ℝ V : ℝ) < 2 * (s - m)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : 𝓢(V, F)) (k : ℕ), k ≤ m → ∀ x : V,
      ‖iteratedFDeriv ℝ k f x‖ ≤ C * ‖(weightedFourier s f).toLp 2 volume‖ := by
  obtain ⟨C, hC, hbound⟩ := fourierSobolev_iteratedFDeriv_bound (F := F) m s hs
  refine ⟨C, hC, fun f k hk x ↦ ?_⟩
  have hn (ξ : V) : ‖weightedFourier s f ξ‖ =
      (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖𝓕 (⇑f) ξ‖ := by
    rw [weightedFourier_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hm := (weightedFourier s f).memLp 2 volume |>.norm
  simp only [hn] at hm
  have h := hbound f f.continuous f.integrable hm k hk x
  rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num), ENNReal.toReal_ofNat, inv_eq_one_div]
  simpa only [hn, Real.rpow_two] using h

end QuenchedIntermittency.Gaussian

end
