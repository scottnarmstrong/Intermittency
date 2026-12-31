module

public import IntermittentField.Signed.Lift.FourierMul
public import MatrixChaos.Frozen.Defs.sobolevNormSq

/-!
# The test norm `sobolevNormSq` as a sum of weighted Fourier integrals

`sobolevNormSq s Φ = ∑ᵢⱼ ∫ (1+4π²|ξ|²)^s |𝓕Φᵢⱼ|²`, with the weights as `ℝ≥0∞`-valued functions.
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform MatrixChaos
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

/-- The Fourier weight `1 + 4π²|ξ|²`. -/
noncomputable abbrev sglift_w (ξ : E) : ℝ := 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2

/-- The weight `w` is positive. -/
theorem sglift_w_pos (ξ : E) : 0 < sglift_w ξ := by unfold sglift_w; positivity

/-- The weight `(1+4π²|ξ|²)^r` in `ℝ≥0∞`. -/
noncomputable abbrev sglift_W (r : ℝ) (ξ : E) : ℝ≥0∞ := ENNReal.ofReal (sglift_w ξ ^ r)

/-- The Fourier transform of a test function is continuous. -/
theorem sglift_fourier_cont (φ : TF d) : Continuous (𝓕 (fun x : E => (φ x : ℂ))) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
    (sglift_integrable φ)

/-- The weight `W r` is continuous. -/
theorem sglift_W_cont (r : ℝ) : Continuous (sglift_W r : E → ℝ≥0∞) := by
  refine ENNReal.continuous_ofReal.comp (Continuous.rpow_const ?_ fun ξ => Or.inl (sglift_w_pos ξ).ne')
  unfold sglift_w; fun_prop

/-- The `H^s` test norm of a matrix test function, as a sum of weighted Fourier integrals. -/
theorem sglift_normSq_eq (s : ℝ) (Φ : Fin d → Fin d → TF d) :
    sobolevNormSq s Φ = ∑ i, ∑ j, ∫⁻ ξ, sglift_W s ξ * ‖𝓕 (fun x : E => (Φ i j x : ℂ)) ξ‖ₑ ^ 2 := by
  have hm : ∀ i j, Measurable fun ξ : E => sglift_W s ξ * ‖𝓕 (fun x : E => (Φ i j x : ℂ)) ξ‖ₑ ^ 2 :=
    fun i j => ((sglift_W_cont _).measurable.mul ((sglift_fourier_cont _).enorm.measurable.pow_const 2))
  unfold sobolevNormSq
  simp only [Finset.mul_sum]
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => hm i j]
  exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ fun j _ => hm i j

end IntermittentField
