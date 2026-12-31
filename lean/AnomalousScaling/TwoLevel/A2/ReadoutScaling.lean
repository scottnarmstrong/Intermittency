module

public import AnomalousScaling.TwoLevel.A2.ChildPointwise
import AnomalousScaling.Prelim.RegAB.Size
import Algsuperdiff.Section5.Support.VecGauge

/-!
# Scaling the output estimates

The normalized size and the extended-real gradient norm are homogeneous,
including the zero-direction case.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_const_mul)
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- The normalized size depends only on the solution and forcing classes. -/
theorem twoLevel_normalizedSize_congr (σ : ℤ → ℝ) (Cδ : ℝ) (l : ℤ) {U : Set (Vec d)}
    {u v : Vec d → ℝ} {g f : Vec d → Vec d}
    (hu : u =ᵐ[volume.restrict U] v) (hg : g =ᵐ[volume.restrict U] f) :
    normalizedSize σ Cδ l U u g = normalizedSize σ Cδ l U v f := by
  rw [normalizedSize, normalizedSize, twoLevel_cubeOscillation_congr _ hu, AnomalousScaling.TwoLevel.twoLevel_sizeDelta_congr_ae _ _ hg]

/-- Oscillation scales with the absolute value of a scalar multiplier. -/
theorem twoLevel_cubeOscillation_smul (t : ℝ) (U : Set (Vec d)) (l : ℤ) (f : Vec d → ℝ) :
    ENNReal.ofReal (cubeOscillation U l (fun x ↦ t * f x)) =
      ENNReal.ofReal |t| * ENNReal.ofReal (cubeOscillation U l f) := by
  have ha : volumeAverage U (fun x ↦ t * f x) = t * volumeAverage U f := by
    simp only [volumeAverage, integral_const_mul]
    ring
  simp only [cubeOscillation, ha, ← mul_sub, normalizedL2On_const_mul, mul_left_comm,
    ENNReal.ofReal_mul (abs_nonneg t)]

/-- Scaling the gradient representative on a set scales its extended-real
normalized norm by the absolute value of the scalar. -/
theorem twoLevel_gradient_readout_smul {U : Set (Vec d)} (t : ℝ) {G H : Vec d → Vec d}
    (h : G =ᵐ[volume.restrict U] fun x ↦ t • H x) :
    ((volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (vecNorm (G x) ^ 2)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal |t| *
        ((volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (vecNorm (H x) ^ 2)) ^ (1 / 2 : ℝ) := by
  have he : (∫⁻ x in U, ENNReal.ofReal (vecNorm (G x) ^ 2)) =
      ∫⁻ x in U, ENNReal.ofReal (|t| ^ 2) * ENNReal.ofReal (vecNorm (H x) ^ 2) := by
    apply lintegral_congr_ae
    filter_upwards [h] with x hx
    rw [hx, Algsuperdiff.Section5.Support.vecNorm_smul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (abs_nonneg _)]

end AnomalousScaling.TwoLevel
