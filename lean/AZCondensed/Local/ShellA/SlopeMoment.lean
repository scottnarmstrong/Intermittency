module

public import AZCondensed.Frozen.Defs.blockLength
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Homogenization.Ambient.Euclidean
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Slope moments for the local comparison -/

public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace AZCondensed.Local

/-- Lemma 7.1 (slope moment). The auxiliary slope has uniformly bounded moment at order 32t. -/
theorem slope_moment_le (A B : ℝ) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] {d : ℕ} (C₀ γ p t : ℝ),
      256 ≤ C₀ → 0 < γ → γ ≤ C₀⁻¹ → 2 ≤ p →
      p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ → 1 ≤ t → t ≤ A * p →
      ∀ (η : Ω → Vec d) (ξ : Vec d), AEMeasurable η μ → Book.Ch02.vecNorm ξ = 1 →
      (∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm (η ω - ξ)) ^ (32 * t) ∂μ) ^
        (1 / (32 * t)) ≤ ENNReal.ofReal (B * Real.sqrt (t * γ * blockLength γ)) →
      (∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm (η ω)) ^ (32 * t) ∂μ) ^
        (1 / (32 * t)) ≤ ENNReal.ofReal C := by
  refine ⟨1 + B * Real.sqrt A, by positivity, ?_⟩
  intro Ω _ μ _ d C₀ γ p t hC₀ hγ _ hp hrange ht htA η ξ hη hξ hmoment
  have hh : 0 ≤ (blockLength γ : ℝ) := by
    exact_mod_cast Int.ceil_nonneg (show 0 ≤ (3 / 4 : ℝ) * |Real.logb 3 γ| by positivity)
  have hc : C₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hpt : p * γ * blockLength γ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show p ≤ p ^ 2 by nlinarith only [hp])
      (show 0 ≤ γ * blockLength γ by positivity)
    linarith only [h, hrange, hc]
  have hs : t * γ * blockLength γ ≤ A := by
    calc
      _ ≤ A * (p * γ * blockLength γ) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right htA
          (show 0 ≤ γ * blockLength γ by positivity)
      _ ≤ A := by simpa using mul_le_mul_of_nonneg_left hpt (zero_le_one.trans hA)
  let F : Ω → HilbertVec d := fun ω ↦ HilbertVec.ofVec (η ω)
  let e : HilbertVec d := HilbertVec.ofVec ξ
  have hF : AEStronglyMeasurable F μ :=
    ((HilbertVec.ofVecL d).continuous.measurable.comp_aemeasurable hη).aestronglyMeasurable
  have hnorm (x : Vec d) : Book.Ch02.vecNorm x = ‖HilbertVec.ofVec x‖ :=
    by rw [← euclideanNorm_eq_norm_ofVec, euclideanNorm,
      ← Book.Ch02.vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (Book.Ch02.vecNorm_nonneg x)]
  have hFsub : AEStronglyMeasurable (F - fun _ ↦ e) μ := hF.sub aestronglyMeasurable_const
  have hp32 : 1 ≤ 32 * t := by linarith
  have hrepr (f : Ω → HilbertVec d) (hf : AEStronglyMeasurable f μ) :
      eLpNorm f (ENNReal.ofReal (32 * t)) μ =
        (∫⁻ ω, ENNReal.ofReal ‖f ω‖ ^ (32 * t) ∂μ) ^ (1 / (32 * t)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; positivity) ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ofReal_norm]
  have hsub : eLpNorm (F - fun _ ↦ e) (ENNReal.ofReal (32 * t)) μ ≤
      ENNReal.ofReal (B * Real.sqrt (t * γ * blockLength γ)) := by
    rw [hrepr _ hFsub]
    simpa only [Pi.sub_apply, F, e, hnorm, ← HilbertVec.ofVecL_apply,
      map_sub] using hmoment
  have hp32' : 1 ≤ ENNReal.ofReal (32 * t) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp32
  have hadd := eLpNorm_add_le (μ := μ) (f := F - fun _ ↦ e) (g := fun _ ↦ e) hp32'
  have he : eLpNorm (fun _ : Ω ↦ e) (ENNReal.ofReal (32 * t)) μ = 1 := by
    rw [hrepr _ aestronglyMeasurable_const, lintegral_const, measure_univ, mul_one,
      ← hnorm ξ, hξ, ENNReal.ofReal_one, ENNReal.one_rpow, ENNReal.one_rpow]
  have hsum : (F - (fun _ ↦ e)) + (fun _ ↦ e) = F := sub_add_cancel _ _
  rw [hsum, he] at hadd
  simp only [hnorm]
  change (∫⁻ ω, ENNReal.ofReal ‖F ω‖ ^ (32 * t) ∂μ) ^ (1 / (32 * t)) ≤ _
  rw [← hrepr F hF]
  calc
    _ ≤ ENNReal.ofReal (B * Real.sqrt (t * γ * blockLength γ)) + 1 :=
      hadd.trans (add_le_add hsub le_rfl)
    _ ≤ ENNReal.ofReal (1 + B * Real.sqrt A) := by
      rw [add_comm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
      exact ENNReal.ofReal_le_ofReal (add_le_add (le_refl 1)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) hB))

end AZCondensed.Local
