module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Decay of the Fourier transform of a test function

The Fourier transform of a smooth compactly supported function is a Schwartz function, so
`‖ξ‖^n (1+‖ξ‖²)^{r/2} 𝓕κ(ξ)` lies in `L²` for all `n` and every real `r`.
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform
open scoped SchwartzMap

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Schwartz decay of `𝓕κ` for `κ` smooth with compact support. -/
theorem sgmol_fourier_decay {κ : E → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hc : HasCompactSupport κ)
    (N : ℕ) : ∃ C : ℝ, ∀ ξ : E, (1 + ‖ξ‖) ^ N * ‖𝓕 (fun x ↦ (κ x : ℂ)) ξ‖ ≤ C := by
  let S : 𝓢(E, ℂ) := (hc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hκ)
  refine ⟨2 ^ N * (Finset.Iic (N, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) (𝓕 S), fun ξ ↦ ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) le_rfl le_rfl (𝓕 S) ξ
  have e : (⇑(𝓕 S : 𝓢(E, ℂ)) : E → ℂ) = 𝓕 (fun x : E ↦ (κ x : ℂ)) := SchwartzMap.fourier_coe S
  simpa [norm_iteratedFDeriv_zero, e] using h

private theorem sgmol_weight_le (t r : ℝ) (ht : 0 ≤ t) :
    (1 + t ^ 2) ^ (r / 2) ≤ (1 + t) ^ ⌈|r|⌉₊ := by
  have h1 : (1 + t ^ 2) ^ (r / 2) ≤ (1 + t ^ 2) ^ (|r| / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith [le_abs_self r])
  have h2 : (1 + t ^ 2) ^ (|r| / 2) ≤ ((1 + t) ^ 2) ^ (|r| / 2) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
  have h3 : ((1 + t) ^ 2) ^ (|r| / 2) = (1 + t) ^ |r| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
    ring_nf
  have h4 : (1 + t) ^ |r| ≤ (1 + t) ^ (⌈|r|⌉₊ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h4
  exact h1.trans (h2.trans (h3.le.trans h4))

/-- `‖ξ‖^n (1+‖ξ‖²)^{r/2} 𝓕κ(ξ) ∈ L²`. -/
theorem sgmol_memLp_fourier {κ : E → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hc : HasCompactSupport κ)
    (n : ℕ) (r : ℝ) :
    MemLp (fun ξ : E ↦ ((‖ξ‖ ^ n * (1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) *
      𝓕 (fun x ↦ (κ x : ℂ)) ξ) 2 volume := by
  have hcont : Continuous (𝓕 (fun x : E ↦ (κ x : ℂ))) := by
    rw [show (𝓕 (fun x : E ↦ (κ x : ℂ))) = _ from rfl]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      ((hκ.continuous.integrable_of_hasCompactSupport hc).ofReal)
  obtain ⟨C, hC⟩ := sgmol_fourier_decay hκ hc (n + ⌈|r|⌉₊ + (d + 1))
  have hg : MemLp (fun ξ : E ↦ |C| * (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ))) 2 volume := by
    have hm : Measurable fun ξ : E ↦ |C| * (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ)) := by fun_prop
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    have := (integrable_one_add_norm (μ := (volume : Measure E))
      (r := ((2 * (d + 1) : ℕ) : ℝ)) (by rw [finrank_euclideanSpace, Fintype.card_fin]; exact_mod_cast (by omega : d < 2 * (d + 1)))).const_mul (|C| ^ 2)
    refine this.congr (.of_forall fun ξ ↦ ?_)
    simp only [mul_pow]
    rw [← Real.rpow_natCast ((1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ))) 2, ← Real.rpow_mul (by positivity)]
    congr 2
    push_cast
    ring
  have hwc : Continuous fun ξ : E ↦ ‖ξ‖ ^ n * (1 + ‖ξ‖ ^ 2) ^ (r / 2) :=
    (continuous_norm.pow n).mul (Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity))
  refine hg.mono' ((Complex.continuous_ofReal.comp hwc).mul hcont).aestronglyMeasurable
    (.of_forall fun ξ ↦ ?_)
  have hpos : 0 < (1 + ‖ξ‖) ^ (d + 1) := by positivity
  have hw : ‖ξ‖ ^ n * (1 + ‖ξ‖ ^ 2) ^ (r / 2) ≤ (1 + ‖ξ‖) ^ (n + ⌈|r|⌉₊) := by
    calc _ ≤ (1 + ‖ξ‖) ^ n * (1 + ‖ξ‖) ^ ⌈|r|⌉₊ :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _)
            (sgmol_weight_le _ _ (norm_nonneg _)) (by positivity) (by positivity)
      _ = _ := (pow_add _ _ _).symm
  have h1 : ‖((‖ξ‖ ^ n * (1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) * 𝓕 (fun x ↦ (κ x : ℂ)) ξ‖ ≤
      (1 + ‖ξ‖) ^ (n + ⌈|r|⌉₊) * ‖𝓕 (fun x ↦ (κ x : ℂ)) ξ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  refine h1.trans ?_
  have h2 := hC ξ
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv]
  rw [le_div_iff₀ hpos]
  calc _ = (1 + ‖ξ‖) ^ (n + ⌈|r|⌉₊ + (d + 1)) * ‖𝓕 (fun x ↦ (κ x : ℂ)) ξ‖ := by ring
    _ ≤ C := h2
    _ ≤ |C| := le_abs_self C
    _ = _ := by ring

end IntermittentField
