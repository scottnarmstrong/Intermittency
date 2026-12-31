module

public import IntermittentField.Signed.Dual.Fourier
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.testMatrix
import MatrixChaos.Common.Sobolev.Basic.Test
import MatrixChaos.Frozen.sobolevNegNorm_sq_eq_lintegral

/-!
# Comparison of SS's `H^{-s}` bound with MatrixChaos's dual norm

SS's `HasSobolevNormLE (-s)` uses the Bessel weight `(1+|ξ|²)^{-s}`; MatrixChaos's `sobolevNegNorm`
uses `(1+4π²|ξ|²)^{-s}`. The weights compare as
`(1+4π²|ξ|²)^{-s} ≤ (1+|ξ|²)^{-s} ≤ (2π)^{2s} (1+4π²|ξ|²)^{-s}` for `s ≥ 0`.
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform SpontaneousStochasticity MatrixChaos
open scoped ENNReal

variable {d : ℕ}

/-- A function with `HasSobolevNormLE` (any order) lies in `L²`. -/
theorem sgdual_memLp_of_hasSobolevNormLE {s C : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasSobolevNormLE s (fun y : Homogenization.Vec d => f (WithLp.toLp 2 y)) C) :
    MemLp f 2 := by
  obtain ⟨u, v, hu, -⟩ := h
  have h1 : MemLp (fun x : EuclideanSpace ℝ (Fin d) => ((f x : ℝ) : ℂ)) 2 :=
    (Lp.memLp u).ae_eq (by filter_upwards [hu] with x hx using hx)
  simpa using h1.re

/-- Bessel weight against the `MatrixChaos` weight, order `-s`. -/
theorem sgdual_weight_neg_le {s : ℝ} (hs : 0 ≤ s) (ξ : EuclideanSpace ℝ (Fin d)) :
    (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s) ≤ (1 + ‖ξ‖ ^ 2) ^ (-s) := by
  have h : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖ξ‖)]) (by linarith)

/-- The other weight comparison, order `-s`. -/
theorem sgdual_weight_neg_ge {s : ℝ} (hs : 0 ≤ s) (ξ : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ ((2 * Real.pi) ^ s) ^ 2 * (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s) := by
  have hA : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hB : 0 < 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
  have h4 : 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 ≤ (2 * Real.pi * (2 * Real.pi)) * (1 + ‖ξ‖ ^ 2) := by
    nlinarith [Real.two_le_pi, sq_nonneg ‖ξ‖]
  have h1 := Real.rpow_le_rpow hB.le h4 hs
  rw [Real.mul_rpow (by positivity) hA.le] at h1
  have hc : ((2 * Real.pi) ^ s) ^ 2 = (2 * Real.pi * (2 * Real.pi)) ^ s := by
    rw [sq, ← Real.mul_rpow (by positivity) (by positivity)]
  rw [Real.rpow_neg hA.le, Real.rpow_neg hB.le, hc, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  linarith

/-- Measurability of the weighted Fourier integrand of an integrable real function. -/
theorem sgdual_measurable_term {f : EuclideanSpace ℝ (Fin d) → ℝ} (h : Integrable f) (r : ℝ) :
    Measurable fun ξ : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ r) *
      ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((f x : ℝ) : ℂ)) ξ‖ₑ ^ 2 := by
  have hc : Continuous (𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((f x : ℝ) : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h.ofReal
  have hw : Continuous fun ξ : EuclideanSpace ℝ (Fin d) => (1 + ‖ξ‖ ^ 2) ^ r :=
    Continuous.rpow_const (by fun_prop) fun ξ => Or.inl (by positivity)
  exact hw.measurable.ennreal_ofReal.mul (hc.enorm.measurable.pow_const 2)

/-- From `a² ≤ X` to `a ≤ √X` in `ℝ≥0∞`. -/
theorem sgdual_sqrt_le {a : ℝ≥0∞} {X : ℝ} (hX : 0 ≤ X) (h : a ^ 2 ≤ ENNReal.ofReal X) :
    a ≤ ENNReal.ofReal (Real.sqrt X) := by
  rw [← ENNReal.pow_le_pow_left_iff (two_ne_zero), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt hX]
  exact h

/-- If every entry of the matrix field `F` is integrable with `HasSobolevNormLE (-s) _ (C i j)`
(`0 ≤ s`), the dual norm of `F` is at most `K (∑ C²)^{1/2}`; one can take `K = 1`. -/
theorem sgdual_le_of_hasSobolevNormLE (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ K : ℝ, 0 < K ∧ ∀ (F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (C : Fin d → Fin d → ℝ), (∀ i j, Integrable (fun x ↦ F x i j)) →
      (∀ i j, HasSobolevNormLE (-s) (fun y : Homogenization.Vec d ↦ F (WithLp.toLp 2 y) i j)
        (C i j)) →
      sobolevNegNorm s (fun Φ ↦ funPairing (testMatrix Φ) F) ≤
        ENNReal.ofReal (K * Real.sqrt (∑ i, ∑ j, C i j ^ 2)) := by
  refine ⟨1, one_pos, fun F C h1 hC => ?_⟩
  have hmem i j : MemLp (fun x => F x i j) 2 := sgdual_memLp_of_hasSobolevNormLE (hC i j)
  have hiff i j := (sgdual_hasSobolevNormLE_iff (-s) (h1 i j) (hmem i j) (C i j)).mp (hC i j)
  rw [one_mul]
  refine sgdual_sqrt_le (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) ?_
  calc _ ≤ _ := sobolevNegNorm_funPairing_sq_le hs h1 hmem
    _ ≤ ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ∑ i, ∑ j, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (-s)) *
        ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((F x i j : ℝ) : ℂ)) ξ‖ₑ ^ 2 := by
      refine lintegral_mono fun ξ => ?_
      simp only [← Finset.mul_sum]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (sgdual_weight_neg_le hs ξ)) le_rfl
    _ = ∑ i, ∑ j, ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (-s)) *
        ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((F x i j : ℝ) : ℂ)) ξ‖ₑ ^ 2 := by
      rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        sgdual_measurable_term (h1 i j) (-s)]
      exact Finset.sum_congr rfl fun i _ =>
        lintegral_finsetSum _ fun j _ => sgdual_measurable_term (h1 i j) (-s)
    _ ≤ ∑ i, ∑ j, ENNReal.ofReal (C i j) ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hiff i j).2
    _ = _ := by
      simp only [← ENNReal.ofReal_pow (hiff _ _).1,
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- Converse (`s > 0`): if the dual norm of an `L¹ ∩ L²` matrix field is at most `B`, each entry
satisfies `HasSobolevNormLE (-s) _ ((2π)^s B)`. -/
theorem sgdual_hasSobolevNormLE_of_le {s : ℝ} (hs : 0 < s)
    {F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (h1 : ∀ i j, Integrable (fun x ↦ F x i j))
    (h2 : ∀ i j, MemLp (fun x ↦ F x i j) 2) {B : ℝ} (hB : 0 ≤ B)
    (h : sobolevNegNorm s (fun Φ ↦ funPairing (testMatrix Φ) F) ≤ ENNReal.ofReal B) (i j : Fin d) :
    HasSobolevNormLE (-s) (fun y : Homogenization.Vec d ↦ F (WithLp.toLp 2 y) i j)
      ((2 * Real.pi) ^ s * B) := by
  have hK : 0 ≤ (2 * Real.pi) ^ s := by positivity
  rw [sgdual_hasSobolevNormLE_iff _ (h1 i j) (h2 i j)]
  refine ⟨mul_nonneg hK hB, ?_⟩
  have hN := sobolevNegNorm_sq_eq_lintegral hs h1 h2
  calc _ ≤ ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (((2 * Real.pi) ^ s) ^ 2) *
        (ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s)) * ∑ a, ∑ b,
          ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((F x a b : ℝ) : ℂ)) ξ‖ₑ ^ 2) := by
        refine lintegral_mono fun ξ => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (sgdual_weight_neg_ge hs.le ξ |>.trans_eq
          (by ring))) ?_
        exact (Finset.single_le_sum (f := fun b => ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) =>
          ((F x i b : ℝ) : ℂ)) ξ‖ₑ ^ 2) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun a => ∑ b, ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) =>
          ((F x a b : ℝ) : ℂ)) ξ‖ₑ ^ 2) (fun _ _ => zero_le) (Finset.mem_univ i))
    _ = ENNReal.ofReal (((2 * Real.pi) ^ s) ^ 2) * sobolevNegNorm s
          (fun Φ ↦ funPairing (testMatrix Φ) F) ^ 2 := by
        rw [hN, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (((2 * Real.pi) ^ s) ^ 2) * ENNReal.ofReal B ^ 2 := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_pow hB, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
          ENNReal.ofReal_pow (mul_nonneg hK hB)]

end IntermittentField
