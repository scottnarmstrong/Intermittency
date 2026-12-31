module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Fourier Sobolev bound for uniform derivatives

The weighted Fourier (L^2) norm controls every derivative through order (m)
when the Sobolev order exceeds (m+d/2).
-/

public section

open MeasureTheory
open scoped FourierTransform

namespace QuenchedIntermittency.Gaussian

private theorem norm_pow_le_fourierWeight {V : Type*} [NormedAddCommGroup V] (v : V) {k m : ℕ} (hk : k ≤ m) :
    ‖v‖ ^ k ≤ (1 + ‖v‖ ^ 2) ^ ((m : ℝ) / 2) := by
  let a := 1 + ‖v‖ ^ 2
  have ha : 1 ≤ a := by dsimp [a]; linarith [sq_nonneg ‖v‖]
  have hroot : ‖v‖ ≤ a ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by dsimp [a]; linarith)
  calc
    ‖v‖ ^ k ≤ (a ^ (1 / 2 : ℝ)) ^ k := by gcongr
    _ = a ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_mul_natCast (zero_le_one.trans ha), one_div_mul_eq_div]
    _ ≤ a ^ ((m : ℝ) / 2) := by
      exact Real.rpow_le_rpow_of_exponent_le ha (div_le_div_of_nonneg_right
        (show (k : ℝ) ≤ m by exact_mod_cast hk) (by norm_num : (0 : ℝ) ≤ 2))

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The uniform derivatives of an integrable continuous field are bounded by its
weighted Fourier energy when (s > m + dim(V)/2). -/
theorem fourierSobolev_iteratedFDeriv_bound (m : ℕ) (s : ℝ)
    (hs : (Module.finrank ℝ V : ℝ) < 2 * (s - m)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : V → F), Continuous f → Integrable f →
      MemLp (fun v ↦ (1 + ‖v‖ ^ 2) ^ (s / 2) * ‖𝓕 f v‖) 2 →
      ∀ k : ℕ, k ≤ m → ∀ x : V,
        ‖iteratedFDeriv ℝ k f x‖ ≤ C *
          (∫ v, ((1 + ‖v‖ ^ 2) ^ (s / 2) * ‖𝓕 f v‖) ^ 2) ^ (1 / 2 : ℝ) := by
  let p : V → ℝ := fun v ↦ (1 + ‖v‖ ^ 2) ^ ((m - s) / 2)
  have hp0 (v : V) : 0 ≤ p v := by dsimp [p]; positivity
  have hpmeas : AEStronglyMeasurable p volume :=
    ((show Continuous (fun v : V ↦ 1 + ‖v‖ ^ 2) by fun_prop).rpow_const
      (fun _ ↦ Or.inl (by positivity))).aestronglyMeasurable
  have hp : MemLp p 2 := (memLp_two_iff_integrable_sq hpmeas).2 (by
    convert integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure V)) hs using 1
    ext v
    dsimp [p]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    ring_nf)
  let B : ℝ := 2 * Real.pi
  have hB : 0 < B := by dsimp [B]; positivity
  let C := (max 1 B) ^ m * ((∫ v, p v ^ 2) ^ (1 / 2 : ℝ) + 1)
  have hP : 0 ≤ (∫ v, p v ^ 2) ^ (1 / 2 : ℝ) := by positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro f hfc hfi hf
  let q : V → ℝ := fun v ↦ (1 + ‖v‖ ^ 2) ^ (s / 2) * ‖𝓕 f v‖
  have hq : MemLp q 2 := hf
  have hq0 (v : V) : 0 ≤ q v := by dsimp [q]; positivity
  have hpq : Integrable (fun v ↦ p v * q v) := hp.integrable_mul hq
  have hdom (k : ℕ) (hk : k ≤ m) (v : V) : ‖v‖ ^ k * ‖𝓕 f v‖ ≤ p v * q v := by
    calc
      _ ≤ (1 + ‖v‖ ^ 2) ^ ((m : ℝ) / 2) * ‖𝓕 f v‖ :=
        mul_le_mul_of_nonneg_right (norm_pow_le_fourierWeight v hk) (norm_nonneg _)
      _ = p v * q v := by
        dsimp [p, q]
        rw [← mul_assoc, ← Real.rpow_add (by positivity)]
        congr 2
        ring
  have hFc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hfi
  have hm (k : ℕ) (hk : k ≤ m) : Integrable (fun v ↦ ‖v‖ ^ k * ‖𝓕 f v‖) :=
    hpq.mono' ((show Continuous (fun v : V ↦ ‖v‖ ^ k * ‖𝓕 f v‖) by fun_prop).aestronglyMeasurable) (Filter.Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hdom k hk v)
  have hF : Integrable (𝓕 f) := (integrable_norm_iff hFc.aestronglyMeasurable).1 (by simpa using hm 0 (Nat.zero_le m))
  have hInv : 𝓕⁻ (𝓕 f) = f := hfc.fourierInv_fourier_eq hfi hF
  let L : V →L[ℝ] V →L[ℝ] ℝ := -(innerSL ℝ)
  have hL : ‖L‖ ≤ 1 := by
    simpa only [L, ContinuousLinearMap.opNorm_neg] using (norm_innerSL_le ℝ (E := V))
  have hFourierInv : VectorFourier.fourierIntegral 𝐞 volume L.toLinearMap₁₂ (𝓕 f) = f := by
    exact (show 𝓕⁻ (𝓕 f) = f from hInv)
  intro k hk x
  have hderiv := VectorFourier.iteratedFDeriv_fourierIntegral L
    (N := (m : ℕ∞)) (fun k hk ↦ hm k (by exact_mod_cast hk))
    hF.aestronglyMeasurable (n := k) (by exact_mod_cast hk)
  rw [hFourierInv] at hderiv
  rw [hderiv]
  have hpoly (v : V) :
      ‖VectorFourier.fourierPowSMulRight L (𝓕 f) v k‖ ≤ B ^ k * (p v * q v) := by
    calc
      _ ≤ (2 * Real.pi * ‖L‖) ^ k * ‖v‖ ^ k * ‖𝓕 f v‖ :=
        VectorFourier.norm_fourierPowSMulRight_le L _ v k
      _ ≤ B ^ k * (p v * q v) := by
        rw [mul_assoc]
        exact mul_le_mul
          (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hL hB.le).trans_eq
            (mul_one B)) _) (hdom k hk v) (by positivity) (by positivity)
  have hCauchy := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hp0) (Filter.Eventually.of_forall hq0)
    (show MemLp p (ENNReal.ofReal 2) from by simpa using hp)
    (show MemLp q (ENNReal.ofReal 2) from by simpa using hq)
  simp only [Real.rpow_two] at hCauchy
  calc
    _ ≤ ∫ v, ‖VectorFourier.fourierPowSMulRight L (𝓕 f) v k‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    _ ≤ ∫ v, B ^ k * (p v * q v) :=
      integral_mono (VectorFourier.integrable_fourierPowSMulRight L (hm k hk)
        hF.aestronglyMeasurable).norm (hpq.const_mul _) hpoly
    _ ≤ C * (∫ v, q v ^ 2) ^ (1 / 2 : ℝ) := by
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hCauchy (by positivity)).trans ?_
      rw [← mul_assoc]
      gcongr
      dsimp [C]
      gcongr
      · exact (pow_le_pow_left₀ hB.le (le_max_right 1 B) _).trans
          (pow_le_pow_right₀ (le_max_left 1 B) hk)
      · linarith

end QuenchedIntermittency.Gaussian

end
