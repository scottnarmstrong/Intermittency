module

public import SpontaneousStochasticity.Endpoint.KernelFourier
public import SpontaneousStochasticity.Endpoint.AnnularBound
import SpontaneousStochasticity.Endpoint.FourierConvolution
import SpontaneousStochasticity.Fractional.BesselNorm

/-! # The logarithmically weighted L² square sum of the dyadic pieces -/

public section

namespace SpontaneousStochasticity.Endpoint

open Function MeasureTheory FourierTransform
open scoped ENNReal Convolution

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

private theorem lintegral_fourier_sq (u : L²) :
    (∫⁻ ξ : E, ‖(𝓕 u) ξ‖ₑ ^ (2 : ℕ) ∂volume) = ENNReal.ofReal (‖u‖ ^ (2 : ℕ)) := by
  rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _),
    ← Lp.enorm_def, ← ofReal_norm, Lp.norm_fourier_eq, ← ENNReal.ofReal_pow (norm_nonneg _)]

theorem existsUnique_dyadicSmooth_fourier (u : L²) (n : ℕ) :
    ∃! w : L², (w : E → ℂ) =ᵐ[volume] dyadicSmooth n u ∧
      (𝓕 w : L²) =ᵐ[volume] fun x : E => dyadicMollifierSymbol n x * (𝓕 u) x := by
  obtain ⟨w, hw, hf⟩ := exists_convolutionLp_fourier_ae (dyadicMollifier_contDiff n)
    (hasCompactSupport_dyadicMollifier n) u
  exact ⟨w, ⟨hw, hf⟩, fun z hz => Lp.ext (hz.1.trans hw.symm)⟩

private theorem existsUnique_deriv_fourier (u : L²) (n : ℕ) (m : E) :
    ∃! w : L², (w : E → ℂ) =ᵐ[volume] (fun x => fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x m) ∧
      (𝓕 w : L²) =ᵐ[volume] fun x : E => ((2 * Real.pi * Complex.I) *
        Complex.ofReal (inner ℝ x m) * dyadicMollifierSymbol n x) * (𝓕 u) x := by
  obtain ⟨w, hw, hf⟩ := exists_convolutionLp_fourier_ae (dyadicMollifierDeriv_contDiff n m)
    (dyadicMollifierDeriv_hasCompactSupport n m) u
  have he (x : E) := fderiv_dyadicSmooth_apply_of_locallyIntegrable n
    ((Lp.memLp u).locallyIntegrable (by norm_num)) x m
  have hw' : (w : E → ℂ) =ᵐ[volume] fun x => fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x m := by
    filter_upwards [hw] with x hx
    rw [hx, convolution_lsmul_swap, he]
    rfl
  refine ⟨w, ⟨hw', ?_⟩, fun z hz => Lp.ext (hz.1.trans hw'.symm)⟩
  filter_upwards [hf] with x hx
  rw [hx, show (Complex.ofReal ∘ dyadicMollifierDeriv n m) =
    (fun x => Complex.ofReal (dyadicMollifierDeriv n m x)) from rfl, fourier_dyadicMollifierDeriv]

private theorem summable_of_spectral_majorant {gamma : ℝ} {u : L²}
    (hu : MemLogarithmicEndpoint gamma u) (f : ℕ → L²) (C : ℝ) (_hC : 0 ≤ C)
    (hγ : 0 < gamma) (hγ' : gamma ≤ 2)
    (h : ∀ n : ℕ, ∀ᵐ ξ : E ∂volume, ‖(𝓕 (f n)) ξ‖ ≤
      C * pieceMajorant (1 - gamma / 2) n ‖ξ‖ * ‖(𝓕 u) ξ‖) :
    Summable fun n : ℕ => ‖f n‖ ^ (2 : ℕ) / Real.sqrt (1 + (n : ℝ)) := by
  obtain ⟨A, hA, hweight⟩ := exists_pieceMajorant_square_sum_le hγ hγ'
  let r := fun n (ξ : E) => ENNReal.ofReal
    (pieceMajorant (1 - gamma / 2) n ‖ξ‖ ^ (2 : ℕ) / Real.sqrt (1 + (n : ℝ)))
  let v := fun ξ : E => ‖(𝓕 u) ξ‖ₑ ^ (2 : ℕ)
  have he (n : ℕ) : ENNReal.ofReal (‖f n‖ ^ (2 : ℕ) / Real.sqrt (1 + (n : ℝ))) ≤
      ∫⁻ ξ : E, ENNReal.ofReal (C ^ (2 : ℕ)) * (r n ξ * v ξ) ∂volume := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _), ← lintegral_fourier_sq,
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [h n] with ξ hξ
    have hP : 0 ≤ pieceMajorant (1 - gamma / 2) n ‖ξ‖ := by unfold pieceMajorant; positivity
    change ‖(𝓕 (f n)) ξ‖ₑ ^ (2 : ℕ) * _ ≤ _
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    unfold r v
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (C * pieceMajorant (1 - gamma / 2) n ‖ξ‖ * ‖(𝓕 u) ξ‖) ^ (2 : ℕ) *
          (Real.sqrt (1 + (n : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hξ 2) (by positivity)
      _ = _ := by ring
  have hr (n : ℕ) : Measurable (r n) := by
    unfold r pieceMajorant
    fun_prop
  have hv : Measurable v := (Lp.stronglyMeasurable _).measurable.enorm.pow_const _
  have hfin : (∑' n : ℕ, ENNReal.ofReal (‖f n‖ ^ (2 : ℕ) / Real.sqrt (1 + (n : ℝ)))) < ⊤ := by
    refine (ENNReal.tsum_le_tsum he).trans_lt ?_
    rw [← lintegral_tsum (fun n =>
      (measurable_const.fun_mul ((hr n).fun_mul hv)).aemeasurable)]
    have hi : (∫⁻ ξ : E, ENNReal.ofReal (C ^ (2 : ℕ)) *
        A * (ENNReal.ofReal (endpointFourierWeight gamma ‖ξ‖) * v ξ) ∂volume) < ⊤ := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.ne)]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA) hu
    apply lt_of_le_of_lt (lintegral_mono fun ξ => ?_) hi
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    simpa only [mul_assoc] using
      mul_le_mul_right (mul_le_mul_left (hweight ‖ξ‖ (norm_nonneg ξ)) (v ξ))
        (ENNReal.ofReal (C ^ (2 : ℕ)))
  simpa only [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))] using
    ENNReal.summable_toReal hfin.ne

private theorem summable_spectral_shift {gamma : ℝ} {u : L²}
    (hu : MemLogarithmicEndpoint gamma u) (hγ : 0 < gamma) (hγ' : gamma ≤ 2)
    (F : ℕ → L²) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ n : ℕ, ∀ᵐ ξ : E ∂volume,
      ‖(𝓕 (F n)) ξ‖ ≤ B * pieceMajorant (1 - gamma / 2) (n + 1) ‖ξ‖ * ‖(𝓕 u) ξ‖) :
    Summable (fun n : ℕ => ‖F n‖ ^ (2 : ℕ) / Real.sqrt (1 + ((n + 1 : ℕ) : ℝ))) := by
  let F' : ℕ → L² := fun n => Nat.casesOn n 0 F
  have hF' (n : ℕ) : ∀ᵐ ξ : E ∂volume, ‖(𝓕 (F' n)) ξ‖ ≤
      B * pieceMajorant (1 - gamma / 2) n ‖ξ‖ * ‖(𝓕 u) ξ‖ := by
    cases n with
    | zero =>
      change ∀ᵐ ξ : E ∂volume, ‖(𝓕 (0 : L²)) ξ‖ ≤ _
      rw [FourierTransform.fourier_zero]
      filter_upwards [show ((0 : L²) : E → ℂ) =ᵐ[volume] 0 from Lp.coeFn_zero ℂ 2 volume] with ξ hzero
      rw [hzero, Pi.zero_apply, norm_zero]
      unfold pieceMajorant
      positivity
    | succ n => exact hF n
  exact (summable_nat_add_iff 1).mpr (summable_of_spectral_majorant hu F' B hB hγ hγ' hF')

private theorem symbol_succ_diff (n : ℕ) (ξ : E) :
    dyadicMollifierSymbol (n + 1) ξ - dyadicMollifierSymbol n ξ =
      dyadicMollifierSymbol 0 (((2 : ℝ)⁻¹ ^ (n + 1)) • ξ) -
        dyadicMollifierSymbol 0 ((2 : ℝ) • (((2 : ℝ)⁻¹ ^ (n + 1)) • ξ)) := by
  rw [dyadicMollifierSymbol_scale (n + 1), dyadicMollifierSymbol_scale n]
  have hh : (2 : ℝ) • (((2 : ℝ)⁻¹ ^ (n + 1)) • ξ) = ((2 : ℝ)⁻¹ ^ n) • ξ := by
    rw [smul_smul, pow_succ, ← mul_assoc,
      show (2 : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ n by
        rw [mul_comm (2 : ℝ), mul_assoc, mul_inv_cancel₀ (by norm_num), mul_one]]
  rw [hh]
private theorem lp_fourier_real_smul (a : ℝ) (v : L²) : 𝓕 (a • v) = (a • 𝓕 v : L²) :=
  (Lp.fourierTransformₗᵢ E ℂ).toLinearMap.map_smul_of_tower a v
private theorem lp_fourier_sub (v z : L²) : 𝓕 (v - z) = (𝓕 v - 𝓕 z : L²) :=
  (Lp.fourierTransformₗᵢ E ℂ).map_sub _ _

private theorem smooth_piece_spectral_bound (s C : ℝ)
    (u : L²) (S : ℕ → L²)
    (hS : ∀ n : ℕ, (𝓕 (S n) : L²) =ᵐ[volume]
      fun ξ => dyadicMollifierSymbol n ξ * (𝓕 u) ξ)
    (hdecay : ∀ ξ : E,
      (1 + ‖ξ‖) * ‖dyadicMollifierSymbol 0 ξ - dyadicMollifierSymbol 0 ((2 : ℝ) • ξ)‖ ≤
        C * min ‖ξ‖ ((‖ξ‖ ^ (2 : ℕ))⁻¹)) (n : ℕ) :
    ∀ᵐ ξ : E ∂volume,
      ‖(𝓕 (((2 : ℝ) ^ (s * ((n + 1 : ℕ) : ℝ))) • (S (n + 1) - S n) : L²)) ξ‖ ≤
        C * pieceMajorant s (n + 1) ‖ξ‖ * ‖(𝓕 u) ξ‖ := by
  have hf : 𝓕 (((2 : ℝ) ^ (s * ((n + 1 : ℕ) : ℝ))) • (S (n + 1) - S n)) = ((2 : ℝ) ^ (s * ((n + 1 : ℕ) : ℝ))) •
      (𝓕 (S (n + 1)) - 𝓕 (S n) : L²) := by
    rw [lp_fourier_real_smul, lp_fourier_sub]
  rw [hf]
  filter_upwards [hS (n + 1), hS n, Lp.coeFn_smul ((2 : ℝ) ^ (s * ((n + 1 : ℕ) : ℝ)))
    (𝓕 (S (n + 1)) - 𝓕 (S n) : L²),
    Lp.coeFn_sub (𝓕 (S (n + 1)) : L²) (𝓕 (S n))] with ξ h₁ h₂ h₃ h₄
  rw [h₃]
  change ‖((2 : ℝ) ^ (s * ((n + 1 : ℕ) : ℝ))) •
    (𝓕 (S (n + 1)) - 𝓕 (S n) : L²) ξ‖ ≤ _
  rw [h₄, Pi.sub_apply, h₁, h₂, ← sub_mul, norm_smul, norm_mul,
    Real.norm_of_nonneg (by positivity)]
  change _ * (‖dyadicMollifierSymbol (n + 1) ξ - dyadicMollifierSymbol n ξ‖ * _) ≤ _
  rw [symbol_succ_diff]
  let x := ((2 : ℝ)⁻¹ ^ (n + 1)) • ξ
  have hn : ‖x‖ = (2 : ℝ)⁻¹ ^ (n + 1) * ‖ξ‖ := by
    dsimp [x]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h := hdecay x
  have hs' : ‖dyadicMollifierSymbol 0 x - dyadicMollifierSymbol 0 ((2 : ℝ) • x)‖ ≤
      C * min ‖x‖ ((‖x‖ ^ (2 : ℕ))⁻¹) :=
    (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))).trans h
  rw [hn] at hs'
  unfold pieceMajorant
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hs' (norm_nonneg ((𝓕 u) ξ)))
      (by positivity : 0 ≤ (2 : ℝ) ^ (s * ((n + 1 : ℕ) : ℝ)))
  exact hh.trans_eq (by ring)

private theorem pow_critical (gamma : ℝ) (n : ℕ) : (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) =
    (2 : ℝ) ^ ((1 - gamma / 2) * (n : ℝ)) * (2 : ℝ)⁻¹ ^ n := by
  have hnegative : (2 : ℝ)⁻¹ ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  rw [hnegative, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

private theorem derivative_spectral_bound (gamma C : ℝ) (n : ℕ) (u : L²) (m ξ : E)
    (D : ℂ)
    (hDN : ((2 : ℝ)⁻¹ ^ n * ‖ξ‖) * ‖D‖ ≤
      C * min ((2 : ℝ)⁻¹ ^ n * ‖ξ‖) (((2 : ℝ)⁻¹ ^ n * ‖ξ‖) ^ (2 : ℕ))⁻¹) :
    let H : ℂ := 2 * Real.pi * Complex.I
    let L : ℝ := ‖H‖ * ‖m‖
    (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * ‖H * Complex.ofReal (inner ℝ ξ m) * D * (𝓕 u) ξ‖ ≤
      (L * C) * pieceMajorant (1 - gamma / 2) n ‖ξ‖ * ‖(𝓕 u) ξ‖ := by
  let H : ℂ := 2 * Real.pi * Complex.I
  let L : ℝ := ‖H‖ * ‖m‖
  let s := 1 - gamma / 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hm : ‖H * Complex.ofReal (inner ℝ ξ m)‖ ≤ L * ‖ξ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show L * ‖ξ‖ = ‖H‖ * (‖ξ‖ * ‖m‖) by
      unfold L; ring]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ m) (norm_nonneg _)
  change (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) *
    ‖H * Complex.ofReal (inner ℝ ξ m) * D * (𝓕 u) ξ‖ ≤ L * C * pieceMajorant s n ‖ξ‖ * ‖(𝓕 u) ξ‖
  rw [norm_mul, norm_mul, pow_critical]
  unfold pieceMajorant
  calc
    _ ≤ ((2 : ℝ) ^ (s * (n : ℝ)) * (2 : ℝ)⁻¹ ^ n) *
        ((L * ‖ξ‖) * ‖D‖ * ‖(𝓕 u) ξ‖) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
          (norm_nonneg _)) (by positivity)
    _ = ((2 : ℝ) ^ (s * (n : ℝ)) * L * ‖(𝓕 u) ξ‖) *
        (((2 : ℝ)⁻¹ ^ n * ‖ξ‖) * ‖D‖) := by ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hDN (by positivity :
          0 ≤ (2 : ℝ) ^ (s * (n : ℝ)) * L * ‖(𝓕 u) ξ‖) using 1
      ring

private theorem derivative_piece_spectral_bound (gamma C : ℝ)
    (u : L²) (m : E) (G : ℕ → L²)
    (hG : ∀ n : ℕ, (𝓕 (G n) : L²) =ᵐ[volume] fun ξ => ((2 * Real.pi * Complex.I) *
      Complex.ofReal (inner ℝ ξ m) * dyadicMollifierSymbol n ξ) * (𝓕 u) ξ)
    (hdecay : ∀ ξ : E,
      (1 + ‖ξ‖) * ‖dyadicMollifierSymbol 0 ξ - dyadicMollifierSymbol 0 ((2 : ℝ) • ξ)‖ ≤
        C * min ‖ξ‖ ((‖ξ‖ ^ (2 : ℕ))⁻¹)) (n : ℕ) :
    let H : ℂ := 2 * Real.pi * Complex.I
    let L : ℝ := ‖H‖ * ‖m‖
    ∀ᵐ ξ : E ∂volume, ‖(𝓕 (((2 : ℝ) ^ (-gamma * ((n + 1 : ℕ) : ℝ) / 2)) •
      (G (n + 1) - G n) : L²)) ξ‖ ≤
      (L * C) * pieceMajorant (1 - gamma / 2) (n + 1) ‖ξ‖ * ‖(𝓕 u) ξ‖ := by
  let H : ℂ := 2 * Real.pi * Complex.I
  have hf : 𝓕 (((2 : ℝ) ^ (-gamma * ((n + 1 : ℕ) : ℝ) / 2)) • (G (n + 1) - G n)) = ((2 : ℝ) ^ (-gamma * ((n + 1 : ℕ) : ℝ) / 2)) •
      (𝓕 (G (n + 1)) - 𝓕 (G n) : L²) := by
    rw [lp_fourier_real_smul, lp_fourier_sub]
  rw [hf]
  filter_upwards [hG (n + 1), hG n, Lp.coeFn_smul ((2 : ℝ) ^ (-gamma * ((n + 1 : ℕ) : ℝ) / 2))
    (𝓕 (G (n + 1)) - 𝓕 (G n) : L²),
    Lp.coeFn_sub (𝓕 (G (n + 1)) : L²) (𝓕 (G n))] with ξ h₁ h₂ h₃ h₄
  rw [h₃]
  change ‖((2 : ℝ) ^ (-gamma * ((n + 1 : ℕ) : ℝ) / 2)) •
    (𝓕 (G (n + 1)) - 𝓕 (G n) : L²) ξ‖ ≤ _
  rw [h₄, Pi.sub_apply, h₁, h₂, ← sub_mul, ← mul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  change (2 : ℝ) ^ (-gamma * ((n + 1 : ℕ) : ℝ) / 2) *
    ‖H * Complex.ofReal (inner ℝ ξ m) *
      (dyadicMollifierSymbol (n + 1) ξ - dyadicMollifierSymbol n ξ) * (𝓕 u) ξ‖ ≤ _
  apply derivative_spectral_bound
  rw [symbol_succ_diff]
  let x := ((2 : ℝ)⁻¹ ^ (n + 1)) • ξ
  have hn : ‖x‖ = (2 : ℝ)⁻¹ ^ (n + 1) * ‖ξ‖ := by
    dsimp [x]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [← hn]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)).trans (hdecay x)

private theorem smoothed_derivative_spectral_bound (gamma C : ℝ)
    (u : L²) (m : E) (G : ℕ → L²)
    (hG : ∀ n : ℕ, (𝓕 (G n) : L²) =ᵐ[volume] fun ξ => ((2 * Real.pi * Complex.I) *
      Complex.ofReal (inner ℝ ξ m) * dyadicMollifierSymbol n ξ) * (𝓕 u) ξ)
    (hdecay : ∀ ξ : E, ‖ξ‖ * ‖dyadicMollifierSymbol 0 ξ‖ ≤
        C * min ‖ξ‖ ((‖ξ‖ ^ (2 : ℕ))⁻¹)) (n : ℕ) :
    let H : ℂ := 2 * Real.pi * Complex.I
    let L : ℝ := ‖H‖ * ‖m‖
    ∀ᵐ ξ : E ∂volume, ‖(𝓕 (((2 : ℝ) ^ (-gamma * (n : ℝ) / 2)) • G n : L²)) ξ‖ ≤
      (L * C) * pieceMajorant (1 - gamma / 2) n ‖ξ‖ * ‖(𝓕 u) ξ‖ := by
  have hf : 𝓕 (((2 : ℝ) ^ (-gamma * (n : ℝ) / 2)) • G n) = ((2 : ℝ) ^ (-gamma * (n : ℝ) / 2)) • (𝓕 (G n) : L²) :=
    lp_fourier_real_smul _ _
  rw [hf]
  filter_upwards [hG n, Lp.coeFn_smul ((2 : ℝ) ^ (-gamma * (n : ℝ) / 2))
    (𝓕 (G n) : L²)] with ξ h₁ h₂
  rw [h₂]
  change ‖((2 : ℝ) ^ (-gamma * (n : ℝ) / 2)) • (𝓕 (G n) : L²) ξ‖ ≤ _
  rw [h₁, norm_smul, Real.norm_of_nonneg (by positivity)]
  apply derivative_spectral_bound
  rw [dyadicMollifierSymbol_scale]
  let x := ((2 : ℝ)⁻¹ ^ n) • ξ
  have hn : ‖x‖ = (2 : ℝ)⁻¹ ^ n * ‖ξ‖ := by
    dsimp [x]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [← hn]
  exact hdecay x

/-- The dyadic telescoping differences and smoothed directional derivatives
have the logarithmically weighted ℓ² bounds of (10-currents.tex:436). -/
theorem exists_dyadic_piece_square_sum {gamma : ℝ} (hγ : 0 < gamma) (hγ' : gamma ≤ 2)
    (u : L²) (hu : MemLogarithmicEndpoint gamma u) (m : E) :
    ∃ (S G : ℕ → L²),
      (∀ n, (S n : E → ℂ) =ᵐ[volume] dyadicSmooth n u) ∧
      (∀ n, (G n : E → ℂ) =ᵐ[volume] fun x => fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x m) ∧
      let w := fun n : ℕ => if n = 0 then S 0 else S n - S (n - 1)
      let g := fun n : ℕ => if n = 0 then G 0 else G n - G (n - 1)
      let a := fun n : ℕ => (2 : ℝ) ^ ((1 - gamma / 2) * (n : ℝ)) *
        (‖w n‖ + (2 : ℝ)⁻¹ ^ n * ‖g n‖)
      let c := fun n : ℕ => (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * ‖G n‖
      Summable (fun n => (a n ^ (2 : ℕ) + c n ^ (2 : ℕ)) / Real.sqrt (1 + (n : ℝ))) := by
  obtain ⟨C, hC, hdecay⟩ := exists_dyadicMollifierSymbol_decay (d := d)
  let S (n : ℕ) : L² := Classical.choose (existsUnique_dyadicSmooth_fourier u n)
  let G (n : ℕ) : L² := Classical.choose (existsUnique_deriv_fourier u n m)
  have hS (n : ℕ) := (Classical.choose_spec (existsUnique_dyadicSmooth_fourier u n)).1
  have hG (n : ℕ) := (Classical.choose_spec (existsUnique_deriv_fourier u n m)).1
  refine ⟨S, G, fun n => (hS n).1, fun n => (hG n).1, ?_⟩
  let s := 1 - gamma / 2
  let p := fun n : ℕ => n + 1
  let P (n : ℕ) : L² := ((2 : ℝ) ^ (s * (p n : ℝ))) • (S (p n) - S n)
  let Q (n : ℕ) : L² := ((2 : ℝ) ^ (-gamma * (p n : ℝ) / 2)) • (G (p n) - G n)
  let R (n : ℕ) : L² := ((2 : ℝ) ^ (-gamma * (n : ℝ) / 2)) • G n
  let W := fun n : ℕ => Real.sqrt (1 + (n : ℝ))
  let H : ℂ := 2 * Real.pi * Complex.I
  let L : ℝ := ‖H‖ * ‖m‖
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hp := summable_spectral_shift hu hγ hγ' P C hC
    (smooth_piece_spectral_bound s C u S (fun n => (hS n).2) (fun ξ => (hdecay ξ).1))
  have hq := summable_spectral_shift hu hγ hγ' Q (L * C) (mul_nonneg hL hC)
    (derivative_piece_spectral_bound gamma C u m G (fun n => (hG n).2) (fun ξ => (hdecay ξ).1))
  have hr := summable_of_spectral_majorant hu R (L * C) (mul_nonneg hL hC) hγ hγ'
    (smoothed_derivative_spectral_bound gamma C u m G (fun n => (hG n).2) (fun ξ => (hdecay ξ).2))
  have ha : Summable (fun n : ℕ => (‖P n‖ + ‖Q n‖) ^ (2 : ℕ) / W (n + 1)) := by
    apply Summable.of_nonneg_of_le (fun _ => by unfold W; positivity) (fun n => ?_)
      ((hp.add hq).mul_left 2)
    change _ ≤ 2 * (‖P n‖ ^ (2 : ℕ) / W (n + 1) + ‖Q n‖ ^ (2 : ℕ) / W (n + 1))
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (‖P n‖ - ‖Q n‖)])
      (Real.sqrt_nonneg _)
  dsimp only
  rw [← summable_nat_add_iff 1]
  have hpq := ha.add ((summable_nat_add_iff 1).mpr hr)
  convert hpq using 1
  funext n
  let j := n + 1
  change (((2 : ℝ) ^ (s * (j : ℝ)) *
      (‖if j = 0 then S 0 else S j - S (j - 1)‖ +
        (2 : ℝ)⁻¹ ^ j * ‖if j = 0 then G 0 else G j - G (j - 1)‖)) ^ (2 : ℕ) +
      ((2 : ℝ) ^ (-gamma * (j : ℝ) / 2) * ‖G j‖) ^ (2 : ℕ)) / W j =
    (‖P n‖ + ‖Q n‖) ^ (2 : ℕ) / W j + ‖R j‖ ^ (2 : ℕ) / W j
  have hj : j ≠ 0 := Nat.succ_ne_zero n
  have hpred : j - 1 = n := Nat.add_sub_cancel n 1
  simp only [ite_eq_right hj, hpred]
  unfold P Q R
  change _ = (‖((2 : ℝ) ^ (s * (j : ℝ))) • (S j - S n)‖ +
      ‖((2 : ℝ) ^ (-gamma * (j : ℝ) / 2)) • (G j - G n)‖) ^ (2 : ℕ) / W j +
        ‖((2 : ℝ) ^ (-gamma * (j : ℝ) / 2)) • G j‖ ^ (2 : ℕ) / W j
  simp only [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
  rw [← add_div, mul_add, ← mul_assoc]
  have hpow' := pow_critical gamma j
  rw [hpow']

end SpontaneousStochasticity.Endpoint
