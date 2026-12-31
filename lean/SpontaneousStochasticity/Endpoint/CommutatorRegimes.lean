module

public import SpontaneousStochasticity.Endpoint.CommutatorKernel
public import SpontaneousStochasticity.Endpoint.SmoothedCoefficient
public import SpontaneousStochasticity.Endpoint.ScaleAlgebra
import SpontaneousStochasticity.Fractional.BesselNorm
import SpontaneousStochasticity.Endpoint.Young
import Mathlib.MeasureTheory.Group.LIntegral

/-! # The high-piece estimate for the spatial commutator -/

public section

namespace SpontaneousStochasticity.Endpoint

open Function MeasureTheory
open scoped ENNReal Convolution ContDiff

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem commutator_add (n : ℕ) {b c : E → ℝ} (hb : Continuous b) (hc : Continuous c)
    {g : E → ℂ} (hg : Continuous g) (x : E) :
    dyadicCommutator n (fun y => b y + c y) g x =
      dyadicCommutator n b g x + dyadicCommutator n c g x := by
  let k := fun y : E => dyadicMollifier n (x - y)
  have hk : Continuous k :=
    (dyadicMollifier_contDiff n).continuous.comp (continuous_const.sub continuous_id)
  have hs : HasCompactSupport k :=
    (hasCompactSupport_dyadicMollifier n).comp_homeomorph (Homeomorph.subLeft x)
  have hi {a : E → ℝ} (ha : Continuous a) :
      Integrable (fun y => (k y * (a y - a x)) • g y) volume :=
    ((hk.mul (ha.sub continuous_const)).smul hg).integrable_of_hasCompactSupport
      (hs.mul_right.smul_right)
  rw [dyadicCommutator, dyadicCommutator, dyadicCommutator, ← integral_add (hi hb) (hi hc)]
  apply integral_congr_ae
  filter_upwards with y
  change (k y * (b y + c y - (b x + c x))) • g y =
    (k y * (b y - b x)) • g y + (k y * (c y - c x)) • g y
  rw [← add_smul]
  congr 1
  ring

private theorem lintegral_smoothed_commutator_sq_le (n : ℕ) {b : E → ℝ} (hb : ContDiff ℝ 1 b)
    {w : E → ℂ} (hw : ContDiff ℝ 1 w) (m : E) {Ω D : ℝ} (hΩ : 0 ≤ Ω) (hD : 0 ≤ D)
    (hmod : ∀ x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n → ‖b y - b x‖ ≤ Ω)
    (hder : ∀ x, ‖fderiv ℝ b x m‖ ≤ D) :
    (∫⁻ x, ‖dyadicCommutator n b (fun y => fderiv ℝ w y m) x‖ₑ ^ (2 : ℕ) ∂volume) ≤
      ENNReal.ofReal (Ω * (∫ y : E, ‖dyadicMollifierDeriv n m y‖ ∂volume) + D) ^ (2 : ℕ) *
        ∫⁻ y, ‖w y‖ₑ ^ (2 : ℕ) ∂volume := by
  let a := fun y : E => Ω * ‖dyadicMollifierDeriv n m y‖ + D * dyadicMollifier n y
  let k := fun x y : E => ENNReal.ofReal (a (x - y))
  have ha (y : E) : 0 ≤ a y :=
    add_nonneg (mul_nonneg hΩ (norm_nonneg _)) (mul_nonneg hD (dyadicMollifier_nonneg n y))
  have hc : Continuous a :=
    (continuous_const.mul (dyadicMollifierDeriv_contDiff n m).continuous.norm).add
      (continuous_const.mul (dyadicMollifier_contDiff n).continuous)
  have hI : Integrable a volume := by
    unfold a
    apply Integrable.add
    · exact (((dyadicMollifierDeriv_contDiff n m).continuous.integrable_of_hasCompactSupport
        (dyadicMollifierDeriv_hasCompactSupport n m)).norm).const_mul Ω
    · exact ((dyadicMollifier_contDiff n).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_dyadicMollifier n)).const_mul D
  have haInt : (∫⁻ y, ENNReal.ofReal (a y) ∂volume) =
      ENNReal.ofReal (Ω * (∫ y : E, ‖dyadicMollifierDeriv n m y‖ ∂volume) + D) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ ha)]
    congr 1
    unfold a
    have H₁ : Integrable (fun y => Ω * ‖dyadicMollifierDeriv n m y‖) volume :=
      (((dyadicMollifierDeriv_contDiff n m).continuous.integrable_of_hasCompactSupport
        (dyadicMollifierDeriv_hasCompactSupport n m)).norm).const_mul Ω
    have H₂ : Integrable (fun y : E => D * dyadicMollifier n y) volume :=
      ((dyadicMollifier_contDiff n).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_dyadicMollifier n)).const_mul D
    rw [integral_add H₁ H₂, integral_const_mul, integral_const_mul, integral_dyadicMollifier, mul_one]
  have hk : Measurable (Function.uncurry k) :=
    hc.measurable.ennreal_ofReal.comp (measurable_fst.sub measurable_snd)
  apply le_trans _ (lintegral_kernel_sq_le (μ := volume) (ν := volume) k hk
    (fun y => ‖w y‖ₑ) hw.continuous.measurable.enorm _ ENNReal.ofReal_ne_top
    (fun x => by
      change (∫⁻ y : E, ENNReal.ofReal (a (x - y)) ∂volume) ≤ _
      rw [lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (a y)) x, haInt])
    (fun y => by
      change (∫⁻ x : E, ENNReal.ofReal (a (x - y)) ∂volume) ≤ _
      rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (a x)) y, haInt]))
  apply lintegral_mono
  intro x
  dsimp only
  rw [dyadicCommutator_fderiv_eq n hb hw x m]
  apply pow_le_pow_left' _ 2
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  apply lintegral_mono
  intro y
  dsimp only [k]
  rw [enorm_smul, ← ofReal_norm]
  apply mul_le_mul_left _ _
  apply ENNReal.ofReal_le_ofReal
  change ‖dyadicMollifierDeriv n m (x - y) * (b y - b x) -
    dyadicMollifier n (x - y) * fderiv ℝ b y m‖ ≤ a (x - y)
  refine (norm_sub_le _ _).trans ?_
  unfold a
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (dyadicMollifier_nonneg n (x - y)), mul_comm D]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (hder y) (dyadicMollifier_nonneg _ _))
  rw [mul_comm Ω]
  by_cases hxy : ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n
  · exact mul_le_mul_of_nonneg_left (hmod x y hxy) (norm_nonneg _)
  · rw [dyadicMollifierDeriv_eq_zero n m (lt_of_not_ge hxy), norm_zero, zero_mul, zero_mul]

/-- At high pieces the rough residual gains the small-scale modulus, and the
derivative on the smoothed coefficient is transferred to the two kernels
from integration by parts. -/
theorem lintegral_dyadicCommutator_high_sq_le (n l : ℕ) {b : E → ℝ} (hb : Continuous b)
    {w : E → ℂ} (hw : ContDiff ℝ 1 w) (m : E) (Ωn Ωl : ℝ)
    (hn : 0 ≤ Ωn) (hl : 0 ≤ Ωl)
    (hnmod : ∀ x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n → ‖b x - b y‖ ≤ Ωn)
    (hlmod : ∀ x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ l → ‖b x - b y‖ ≤ Ωl) :
    (∫⁻ x, ‖dyadicCommutator n b (fun y => fderiv ℝ w y m) x‖ₑ ^ (2 : ℕ) ∂volume) ≤
      2 * (ENNReal.ofReal (2 * Ωl) ^ (2 : ℕ) *
          (∫⁻ y, ‖fderiv ℝ w y m‖ₑ ^ (2 : ℕ) ∂volume) +
        ENNReal.ofReal (((2 : ℝ) ^ n * Ωn + (2 : ℝ) ^ l * Ωl) *
            ∫ y : E, ‖dyadicMollifierDeriv 0 m y‖ ∂volume) ^ (2 : ℕ) *
          ∫⁻ y, ‖w y‖ₑ ^ (2 : ℕ) ∂volume) := by
  let s := dyadicSmooth l b
  let r := fun y => b y - s y
  let g := fun y => fderiv ℝ w y m
  have hs : ContDiff ℝ ∞ s := contDiff_dyadicSmooth_of_locallyIntegrable l hb.locallyIntegrable
  have hr : Continuous r := hb.sub hs.continuous
  have hbg (x : E) : dyadicCommutator n b g x =
      dyadicCommutator n r g x + dyadicCommutator n s g x := by
    rw [← commutator_add n hr hs.continuous]
    · congr
      funext y
      exact (sub_add_cancel _ _).symm
    · exact (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hrg : ∀ x y : E, ‖x - y‖ < (2 : ℝ)⁻¹ ^ n → ‖r y - r x‖ ≤ 2 * Ωl := by
    intro x y _
    have hb' (z : E) : ‖r z‖ ≤ Ωl := by
      rw [show r z = b z - s z from rfl, norm_sub_rev]
      exact norm_dyadicSmooth_sub_le l hb Ωl hlmod z
    exact (norm_sub_le _ _).trans ((add_le_add (hb' _) (hb' _)).trans_eq (two_mul _).symm)
  have hR := lintegral_dyadicCommutator_sq_le n r (by positivity) hrg g
    ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable
  let C := ∫ y : E, ‖dyadicMollifierDeriv 0 m y‖ ∂volume
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hS := lintegral_smoothed_commutator_sq_le n (hs.of_le (by simp)) hw m hn
    (show 0 ≤ ((2 : ℝ) ^ l * C) * Ωl by positivity)
    (fun x y hxy => norm_dyadicSmooth_diff_le l n hb Ωn hnmod (by rwa [norm_sub_rev]))
    (fun x => norm_fderiv_dyadicSmooth_le l hb Ωl hlmod x m)
  rw [integral_norm_dyadicMollifierDeriv] at hS
  have he : Ωn * ((2 : ℝ) ^ n * C) + (2 : ℝ) ^ l * C * Ωl =
      ((2 : ℝ) ^ n * Ωn + (2 : ℝ) ^ l * Ωl) * C := by ring
  rw [he] at hS
  have hmeas : AEStronglyMeasurable (dyadicCommutator n r g) volume := by
    have hg : Continuous g := (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
    rw [show dyadicCommutator n r g =
      (fun x => dyadicSmooth n (fun y => r y • g y) x - r x • dyadicSmooth n g x) from
      funext (dyadicCommutator_eq n hr hg.locallyIntegrable)]
    exact (((dyadicMollifier_contDiff n).continuous.aestronglyMeasurable.convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) (hr.smul hg).aestronglyMeasurable).sub
      (hr.aestronglyMeasurable.smul
        ((dyadicMollifier_contDiff n).continuous.aestronglyMeasurable.convolution
          (ContinuousLinearMap.lsmul ℝ ℝ) hg.aestronglyMeasurable)))
  calc
    _ ≤ ∫⁻ x, 2 * (‖dyadicCommutator n r g x‖ₑ ^ (2 : ℕ) +
        ‖dyadicCommutator n s g x‖ₑ ^ (2 : ℕ)) ∂volume := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [hbg]
      simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply ENNReal.ofReal_le_ofReal
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        (by nlinarith only [sq_nonneg (‖dyadicCommutator n r g x‖ - ‖dyadicCommutator n s g x‖)])
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ (by norm_num),
        lintegral_add_left' (hmeas.enorm.pow_const _)]
      exact mul_le_mul_right (add_le_add hR hS) _

/-- For a fixed derivative direction, both regimes give the same critical
off-diagonal factor. The coefficient is measured by its dyadic modulus
and the piece by its scaled L² and derivative norms. -/
theorem exists_lintegral_endpoint_commutator_piece_le (m : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (gamma : ℝ), 0 < gamma → gamma ≤ 1 →
      ∀ (b : E → ℝ), Continuous b → ∀ A : ℝ, 0 ≤ A →
      (∀ l x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ l → ‖b x - b y‖ ≤ A * endpointModulus gamma l) →
      ∀ (w : E → ℂ), ContDiff ℝ 1 w → MemLp w 2 volume →
        MemLp (fun x => fderiv ℝ w x m) 2 volume →
        ∀ n l : ℕ,
          let a := (2 : ℝ) ^ ((1 - gamma / 2) * (l : ℝ)) *
            ((eLpNorm w 2 volume).toReal +
              (2 : ℝ)⁻¹ ^ l * (eLpNorm (fun x => fderiv ℝ w x m) 2 volume).toReal)
          (∫⁻ x, ‖dyadicCommutator n b (fun y => fderiv ℝ w y m) x‖ₑ ^ (2 : ℕ) ∂volume) ≤
            ENNReal.ofReal (C * A * (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) *
              Real.sqrt (1 + (n : ℝ)) * endpointKernel gamma (endpointLag n l) * a) ^ (2 : ℕ) := by
  let K := ∫ y : E, ‖dyadicMollifierDeriv 0 m y‖ ∂volume
  have hK : 0 ≤ K := integral_nonneg fun _ => norm_nonneg _
  let C := 4 * (1 + K)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC' : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, fun gamma _hg hg' b hb A hA hmod w hw hwL hgL n l => ?_⟩
  let g := fun y => fderiv ℝ w y m
  let s := 1 - gamma / 2
  let W := (eLpNorm w 2 volume).toReal
  let G := (eLpNorm g 2 volume).toReal
  let a := (2 : ℝ) ^ (s * (l : ℝ)) * (W + (2 : ℝ)⁻¹ ^ l * G)
  let T := (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * Real.sqrt (1 + (n : ℝ)) *
    endpointKernel gamma (endpointLag n l)
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hT : 0 ≤ T := by dsimp [T, endpointKernel]; positivity
  have hs₁ : W ≤ (2 : ℝ) ^ (-s * (l : ℝ)) * a := by
    unfold a
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show -s * (l : ℝ) + s * (l : ℝ) = 0 by ring, Real.rpow_zero, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have hs₂ : G ≤ (2 : ℝ) ^ (gamma * (l : ℝ) / 2) * a := by
    have H : (2 : ℝ) ^ (gamma * (l : ℝ) / 2) * (2 : ℝ) ^ (s * (l : ℝ)) = (2 : ℝ) ^ l := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast]
      congr 1
      unfold s
      ring
    unfold a
    rw [← mul_assoc, H, mul_add, ← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have hm (j : ℕ) : 0 ≤ endpointModulus gamma j := by unfold endpointModulus; positivity
  have hIW : (∫⁻ x : E, ‖w x‖ₑ ^ (2 : ℕ) ∂volume) = ENNReal.ofReal W ^ (2 : ℕ) := by
    rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ hwL.aestronglyMeasurable,
      show ENNReal.ofReal W = eLpNorm w 2 volume from ENNReal.ofReal_toReal hwL.ne]
  have hIG : (∫⁻ x : E, ‖g x‖ₑ ^ (2 : ℕ) ∂volume) = ENNReal.ofReal G ^ (2 : ℕ) := by
    rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ hgL.aestronglyMeasurable,
      show ENNReal.ofReal G = eLpNorm g 2 volume from ENNReal.ofReal_toReal hgL.ne]
  have hres {j : ℕ}
      (h : endpointModulus gamma j * (2 : ℝ) ^ (gamma * (l : ℝ) / 2) ≤ T) :
      (A * endpointModulus gamma j) * G ≤ A * T * a := by
    calc
      _ ≤ (A * endpointModulus gamma j) * ((2 : ℝ) ^ (gamma * (l : ℝ) / 2) * a) :=
        mul_le_mul_of_nonneg_left hs₂ (mul_nonneg hA (hm j))
      _ = A * (endpointModulus gamma j * (2 : ℝ) ^ (gamma * (l : ℝ) / 2)) * a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hA) ha
  change _ ≤ ENNReal.ofReal (C * A * (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) *
    Real.sqrt (1 + (n : ℝ)) * endpointKernel gamma (endpointLag n l) * a) ^ (2 : ℕ)
  rw [show C * A * (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * Real.sqrt (1 + (n : ℝ)) *
    endpointKernel gamma (endpointLag n l) * a = C * (A * T * a) by unfold T; ring]
  rcases le_or_gt l n with hln | hnl
  · have H := lintegral_dyadicCommutator_sq_le n b (mul_nonneg hA (hm n))
      (fun x y hxy => hmod n y x (by rw [norm_sub_rev]; exact hxy.le))
      g ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable
    rw [hIG, ← mul_pow, ← ENNReal.ofReal_mul (mul_nonneg hA (hm n))] at H
    exact H.trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal
      ((hres (endpoint_low_scale gamma hln)).trans (le_mul_of_one_le_left (by positivity) hC'))) 2)
  · have H := lintegral_dyadicCommutator_high_sq_le n l hb hw m
      (A * endpointModulus gamma n) (A * endpointModulus gamma l)
      (mul_nonneg hA (hm n)) (mul_nonneg hA (hm l)) (hmod n) (hmod l)
    change _ ≤ 2 * (_ * (∫⁻ x, ‖g x‖ₑ ^ (2 : ℕ) ∂volume) +
      ENNReal.ofReal (((2 : ℝ) ^ n * (A * endpointModulus gamma n) +
        (2 : ℝ) ^ l * (A * endpointModulus gamma l)) * K) ^ (2 : ℕ) *
        ∫⁻ x, ‖w x‖ₑ ^ (2 : ℕ) ∂volume) at H
    have hcl : 0 ≤ 2 * (A * endpointModulus gamma l) :=
      mul_nonneg (by norm_num) (mul_nonneg hA (hm l))
    have hkernel : 0 ≤ ((2 : ℝ) ^ n * (A * endpointModulus gamma n) +
        (2 : ℝ) ^ l * (A * endpointModulus gamma l)) * K := by
      exact mul_nonneg (add_nonneg (mul_nonneg (by positivity) (mul_nonneg hA (hm n)))
        (mul_nonneg (by positivity) (mul_nonneg hA (hm l)))) hK
    rw [hIG, hIW, ← mul_pow, ← mul_pow, ← ENNReal.ofReal_mul hcl,
      ← ENNReal.ofReal_mul hkernel] at H
    let B := A * T * a
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have h₁ : 2 * (A * endpointModulus gamma l) * G ≤ 2 * B := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hres (endpoint_high_residual_scale gamma hnl.le)) (by norm_num)
    have h₂ : (((2 : ℝ) ^ n * (A * endpointModulus gamma n) +
        (2 : ℝ) ^ l * (A * endpointModulus gamma l)) * K) * W ≤ 2 * K * B := by
      have hh := endpoint_high_kernel_scale hg' hnl.le
      calc
        _ ≤ (((2 : ℝ) ^ n * (A * endpointModulus gamma n) +
            (2 : ℝ) ^ l * (A * endpointModulus gamma l)) * K) *
            ((2 : ℝ) ^ (-s * (l : ℝ)) * a) :=
          mul_le_mul_of_nonneg_left hs₁ hkernel
        _ = (A * K * a) *
            (((2 : ℝ) ^ n * endpointModulus gamma n + (2 : ℝ) ^ l * endpointModulus gamma l) *
              (2 : ℝ) ^ (-s * (l : ℝ))) := by ring
        _ ≤ (A * K * a) * (2 * T) := mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by unfold B; ring
    apply H.trans
    have hh : 2 * ((2 * B) ^ (2 : ℕ) + (2 * K * B) ^ (2 : ℕ)) ≤ (C * B) ^ (2 : ℕ) := by
      unfold C
      nlinarith only [sq_nonneg B, sq_nonneg (K * B), mul_nonneg hK (sq_nonneg B)]
    refine (mul_le_mul_right (add_le_add (pow_le_pow_left' (ENNReal.ofReal_le_ofReal h₁) 2)
      (pow_le_pow_left' (ENNReal.ofReal_le_ofReal h₂) 2)) _).trans ?_
    have h₀ : 0 ≤ 2 * K * B := by positivity
    simp only [← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * B), ← ENNReal.ofReal_pow h₀,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    change _ ≤ ENNReal.ofReal (C * B) ^ (2 : ℕ)
    rw [← ENNReal.ofReal_pow (mul_nonneg hC hB)]
    exact ENNReal.ofReal_le_ofReal hh

end SpontaneousStochasticity.Endpoint
