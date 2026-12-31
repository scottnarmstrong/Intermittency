module

public import SpontaneousStochasticity.Endpoint.MollifierDerivative
import SpontaneousStochasticity.Endpoint.Young
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Group.LIntegral

/-! # The spatial commutator kernel and its integration-by-parts identity -/

public section

namespace SpontaneousStochasticity.Endpoint

open Function MeasureTheory
open scoped ENNReal Convolution ContDiff

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private noncomputable def shifted (n : ℕ) (x : E) (y : E) : ℝ := dyadicMollifier n (x - y)

private theorem shifted_support (n : ℕ) (x : E) : HasCompactSupport (shifted n x) :=
  (hasCompactSupport_dyadicMollifier n).comp_homeomorph (Homeomorph.subLeft x)

private theorem shifted_contDiff (n : ℕ) (x : E) : ContDiff ℝ ∞ (shifted n x) :=
  (dyadicMollifier_contDiff n).comp (by fun_prop)

/-- The commutator kernel, with the coefficient difference in the order
`b(y) - b(x)` for `[S_n,b]`. -/
@[expose] noncomputable def dyadicCommutator (n : ℕ) (b : E → ℝ) (g : E → ℂ) (x : E) : ℂ :=
  ∫ y : E, (dyadicMollifier n (x - y) * (b y - b x)) • g y ∂volume

/-- The kernel agrees with the difference of products on locally integrable inputs. -/
theorem dyadicCommutator_eq (n : ℕ) {b : E → ℝ} (hb : Continuous b) {g : E → ℂ}
    (hg : LocallyIntegrable g volume) (x : E) :
    dyadicCommutator n b g x =
      dyadicSmooth n (fun y => b y • g y) x - b x • dyadicSmooth n g x := by
  let k := shifted n x
  have hk := (shifted_contDiff n x).continuous
  have hk' := shifted_support n x
  have H (c : E → ℝ) (hc : Continuous c) :
      Integrable (fun y => (k y * c y) • g y) volume :=
    hg.integrable_smul_left_of_hasCompactSupport (hk.mul hc) (hk'.mul_right (f' := c))
  have he (y : E) : (k y * (b y - b x)) • g y =
      (k y * b y) • g y - (k y * b x) • g y := by rw [mul_sub, sub_smul]
  simp only [dyadicCommutator, dyadicSmooth, convolution_lsmul_swap]
  change (∫ y, (k y * (b y - b x)) • g y ∂volume) =
    (∫ y, k y • b y • g y ∂volume) - b x • ∫ y, k y • g y ∂volume
  simp_rw [he]
  rw [integral_sub (H b hb) (H (fun _ => b x) continuous_const), ← integral_smul]
  have hcomm (y : E) : (k y * b x) • g y = b x • k y • g y := by
    rw [← mul_smul, mul_comm]
  simp_rw [hcomm, mul_smul]

/-- At scale `n` the local modulus of the coefficient dominates the
commutator by a unit-mass convolution. This is the low-piece estimate
before the critical rescaling in §10. -/
theorem lintegral_dyadicCommutator_sq_le (n : ℕ) (b : E → ℝ) {Ω : ℝ}
    (hΩ : 0 ≤ Ω)
    (hb : ∀ x y, ‖x - y‖ < (2 : ℝ)⁻¹ ^ n → ‖b y - b x‖ ≤ Ω)
    (g : E → ℂ) (hg : Measurable g) :
    (∫⁻ x, ‖dyadicCommutator n b g x‖ₑ ^ (2 : ℕ) ∂volume) ≤
      ENNReal.ofReal Ω ^ (2 : ℕ) * ∫⁻ y, ‖g y‖ₑ ^ (2 : ℕ) ∂volume := by
  let a := fun y : E => ENNReal.ofReal (dyadicMollifier n y)
  let k := fun x y : E => ENNReal.ofReal Ω * a (x - y)
  have ha : Measurable a := (dyadicMollifier_contDiff n).continuous.measurable.ennreal_ofReal
  have hk : Measurable (Function.uncurry k) :=
    measurable_const.fun_mul (ha.comp (measurable_fst.sub measurable_snd))
  have hi : ∫⁻ y, a y ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((dyadicMollifier_contDiff n).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_dyadicMollifier n)) (ae_of_all _ (dyadicMollifier_nonneg n)),
      integral_dyadicMollifier, ENNReal.ofReal_one]
  refine le_trans ?_ (lintegral_kernel_sq_le (μ := volume) (ν := volume) k hk (fun y => ‖g y‖ₑ) hg.enorm
    (ENNReal.ofReal Ω) ENNReal.ofReal_ne_top ?_ ?_)
  · apply lintegral_mono
    intro x
    apply pow_le_pow_left' _ 2
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    apply lintegral_mono
    intro y
    dsimp only [k, a]
    rw [enorm_smul, ← ofReal_norm, norm_mul,
      Real.norm_of_nonneg (dyadicMollifier_nonneg n (x - y)),
      ← ENNReal.ofReal_mul hΩ]
    apply mul_le_mul_left _ _
    apply ENNReal.ofReal_le_ofReal
    by_cases hxy : ‖x - y‖ < (2 : ℝ)⁻¹ ^ n
    · rw [mul_comm Ω]
      exact mul_le_mul_of_nonneg_left (hb x y hxy) (dyadicMollifier_nonneg n (x - y))
    · rw [dyadicMollifier_eq_zero n (le_of_not_gt hxy), mul_zero, zero_mul]
  · intro x
    change (∫⁻ y, ENNReal.ofReal Ω * a (x - y) ∂volume) ≤ _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_left_eq_self a x, hi, mul_one]
  · intro y
    change (∫⁻ x, ENNReal.ofReal Ω * a (x - y) ∂volume) ≤ _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self a y, hi, mul_one]

/-- For the smoothed coefficient the derivative can be transferred from
the dyadic piece to the commutator kernel. -/
theorem dyadicCommutator_fderiv_eq (n : ℕ) {b : E → ℝ} {w : E → ℂ}
    (hb : ContDiff ℝ 1 b) (hw : ContDiff ℝ 1 w) (x m : E) :
    dyadicCommutator n b (fun y => fderiv ℝ w y m) x =
      ∫ y : E, ((fderiv ℝ (dyadicMollifier n : E → ℝ) (x - y) m * (b y - b x)) -
        dyadicMollifier n (x - y) * fderiv ℝ b y m) • w y ∂volume := by
  let k : E → ℝ := fun y => shifted n x y * (b y - b x)
  have hk : ContDiff ℝ 1 k :=
    ((shifted_contDiff n x).of_le (by simp)).mul (hb.sub contDiff_const)
  have hks : HasCompactSupport k := (shifted_support n x).mul_right
  have hk' : Continuous (fun y => fderiv ℝ k y m) :=
    (hk.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hw' : Continuous (fun y => fderiv ℝ w y m) :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have H := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (v := m) (μ := volume)
    ((hk'.smul hw.continuous).integrable_of_hasCompactSupport ((hks.fderiv_apply ℝ m).smul_right))
    ((hk.continuous.smul hw').integrable_of_hasCompactSupport hks.smul_right)
    ((hk.continuous.smul hw.continuous).integrable_of_hasCompactSupport hks.smul_right)
    (fun y _ => hk.differentiable one_ne_zero y) (fun y _ => hw.differentiable one_ne_zero y)
  change (∫ y, k y • fderiv ℝ w y m ∂volume) = _
  rw [H, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  have hs : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) y := by
    change HasFDerivAt ((fun _ : E => x) - id) _ y
    simpa only [zero_sub] using (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
  have ha := ((dyadicMollifier_contDiff n).differentiable (by simp) (x - y)).hasFDerivAt.comp y hs
  have hb' := ((hb.differentiable one_ne_zero y).hasFDerivAt).sub (hasFDerivAt_const (b x) y)
  have he := (ha.mul hb').fderiv
  change fderiv ℝ k y = _ at he
  rw [he, ← neg_smul]
  congr 1
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    map_neg, sub_zero, Pi.sub_apply, Function.comp_apply]
  ring

end SpontaneousStochasticity.Endpoint
