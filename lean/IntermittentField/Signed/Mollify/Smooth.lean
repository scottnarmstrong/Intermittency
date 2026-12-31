module

public import IntermittentField.Signed.Mollify.Rep
import IntermittentField.Signed.Mollify.Decay
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Group.Integral

/-!
# The mollified functional is a Fourier integral

If `T f = Re ∫ conj Z · J^s f` (`sgmol_riesz`) and `κ` is smooth, even and compactly supported, then
`x ↦ T(κ(x - ·))` is `Re 𝓕F(x)` with `F = conj Z · J^s κ`, wherever `κ(x - ·)` lies in the domain of `T`.
`F` has all moments (`J^s κ` is a Schwartz function times a polynomial weight), so `𝓕F` is smooth, with the
derivative `T(∂κ(x - ·))` (`sections/07-inviscid.tex:219-225`: `S_ε j (x) = ⟨j, ρ_ε(x - ·)⟩` is smooth).
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `𝓕(κ(x - ·))(ξ) = e(-⟨x, ξ⟩) 𝓕κ(ξ)` for an even `κ`. -/
theorem sgmol_fourier_shift {κ : E → ℝ} (heven : ∀ x, κ (-x) = κ x) (x ξ : E) :
    𝓕 (fun y : E ↦ ((κ (x - y) : ℝ) : ℂ)) ξ =
      (𝐞 (-inner ℝ x ξ) : Circle) • 𝓕 (fun y : E ↦ ((κ y : ℝ) : ℂ)) ξ := by
  simp only [Real.fourier_eq]
  have h1 := integral_sub_left_eq_self (μ := (volume : Measure E))
    (fun y : E ↦ (𝐞 (-inner ℝ y ξ) : Circle) • ((κ (x - y) : ℝ) : ℂ)) x
  rw [← h1]
  have h2 := integral_neg_eq_self (μ := (volume : Measure E))
    (fun z : E ↦ (𝐞 (inner ℝ z ξ) : Circle) • ((κ z : ℝ) : ℂ))
  have h3 : ∫ z : E, (𝐞 (-inner ℝ z ξ) : Circle) • ((κ z : ℝ) : ℂ) =
      ∫ z : E, (𝐞 (inner ℝ z ξ) : Circle) • ((κ z : ℝ) : ℂ) := by
    rw [← h2]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [heven z]
  rw [h3]
  simp only [Circle.smul_def, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have : (𝐞 (-inner ℝ (x - z) ξ) : Circle) = 𝐞 (-inner ℝ x ξ) * 𝐞 (inner ℝ z ξ) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    rw [inner_sub_left]
    ring
  simp only [sub_sub_cancel, this, Circle.coe_mul, mul_assoc]

/-- `F = conj Z · J^s κ`: all moments are integrable. -/
theorem sgmol_moments {κ : E → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hc : HasCompactSupport κ) {Z : E → ℂ}
    (hZ : MemLp Z 2 volume) (s : ℝ) (n : ℕ) :
    Integrable (fun ξ : E ↦ ‖ξ‖ ^ n * ‖starRingEnd ℂ (Z ξ) * sgmolJ s κ ξ‖) volume := by
  have hZc : MemLp (fun ξ ↦ starRingEnd ℂ (Z ξ)) 2 volume := hZ.star
  have h := (hZc.integrable_mul (sgmol_memLp_fourier hκ hc n s)).norm
  refine h.congr (.of_forall fun ξ ↦ ?_)
  have hw : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by positivity
  simp only [sgmolJ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, Complex.norm_conj,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg ξ) n) hw), Pi.mul_apply]
  ring

/-- `x ↦ Re 𝓕F(x)` is smooth. -/
theorem sgmol_contDiff_fourier {κ : E → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hc : HasCompactSupport κ)
    {Z : E → ℂ} (hZ : MemLp Z 2 volume) (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ (𝓕 (fun ξ : E ↦ starRingEnd ℂ (Z ξ) * sgmolJ s κ ξ) x).re) :=
  Complex.reCLM.contDiff.comp (Real.contDiff_fourier fun n _ ↦ sgmol_moments hκ hc hZ s n)

/-- `𝓕(∂_w g)(ξ) = 2πi ⟨ξ, w⟩ 𝓕g(ξ)` for a test function `g`. -/
theorem sgmol_fourier_fderiv {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g)
    (w ξ : E) :
    𝓕 (fun y : E ↦ ((fderiv ℝ g y w : ℝ) : ℂ)) ξ =
      (2 * Real.pi * Complex.I * (inner ℝ ξ w : ℝ)) * 𝓕 (fun y : E ↦ (g y : ℂ)) ξ := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ (g y : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  have hfc : HasCompactSupport (fun y : E ↦ (g y : ℂ)) := hc.comp_left Complex.ofReal_zero
  have hdf : ∀ y, fderiv ℝ (fun y : E ↦ (g y : ℂ)) y w = ((fderiv ℝ g y w : ℝ) : ℂ) := fun y ↦ by
    have := (Complex.ofRealCLM.hasFDerivAt.comp y
      ((hg.differentiable (by simp)) y).hasFDerivAt)
    rw [show (fun y : E ↦ (g y : ℂ)) = Complex.ofRealCLM ∘ g from rfl, this.fderiv]
    rfl
  have hint : Integrable (fderiv ℝ (fun y : E ↦ (g y : ℂ))) volume :=
    (hf.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hfc.fderiv (𝕜 := ℝ))
  have hI : Integrable (fun y : E ↦ (g y : ℂ)) := hf.continuous.integrable_of_hasCompactSupport hfc
  have h1 := Real.fourier_fderiv hI (hf.differentiable (by simp)) hint
  have h3 := congrArg (fun L ↦ L ξ w) h1
  simp only [VectorFourier.fourierSMulRight_apply] at h3
  rw [Real.fourier_continuousLinearMap_apply hint] at h3
  simp only [hdf] at h3
  rw [h3]
  simp
  rw [innerSL_apply_apply]
  ring

/-- `T(κ(x - ·)) = Re 𝓕F(x)` wherever `κ(x - ·)` is in the domain of `T`. -/
theorem sgmol_apply_eq {κ : E → ℝ} (heven : ∀ x, κ (-x) = κ x) {s : ℝ} {O : Set E}
    {T : (E → ℝ) → ℝ} {Z : E → ℂ}
    (hrep : ∀ f ∈ SgmolTest O, T f = (∫ ξ, starRingEnd ℂ (Z ξ) * sgmolJ s f ξ).re) {x : E}
    (hx : (fun y ↦ κ (x - y)) ∈ SgmolTest O) :
    T (fun y ↦ κ (x - y)) = (𝓕 (fun ξ : E ↦ starRingEnd ℂ (Z ξ) * sgmolJ s κ ξ) x).re := by
  rw [hrep _ hx]
  congr 1
  rw [Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [sgmolJ, sgmol_fourier_shift heven, Circle.smul_def, smul_eq_mul, real_inner_comm]
  ring

/-- The translate-reflection `y ↦ ∂_w κ(x - y)` is `-∂_w` of `y ↦ κ(x - y)`. -/
theorem sgmol_fderiv_shift {κ : E → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (x w y : E) :
    fderiv ℝ (fun y : E ↦ κ (x - y)) y w = -fderiv ℝ κ (x - y) w := by
  have h := ((hκ.differentiable (by simp)) (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
  rw [show (fun y : E ↦ κ (x - y)) = κ ∘ fun y ↦ x - y from rfl, h.fderiv]
  simp

/-- `y ↦ ∂_w κ(x - y)` is a test function in `O` whenever `κ(x - ·)` is. -/
theorem sgmol_deriv_mem {κ : E → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) {O : Set E} {x : E}
    (hx : (fun y ↦ κ (x - y)) ∈ SgmolTest O) (w : E) :
    (fun y ↦ fderiv ℝ κ (x - y) w) ∈ SgmolTest O := by
  have hΨ : (fun y ↦ fderiv ℝ κ (x - y) w) = fun y ↦ -fderiv ℝ (fun y : E ↦ κ (x - y)) y w := by
    funext y
    rw [sgmol_fderiv_shift hκ, neg_neg]
  rw [hΨ]
  refine ⟨ContDiff.neg ((hx.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const),
    (hx.2.1.fderiv_apply ℝ w).comp_left neg_zero, ?_⟩
  refine (tsupport_comp_subset neg_zero _).trans ?_
  exact (tsupport_fderiv_apply_subset ℝ w).trans hx.2.2

/-- `𝓕(y ↦ ∂_w κ(x - y))(ξ) = -2πi ⟨ξ, w⟩ e(-⟨x, ξ⟩) 𝓕κ(ξ)`. -/
theorem sgmol_fourier_deriv_shift {κ : E → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (heven : ∀ x, κ (-x) = κ x)
    {O : Set E} {x : E} (hx : (fun y ↦ κ (x - y)) ∈ SgmolTest O) (w ξ : E) :
    𝓕 (fun y : E ↦ ((fderiv ℝ κ (x - y) w : ℝ) : ℂ)) ξ =
      -(2 * Real.pi * Complex.I * (inner ℝ ξ w : ℝ)) *
        ((𝐞 (-inner ℝ x ξ) : Circle) • 𝓕 (fun y : E ↦ ((κ y : ℝ) : ℂ)) ξ) := by
  have h1 : (fun y : E ↦ ((fderiv ℝ κ (x - y) w : ℝ) : ℂ)) =
      fun y ↦ -((fderiv ℝ (fun y : E ↦ κ (x - y)) y w : ℝ) : ℂ) := by
    funext y
    rw [sgmol_fderiv_shift hκ]
    push_cast
    ring
  have h2 : 𝓕 (fun y : E ↦ -((fderiv ℝ (fun y : E ↦ κ (x - y)) y w : ℝ) : ℂ)) ξ =
      -𝓕 (fun y : E ↦ ((fderiv ℝ (fun y : E ↦ κ (x - y)) y w : ℝ) : ℂ)) ξ := by
    simp only [Real.fourier_eq, smul_neg, integral_neg]
  rw [h1, h2, sgmol_fourier_fderiv hx.1 hx.2.1, sgmol_fourier_shift heven]
  ring

/-- **The derivative of `x ↦ T(κ(x - ·))`** is `T(∂_w κ(x - ·))`. -/
theorem sgmol_fderiv_apply {κ : E → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hc : HasCompactSupport κ)
    (heven : ∀ x, κ (-x) = κ x) {s : ℝ} {O : Set E} {T : (E → ℝ) → ℝ} {Z : E → ℂ}
    (hZ : MemLp Z 2 volume)
    (hrep : ∀ f ∈ SgmolTest O, T f = (∫ ξ, starRingEnd ℂ (Z ξ) * sgmolJ s f ξ).re) {x : E}
    (hx : (fun y ↦ κ (x - y)) ∈ SgmolTest O) (w : E) :
    fderiv ℝ (fun x : E ↦ (𝓕 (fun ξ : E ↦ starRingEnd ℂ (Z ξ) * sgmolJ s κ ξ) x).re) x w =
      T (fun y ↦ fderiv ℝ κ (x - y) w) := by
  set F : E → ℂ := fun ξ ↦ starRingEnd ℂ (Z ξ) * sgmolJ s κ ξ with hF
  have hF1 : Integrable (fun v : E ↦ ‖v‖ * ‖F v‖) volume := by
    have := sgmol_moments hκ hc hZ s 1
    simp only [pow_one] at this
    exact this
  have hF0 : Integrable F volume := by
    have hZc : MemLp (fun ξ ↦ starRingEnd ℂ (Z ξ)) 2 volume := hZ.star
    have := hZc.integrable_mul (sgmol_memLp_fourier hκ hc 0 s)
    refine this.congr (.of_forall fun ξ ↦ ?_)
    simp [hF, sgmolJ]
  have hint : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) F) volume := by
    refine (hF1.const_mul (2 * Real.pi * ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖)).mono'
      hF0.1.fourierSMulRight (.of_forall fun v ↦ ?_)
    refine (VectorFourier.norm_fourierSMulRight_le _ _ _).trans (le_of_eq ?_)
    ring
  have hD := Real.hasFDerivAt_fourier hF0 hF1 x
  have hre : HasFDerivAt (fun x : E ↦ (𝓕 F x).re)
      (Complex.reCLM.comp (𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) F) x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hD
  rw [hre.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
  rw [Real.fourier_continuousLinearMap_apply hint, hrep _ (sgmol_deriv_mem hκ hx w), Real.fourier_eq]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [sgmolJ, sgmol_fourier_deriv_shift hκ heven hx, VectorFourier.fourierSMulRight_apply,
    Circle.smul_def, smul_eq_mul, real_inner_comm, hF]
  have hcm : (inner ℝ ξ w : ℝ) = inner ℝ w ξ := real_inner_comm _ _
  simp only [Complex.real_smul]
  rw [innerSL_apply_apply, hcm]
  ring

end IntermittentField
