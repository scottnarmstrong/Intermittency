module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! # The Bessel kernel `G_{2s}`

The Bessel kernel is defined by subordination to the heat kernel
`p_u(z) = (4πu)^{-d/2} e^{-|z|²/(4u)}`:
`G_{2s}(z) = Γ(s)⁻¹ ∫_0^∞ u^{s-1} e^{-u} p_u(z) du`.
With Mathlib's Fourier transform, `𝓕 G_{2s}(ξ) = (1 + 4π²|ξ|²)^{-s}`: this is the weight of the
`H^{-s}` norm (`01-statements.tex:12`). -/

public section

open MeasureTheory Real Set FourierTransform
open scoped RealInnerProductSpace

namespace MatrixChaos

variable {d : ℕ}

/-- The heat kernel `p_u(z) = (4πu)^{-d/2} e^{-|z|²/(4u)}` on `ℝ^d`. -/
@[expose] noncomputable def besselHeat (d : ℕ) (u : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (4 * π * u) ^ (-((d : ℝ) / 2)) * rexp (-(‖z‖ ^ 2 / (4 * u)))

/-- The Bessel kernel `G_{2s}`, by the subordination integral, normalized (for `0 < s`) so that
`𝓕 G_{2s} = (1 + 4π²|ξ|²)^{-s}`. The absolute value on `Γ(s)` only matters for `s ≤ 0`, where the
kernel has no meaning; it keeps `besselKernel_nonneg` free of hypotheses. At `z = 0` with
`2s ≤ d` the integral diverges and the value is the junk value `0`. -/
noncomputable def besselKernel (d : ℕ) (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |Gamma s|⁻¹ * ∫ u in Ioi 0, u ^ (s - 1) * rexp (-u) * besselHeat d u z

/-- The subordination formula for the Bessel kernel. -/
theorem besselKernel_eq {s : ℝ} (hs : 0 < s) (z : EuclideanSpace ℝ (Fin d)) :
    besselKernel d s z =
      (Gamma s)⁻¹ * ∫ u in Ioi 0, u ^ (s - 1) * rexp (-u) * besselHeat d u z := by
  rw [besselKernel, abs_of_pos (Gamma_pos_of_pos hs)]

/-- The heat kernel is nonnegative for nonnegative times. -/
theorem besselHeat_nonneg {u : ℝ} (hu : 0 ≤ u) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ besselHeat d u z := by
  unfold besselHeat
  positivity

/-- The heat kernel is even. -/
theorem besselHeat_neg (u : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    besselHeat d u (-z) = besselHeat d u z := by
  rw [besselHeat, besselHeat, norm_neg]

/-- Joint measurability of the heat kernel. -/
@[fun_prop]
theorem measurable_besselHeat :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => besselHeat d p.1 p.2) := by
  unfold besselHeat
  fun_prop

/-- The Bessel kernel is nonnegative. -/
theorem besselKernel_nonneg (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ besselKernel d s z :=
  mul_nonneg (by positivity) <| setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) =>
    mul_nonneg (mul_nonneg (rpow_nonneg hu.le _) (exp_pos _).le) (besselHeat_nonneg hu.le z)

/-- The Bessel kernel is even. -/
theorem besselKernel_neg (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    besselKernel d s (-z) = besselKernel d s z := by
  simp only [besselKernel, besselHeat_neg]

/-- The Bessel kernel is measurable. -/
@[fun_prop]
theorem measurable_besselKernel (s : ℝ) : Measurable (besselKernel d s) := by
  have h : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      p.2 ^ (s - 1) * rexp (-p.2) * besselHeat d p.2 p.1) := by
    unfold besselHeat; fun_prop
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))).measurable.const_mul _

/-- The Gaussian `e^{-b|v|²}` on `ℝ^d` is integrable. -/
theorem integrable_besselGaussian {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) => rexp (-b * ‖v‖ ^ 2)) :=
  Integrable.of_integral_ne_zero <| by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
    exact (rpow_pos_of_pos (div_pos pi_pos hb) _).ne'

private lemma besselHeat_eq_exp (u : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    besselHeat d u z = (4 * π * u) ^ (-((d : ℝ) / 2)) * rexp (-(1 / (4 * u)) * ‖z‖ ^ 2) := by
  rw [besselHeat]; ring_nf

/-- The heat kernel is integrable in space. -/
theorem integrable_besselHeat {u : ℝ} (hu : 0 < u) : Integrable (besselHeat d u) := by
  simp_rw [funext (besselHeat_eq_exp u)]
  exact (integrable_besselGaussian (by positivity)).const_mul _

/-- The heat kernel has mass one. -/
theorem integral_besselHeat {u : ℝ} (hu : 0 < u) : ∫ z, besselHeat d u z = 1 := by
  simp_rw [besselHeat_eq_exp u, integral_const_mul]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), finrank_euclideanSpace_fin,
    show π / (1 / (4 * u)) = 4 * π * u by field_simp,
    ← rpow_add (by positivity), neg_add_cancel, rpow_zero]


/-- Fourier inversion for the heat kernel: `p_u` is the Fourier transform of `e^{-4π²u|ξ|²}`. -/
theorem fourier_exp_eq_besselHeat {u : ℝ} (hu : 0 < u) (v : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun ξ : EuclideanSpace ℝ (Fin d) => (rexp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℂ)) v =
      (besselHeat d u v : ℂ) := by
  have hb : (0 : ℝ) < 4 * π ^ 2 * u := by positivity
  have h := fourier_gaussian_innerProductSpace (b := ((4 * π ^ 2 * u : ℝ) : ℂ))
    (by rwa [Complex.ofReal_re]) v
  have e : (fun ξ : EuclideanSpace ℝ (Fin d) => (rexp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℂ)) =
      fun ξ => Complex.exp (-((4 * π ^ 2 * u : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
    funext ξ
    simp
  have h1 : (π : ℂ) / ((4 * π ^ 2 * u : ℝ) : ℂ) = (((4 * π * u)⁻¹ : ℝ) : ℂ) := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
    push_cast; field_simp
  have h2 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) / 2 : ℂ) = (((d : ℝ) / 2 : ℝ) : ℂ) := by
    simp
  have h3 : -(π : ℂ) ^ 2 * (‖v‖ : ℂ) ^ 2 / ((4 * π ^ 2 * u : ℝ) : ℂ) =
      ((-(‖v‖ ^ 2 / (4 * u)) : ℝ) : ℂ) := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
    push_cast; field_simp
  rw [e, h, h1, h2, h3, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, besselHeat, inv_rpow (by positivity), rpow_neg (by positivity)]

/-- The subordination integrand `u^{s-1} e^{-u} p_u(z)` is integrable in `(u, z)`. -/
theorem integrable_prod_besselHeat {s : ℝ} (hs : 0 < s) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        p.1 ^ (s - 1) * rexp (-p.1) * besselHeat d p.1 p.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have h : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      p.1 ^ (s - 1) * rexp (-p.1) * besselHeat d p.1 p.2) := by fun_prop
  refine (integrable_prod_iff h.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact (integrable_besselHeat hu).const_mul _
  · refine (GammaIntegral_convergent hs).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have : ∀ z : EuclideanSpace ℝ (Fin d), ‖u ^ (s - 1) * rexp (-u) * besselHeat d u z‖ =
        u ^ (s - 1) * rexp (-u) * besselHeat d u z := fun z =>
      norm_of_nonneg <| mul_nonneg (mul_nonneg (rpow_nonneg hu.le _) (exp_pos _).le)
        (besselHeat_nonneg hu.le z)
    simp only [this]
    rw [integral_const_mul, integral_besselHeat hu, mul_one, mul_comm]

/-- The Bessel kernel is integrable. -/
theorem integrable_besselKernel {s : ℝ} (hs : 0 < s) : Integrable (besselKernel d s) :=
  (integrable_prod_besselHeat hs).integral_prod_right.const_mul _


end MatrixChaos
