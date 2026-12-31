module

public import IntermittentField.Second.Spectrum.Basic

import AnomalousScaling.Prelim.Defs.Rotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Fourier transform of the covariance of one shell (`sections/10-second.tex:91-95`)
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Metric Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- `K̂_{ab,lc}(p) = ∫ e^{-ip·z} 𝖪_{ab,lc}(z) dz` (`sections/10-second.tex:92`), as the real number
`∫ cos(p·z) 𝖪_{ab,lc}(z) dz`; `sospec_fourier_eq` shows that it is the (complex) Fourier integral. -/
@[expose] noncomputable def sospecKhat (μ₀ : Measure (ShellField d)) (a b l c : Fin d)
    (p : Vec d) : ℝ :=
  ∫ z, Real.cos (p ⬝ᵥ z) * sospecK μ₀ a b l c z

theorem sospec_map_orth {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Measure.map (Matrix.toLin' R) (volume : Measure (Vec d)) = volume := by
  have h2 : R.det * R.det = 1 := by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).1 hR)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hdet : R.det ≠ 0 := left_ne_zero_of_mul_eq_one h2
  have habs : |R.det⁻¹| = 1 := by
    have : |R.det| * |R.det| = 1 := by rw [← abs_mul, h2, abs_one]
    rw [abs_inv]
    have h0 := abs_nonneg R.det
    have : |R.det| = 1 := by nlinarith
    rw [this, inv_one]
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
  rwa [habs, ENNReal.ofReal_one, one_smul] at hmap

theorem sospec_integral_orth {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {f : Vec d → ℝ} (hf : Continuous f) : ∫ w, f (R.mulVec w) = ∫ z, f z := by
  have hm : Measurable (Matrix.toLin' R) :=
    (Matrix.toLin' R).continuous_of_finiteDimensional.measurable
  have := integral_map (μ := volume) hm.aemeasurable (f := f) (by
    rw [sospec_map_orth hR]; exact hf.aestronglyMeasurable)
  rw [sospec_map_orth hR] at this
  simpa using this.symm

theorem sospec_integrable_orth {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {f : Vec d → ℝ} (hf : Continuous f) (hi : Integrable f) : Integrable fun w ↦ f (R.mulVec w) := by
  have hm : Measurable (Matrix.toLin' R) :=
    (Matrix.toLin' R).continuous_of_finiteDimensional.measurable
  have := (integrable_map_measure (μ := volume) (f := Matrix.toLin' R) (g := f) (by
    rw [sospec_map_orth hR]; exact hf.aestronglyMeasurable) hm.aemeasurable).1 (by
    rw [sospec_map_orth hR]; exact hi)
  simpa [Function.comp_def] using this

theorem sospec_dot_orth {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (p z : Vec d) :
    (matTranspose R).mulVec p ⬝ᵥ (matTranspose R).mulVec z = p ⬝ᵥ z := by
  have h := (Matrix.mem_orthogonalGroup_iff _ _).1 hR
  simp only [matTranspose]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, h,
    Matrix.one_mulVec]

variable {M : ABKModel d} {μ₀ : Measure (ShellField d)}
  (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
include hlaw

theorem sospec_integrable_mul_K (hs : PointRangeDependence M) (a b l c : Fin d) {φ : Vec d → ℝ}
    (hφ : Continuous φ) : Integrable (fun z ↦ φ z * sospecK μ₀ a b l c z) :=
  (hφ.mul (sospec_K_continuous hlaw a b l c)).integrable_of_hasCompactSupport
    ((sospec_K_compactSupport hlaw hs a b l c).mul_left)

/-- `K̂` is real: the Fourier integral of the even function `𝖪` equals `K̂` (`sections/10-second.tex:92`). -/
theorem sospec_fourier_eq (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (a b l c : Fin d) (p : Vec d) :
    ∫ z, Complex.exp (-((p ⬝ᵥ z : ℝ) : ℂ) * Complex.I) * (sospecK μ₀ a b l c z : ℂ) =
      (sospecKhat μ₀ a b l c p : ℂ) := by
  have hc := sospec_integrable_mul_K hlaw hs a b l c (φ := fun z ↦ Real.cos (p ⬝ᵥ z))
    (Real.continuous_cos.comp (continuous_const.dotProduct continuous_id))
  have hsn := sospec_integrable_mul_K hlaw hs a b l c (φ := fun z ↦ Real.sin (p ⬝ᵥ z))
    (Real.continuous_sin.comp (continuous_const.dotProduct continuous_id))
  have h0 : ∫ z, Real.sin (p ⬝ᵥ z) * sospecK μ₀ a b l c z = 0 := by
    have := integral_neg_eq_self (fun z : Vec d ↦ Real.sin (p ⬝ᵥ z) * sospecK μ₀ a b l c z) volume
    simp only [dotProduct_neg, Real.sin_neg, sospec_K_neg hlaw hR, neg_mul, integral_neg] at this
    linarith
  have : ∀ z, Complex.exp (-((p ⬝ᵥ z : ℝ) : ℂ) * Complex.I) * (sospecK μ₀ a b l c z : ℂ) =
      ((Real.cos (p ⬝ᵥ z) * sospecK μ₀ a b l c z : ℝ) : ℂ) -
        ((Real.sin (p ⬝ᵥ z) * sospecK μ₀ a b l c z : ℝ) : ℂ) * Complex.I := by
    intro z
    rw [Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  simp only [this]
  rw [integral_sub (hc.ofReal) (hsn.ofReal.mul_const _), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, h0]
  simp [sospecKhat]


omit hlaw in
theorem sospec_Khat_skew_left (μ₀ : Measure (ShellField d)) (a b l c : Fin d) (p : Vec d) :
    sospecKhat μ₀ b a l c p = - sospecKhat μ₀ a b l c p := by
  unfold sospecKhat
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  show _ * _ = - (_ * _)
  rw [sospec_K_skew_left]; ring


theorem sospec_Khat_swap (hR : IsRotationInvariant M) (a b l c : Fin d) (p : Vec d) :
    sospecKhat μ₀ l c a b p = sospecKhat μ₀ a b l c p := by
  simp only [sospecKhat, sospec_K_swap hlaw hR]


/-- The `O(d)`-equivariance of `K̂`: `K̂(p) = (R⊗R⊗R⊗R) K̂(Rᵀp)`. -/
theorem sospec_Khat_rot (hs : PointRangeDependence M) (hR : IsRotationInvariant M) {R : Mat d}
    (hRo : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (a b l c : Fin d) (p : Vec d) :
    sospecKhat μ₀ a b l c p = ∑ a', ∑ b', ∑ l', ∑ c', R a a' * R b b' * R l l' * R c c' *
      sospecKhat μ₀ a' b' l' c' ((matTranspose R).mulVec p) := by
  have hRt := orthogonal_transpose_mem hRo
  let q : Vec d := (matTranspose R).mulVec p
  have hcont : ∀ a b l c, Continuous fun w ↦ Real.cos (q ⬝ᵥ w) * sospecK μ₀ a b l c w :=
    fun a b l c ↦ (Real.continuous_cos.comp (continuous_const.dotProduct continuous_id)).mul
      (sospec_K_continuous hlaw a b l c)
  have hpt : ∀ z, Real.cos (p ⬝ᵥ z) * sospecK μ₀ a b l c z = ∑ a', ∑ b', ∑ l', ∑ c',
      R a a' * R b b' * R l l' * R c c' *
        (Real.cos (q ⬝ᵥ (matTranspose R).mulVec z) *
          sospecK μ₀ a' b' l' c' ((matTranspose R).mulVec z)) := by
    intro z
    rw [sospec_K_rot hlaw hR hRo a b l c z, Finset.mul_sum]
    simp only [Finset.mul_sum, q, sospec_dot_orth hRo]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    ring
  unfold sospecKhat
  simp only [hpt]
  rw [sospec_integral_sum4 fun a' b' l' c' ↦ ((sospec_integrable_orth hRt (hcont a' b' l' c')
    (sospec_integrable_mul_K hlaw hs a' b' l' c' (φ := fun w ↦ Real.cos (q ⬝ᵥ w))
      (Real.continuous_cos.comp (continuous_const.dotProduct continuous_id)))).const_mul _)]
  refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦
    Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [integral_const_mul, sospec_integral_orth hRt (hcont a' b' l' c')]

end IntermittentField
