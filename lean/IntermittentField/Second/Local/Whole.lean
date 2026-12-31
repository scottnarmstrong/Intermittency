module

public import IntermittentField.Second.Local.Spectral
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import AnomalousScaling.Root.Near.Radius

/-! # The profiles of the whole space (`sections/10-second.tex:110-114`)

The transforms (e.second.fourier) are integrable, so `𝖩^∞_s`, `𝖴^∞_s` and `𝖶^∞_s` are bounded and
continuous; `(𝖶^∞_s)_{ab} = ∂_a 𝖴^{∞,b}_s` and `-Δ𝖴^∞_s = ∇·𝖩^∞_s`. They scale in `s`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Matrix Real
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ} {M : ABKModel d} {μ₀ : Measure (ShellField d)}
  (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
include hlaw

theorem soloc_f_integrable (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) : Integrable (soloc_f μ₀ hd s) := by
  refine (((soloc_f_one_integrable hlaw hs hR hd).comp_smul hs0.ne').const_mul (s ^ d)).congr
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have h : Book.Ch02.vecNorm (s • p) = s * Book.Ch02.vecNorm p := by
    unfold Book.Ch02.vecNorm
    rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hs0.le]
  simp [soloc_f, h]

theorem soloc_f_div_integrable (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) :
    Integrable fun p ↦ soloc_f μ₀ hd s p / Book.Ch02.vecNorm p :=
  soloc_div_integrable hd (soloc_f_continuous hlaw hs hd s) (soloc_f_integrable hlaw hs hR hd hs0)

theorem soloc_Jhat_abs_le (hs : PointRangeDependence M) (hd : 2 ≤ d) (k e : Fin d) {s : ℝ}
    (hs0 : 0 ≤ s) (p : Vec d) (a b : Fin d) :
    |soloc_Jhat μ₀ hd k e s p a b| ≤ 2 * soloc_f μ₀ hd s p := by
  have hf := soloc_f_nonneg hlaw hs hd hs0 p
  have h1 : ∀ (i : Fin d) (P : Prop) [Decidable P],
      |soloc_n p i * (if P then 1 else 0)| ≤ 1 := by
    intro i P _
    split_ifs <;> simp [soloc_n_abs_le]
  have h2 : |soloc_n p a * (if b = e then 1 else 0) -
      (if a = e then 1 else 0) * soloc_n p b| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [mul_comm (if a = e then (1 : ℝ) else 0)]
    linarith [h1 a (b = e), h1 b (a = e)]
  rw [soloc_Jhat, abs_mul, abs_mul, abs_neg, abs_of_nonneg hf]
  refine mul_le_mul_of_nonneg_right ?_ hf
  exact (mul_le_mul (soloc_n_abs_le p k) h2 (abs_nonneg _) zero_le_one).trans (one_mul 2).le

theorem soloc_What_abs_le (hs : PointRangeDependence M) (hd : 2 ≤ d) (k e : Fin d) {s : ℝ}
    (hs0 : 0 ≤ s) (p : Vec d) (a b : Fin d) :
    |soloc_What μ₀ hd k e s p a b| ≤ 2 * soloc_f μ₀ hd s p := by
  have hf := soloc_f_nonneg hlaw hs hd hs0 p
  rw [soloc_What, abs_mul, abs_mul, abs_mul, abs_of_nonneg hf]
  refine mul_le_mul_of_nonneg_right ?_ hf
  have h : |soloc_n p k| * |soloc_n p a| ≤ 1 :=
    (mul_le_mul (soloc_n_abs_le p k) (soloc_n_abs_le p a) (abs_nonneg _) zero_le_one).trans
      (one_mul 1).le
  exact (mul_le_mul h (soloc_perp_abs_le e p b) (abs_nonneg _) zero_le_one).trans (one_mul 2).le

theorem soloc_Uhat_abs_le (hs : PointRangeDependence M) (hd : 2 ≤ d) (k e : Fin d) {s : ℝ}
    (hs0 : 0 ≤ s) (p : Vec d) (b : Fin d) :
    |soloc_Uhat μ₀ hd k e s p b| ≤ 2 * (soloc_f μ₀ hd s p / Book.Ch02.vecNorm p) := by
  have hf := soloc_f_nonneg hlaw hs hd hs0 p
  have h0 : 0 ≤ Book.Ch02.vecNorm p := (norm_nonneg _).trans (sospec_norm_le_vecNorm p)
  have e1 : soloc_Uhat μ₀ hd k e s p b =
      soloc_n p k * soloc_perp e p b * (soloc_f μ₀ hd s p / Book.Ch02.vecNorm p) := by
    rw [soloc_Uhat, soloc_n]; ring
  rw [e1, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hf h0)]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hf h0)
  exact (mul_le_mul (soloc_n_abs_le p k) (soloc_perp_abs_le e p b) (abs_nonneg _)
    zero_le_one).trans (one_mul 2).le

omit hlaw in
theorem soloc_mul_Uhat (hd : 2 ≤ d) (k e : Fin d) (s : ℝ) (p : Vec d) (a b : Fin d) :
    p a * soloc_Uhat μ₀ hd k e s p b = soloc_What μ₀ hd k e s p a b := by
  simp only [soloc_Uhat, soloc_What, soloc_n]
  ring

theorem soloc_Jhat_integrable (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) (k e : Fin d) {s : ℝ} (hs0 : 0 < s) (a b : Fin d) :
    Integrable fun p ↦ soloc_Jhat μ₀ hd k e s p a b := by
  have hf := (soloc_f_continuous hlaw hs hd s).measurable
  have hn := soloc_n_measurable (d := d)
  refine ((soloc_f_integrable hlaw hs hR hd hs0).const_mul 2).mono' ?_
    (Filter.Eventually.of_forall (soloc_Jhat_abs_le hlaw hs hd k e hs0.le · a b))
  exact (((hn k).neg.mul (((hn a).mul_const _).sub ((hn b).const_mul _))).mul hf
    ).aestronglyMeasurable

theorem soloc_What_integrable (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) (k e : Fin d) {s : ℝ} (hs0 : 0 < s) (a b : Fin d) :
    Integrable fun p ↦ soloc_What μ₀ hd k e s p a b := by
  have hf := (soloc_f_continuous hlaw hs hd s).measurable
  have hn := soloc_n_measurable (d := d)
  refine ((soloc_f_integrable hlaw hs hR hd hs0).const_mul 2).mono' ?_
    (Filter.Eventually.of_forall (soloc_What_abs_le hlaw hs hd k e hs0.le · a b))
  exact ((((hn k).mul (hn a)).mul (measurable_const.sub ((hn e).mul (hn b)))).mul hf
    ).aestronglyMeasurable

theorem soloc_Uhat_integrable (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) (k e : Fin d) {s : ℝ} (hs0 : 0 < s) (b : Fin d) :
    Integrable fun p ↦ soloc_Uhat μ₀ hd k e s p b := by
  have hf := (soloc_f_continuous hlaw hs hd s).measurable
  have hn := soloc_n_measurable (d := d)
  refine ((soloc_f_div_integrable hlaw hs hR hd hs0).const_mul 2).mono' ?_
    (Filter.Eventually.of_forall (soloc_Uhat_abs_le hlaw hs hd k e hs0.le · b))
  exact ((((measurable_pi_apply k).div (Root.rootNear_continuous_vecNorm.measurable.pow_const 2)).mul
    (measurable_const.sub ((hn e).mul (hn b)))).mul hf).aestronglyMeasurable

omit hlaw in
private theorem soloc_scale_integral (z : Vec d) {s : ℝ} (hs0 : 0 < s) (φ : ℝ → ℝ)
    (g : Vec d → ℝ) :
    ∫ p : Vec d, φ (p ⬝ᵥ z) * (s ^ d * g (s • p)) =
      ∫ p : Vec d, φ (p ⬝ᵥ (s⁻¹ • z)) * g p := by
  have h := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Vec d)))
    (fun p : Vec d ↦ φ (p ⬝ᵥ (s⁻¹ • z)) * g p) s (hR := hs0.le)
  rw [Module.finrank_fin_fun, smul_eq_mul] at h
  have e : ∀ p : Vec d, φ (p ⬝ᵥ z) * (s ^ d * g (s • p)) =
      s ^ d * (φ ((s • p) ⬝ᵥ (s⁻¹ • z)) * g (s • p)) := by
    intro p
    rw [smul_dotProduct, dotProduct_smul, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
    ring
  simp only [e]
  rw [integral_const_mul, h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs0.ne'), one_mul]

omit hlaw in
private theorem soloc_smul_vecNorm {s : ℝ} (hs0 : 0 < s) (p : Vec d) :
    Book.Ch02.vecNorm (s • p) = s * Book.Ch02.vecNorm p := by
  unfold Book.Ch02.vecNorm
  rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hs0.le]

omit hlaw in
private theorem soloc_n_smul {s : ℝ} (hs0 : 0 < s) (p : Vec d) (i : Fin d) :
    soloc_n (s • p) i = soloc_n p i := by
  rw [soloc_n, soloc_n, soloc_smul_vecNorm hs0, Pi.smul_apply, smul_eq_mul,
    mul_div_mul_left _ _ hs0.ne']

omit hlaw in
/-- Scaling of the profiles of the whole space: `𝖩^∞_s(z) = 𝖩^∞_1(z/s)`, `𝖶^∞_s(z) = 𝖶^∞_1(z/s)`
and `𝖴^∞_s(z) = s 𝖴^∞_1(z/s)`. -/
theorem soloc_inf_scale (hd : 2 ≤ d) (k e : Fin d) {s : ℝ} (hs0 : 0 < s) (z : Vec d) :
    soloc_Jinf μ₀ hd k e s z = soloc_Jinf μ₀ hd k e 1 (s⁻¹ • z) ∧
    soloc_Winf μ₀ hd k e s z = soloc_Winf μ₀ hd k e 1 (s⁻¹ • z) ∧
    soloc_Uinf μ₀ hd k e s z = s • soloc_Uinf μ₀ hd k e 1 (s⁻¹ • z) := by
  have hf : ∀ p : Vec d, soloc_f μ₀ hd s p = s ^ d * soloc_f μ₀ hd 1 (s • p) := by
    intro p
    simp [soloc_f, soloc_smul_vecNorm hs0]
  have hJ : ∀ (p : Vec d) a b, soloc_Jhat μ₀ hd k e s p a b =
      s ^ d * soloc_Jhat μ₀ hd k e 1 (s • p) a b := by
    intro p a b
    simp only [soloc_Jhat, soloc_n_smul hs0, hf]
    ring
  have hW : ∀ (p : Vec d) a b, soloc_What μ₀ hd k e s p a b =
      s ^ d * soloc_What μ₀ hd k e 1 (s • p) a b := by
    intro p a b
    simp only [soloc_What, soloc_perp, soloc_n_smul hs0, hf]
    ring
  have hU : ∀ (p : Vec d) b, soloc_Uhat μ₀ hd k e s p b =
      s * (s ^ d * soloc_Uhat μ₀ hd k e 1 (s • p) b) := by
    intro p b
    simp only [soloc_Uhat, soloc_perp, soloc_n_smul hs0, hf, soloc_smul_vecNorm hs0,
      Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne (Book.Ch02.vecNorm p) 0 with h | h
    · simp [h]
    · field_simp
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    simp only [soloc_Jinf, Matrix.of_apply, hJ]
    rw [soloc_scale_integral z hs0 Real.cos (fun p ↦ soloc_Jhat μ₀ hd k e 1 p a b)]
  · ext a b
    simp only [soloc_Winf, Matrix.of_apply, hW]
    rw [soloc_scale_integral z hs0 Real.cos (fun p ↦ soloc_What μ₀ hd k e 1 p a b)]
  · funext b
    simp only [soloc_Uinf, Pi.smul_apply, smul_eq_mul, hU]
    have ec : ∀ p : Vec d, Real.sin (p ⬝ᵥ z) *
        (s * (s ^ d * soloc_Uhat μ₀ hd k e 1 (s • p) b)) =
        s * (Real.sin (p ⬝ᵥ z) * (s ^ d * soloc_Uhat μ₀ hd k e 1 (s • p) b)) :=
      fun p ↦ by ring
    simp only [ec]
    rw [integral_const_mul,
      soloc_scale_integral z hs0 Real.sin (fun p ↦ soloc_Uhat μ₀ hd k e 1 p b)]
    ring

omit hlaw in
private theorem soloc_cos_integrable {g : Vec d → ℝ} (hg : Integrable g) (z : Vec d) :
    Integrable fun p : Vec d ↦ Real.cos (p ⬝ᵥ z) * g p := by
  refine hg.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun p ↦ by
    simpa using Real.abs_cos_le_one _)
  exact (Real.continuous_cos.comp (by unfold dotProduct; fun_prop :
    Continuous fun p : Vec d ↦ p ⬝ᵥ z)).aestronglyMeasurable

omit hlaw in
private theorem soloc_trig_continuous {g : Vec d → ℝ} (hg : Integrable g) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hφ1 : ∀ t, |φ t| ≤ 1) :
    Continuous fun z : Vec d ↦ ∫ p : Vec d, φ (p ⬝ᵥ z) * g p := by
  refine continuous_of_dominated (bound := fun p ↦ |g p|) (fun z ↦ ?_) (fun z ↦ ?_) hg.abs
    (Filter.Eventually.of_forall fun p ↦ ?_)
  · exact (hφ.comp (by unfold dotProduct; fun_prop :
      Continuous fun p : Vec d ↦ p ⬝ᵥ z)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hφ1 _)
  · exact (hφ.comp (by unfold dotProduct; fun_prop)).mul continuous_const

theorem soloc_inf_continuous (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) (k e : Fin d) {s : ℝ} (hs0 : 0 < s) (a b : Fin d) :
    Continuous (fun z ↦ soloc_Jinf μ₀ hd k e s z a b) ∧
    Continuous (fun z ↦ soloc_Winf μ₀ hd k e s z a b) ∧
    Continuous (fun z ↦ soloc_Uinf μ₀ hd k e s z b) := by
  refine ⟨?_, ?_, ?_⟩
  · exact continuous_const.mul (soloc_trig_continuous
      (soloc_Jhat_integrable hlaw hs hR hd k e hs0 a b) Real.continuous_cos Real.abs_cos_le_one)
  · exact continuous_const.mul (soloc_trig_continuous
      (soloc_What_integrable hlaw hs hR hd k e hs0 a b) Real.continuous_cos Real.abs_cos_le_one)
  · exact continuous_const.mul (soloc_trig_continuous
      (soloc_Uhat_integrable hlaw hs hR hd k e hs0 b) Real.continuous_sin Real.abs_sin_le_one)

omit hlaw in
/-- Differentiation of a sine transform under the integral sign. -/
private theorem soloc_sin_hasFDerivAt {g : Vec d → ℝ} (hg : Integrable g)
    (hpg : ∀ a, Integrable fun p : Vec d ↦ p a * g p) (z : Vec d) :
    HasFDerivAt (fun y : Vec d ↦ ∫ p : Vec d, Real.sin (p ⬝ᵥ y) * g p)
      (∑ a, (∫ p : Vec d, Real.cos (p ⬝ᵥ z) * (p a * g p)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a) z := by
  obtain ⟨P, hP⟩ : ∃ P : Fin d → (Vec d →L[ℝ] ℝ), P = fun a ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a := ⟨_, rfl⟩
  have hPa : ∀ a, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a = P a :=
    fun a ↦ by rw [hP]
  simp only [hPa]
  obtain ⟨F', hF'⟩ : ∃ F' : Vec d → Vec d → (Vec d →L[ℝ] ℝ), F' = fun y p ↦
      ∑ a, (Real.cos (p ⬝ᵥ y) * (p a * g p)) • P a := ⟨_, rfl⟩
  have hdot : ∀ y : Vec d, Continuous fun p : Vec d ↦ p ⬝ᵥ y := fun y ↦ by
    unfold dotProduct; fun_prop
  have hFm : ∀ y : Vec d, AEStronglyMeasurable (fun p : Vec d ↦ Real.sin (p ⬝ᵥ y) * g p) volume :=
    fun y ↦ (Real.continuous_sin.comp (hdot y)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hFi : Integrable fun p : Vec d ↦ Real.sin (p ⬝ᵥ z) * g p :=
    hg.bdd_mul (c := 1) (Real.continuous_sin.comp (hdot z)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by simpa using Real.abs_sin_le_one _)
  have hF'i : ∀ a, Integrable fun p : Vec d ↦ (Real.cos (p ⬝ᵥ z) * (p a * g p)) • P a := fun a ↦
    (soloc_cos_integrable (hpg a) z).smul_const _
  have hbound : ∀ p y : Vec d, ‖F' y p‖ ≤ ∑ a, |p a * g p| * ‖P a‖ := by
    intro p y
    simp only [hF']
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)) (norm_nonneg _)
  have hdiff : ∀ p y : Vec d,
      HasFDerivAt (fun y : Vec d ↦ Real.sin (p ⬝ᵥ y) * g p) (F' y p) y := by
    intro p y
    have h1 : HasFDerivAt (fun y : Vec d ↦ p ⬝ᵥ y) (∑ a, p a • P a) y := by
      refine (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ ?_)
      simp [dotProduct, ← hPa]
    refine (h1.sin.mul_const (g p)).congr_fderiv ?_
    simp only [hF', Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun a _ ↦ by congr 1; ring
  have hbi : Integrable fun p : Vec d ↦ ∑ a, |p a * g p| * ‖P a‖ :=
    integrable_finsetSum _ fun a _ ↦ (hpg a).abs.mul_const _
  have hF'm : AEStronglyMeasurable (F' z) (volume : Measure (Vec d)) := by
    rw [hF']
    exact Finset.aestronglyMeasurable_fun_sum _ fun a _ ↦ (hF'i a).aestronglyMeasurable
  have hb : ∀ᵐ p : Vec d, ∀ y ∈ (Set.univ : Set (Vec d)),
      ‖F' y p‖ ≤ ∑ a, |p a * g p| * ‖P a‖ :=
    Filter.Eventually.of_forall fun p y _ ↦ hbound p y
  have hdf : ∀ᵐ p : Vec d, ∀ y ∈ (Set.univ : Set (Vec d)),
      HasFDerivAt (fun y : Vec d ↦ Real.sin (p ⬝ᵥ y) * g p) (F' y p) y :=
    Filter.Eventually.of_forall fun p y _ ↦ hdiff p y
  have h : HasFDerivAt (fun y : Vec d ↦ ∫ p : Vec d, Real.sin (p ⬝ᵥ y) * g p)
      (∫ p : Vec d, F' z p) z :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := (volume : Measure (Vec d)))
      (F := fun (y p : Vec d) ↦ Real.sin (p ⬝ᵥ y) * g p) (F' := F')
      (bound := fun p ↦ ∑ a, |p a * g p| * ‖P a‖) (x₀ := z) (s := Set.univ)
      Filter.univ_mem (Filter.Eventually.of_forall hFm) hFi hF'm hb hbi hdf
  refine h.congr_fderiv ?_
  simp only [hF']
  rw [integral_finsetSum _ fun a _ ↦ hF'i a]
  exact Finset.sum_congr rfl fun a _ ↦ integral_smul_const _ _

/-- `(𝖶^∞_s)_{ab} = ∂_a 𝖴^{∞,b}_s`. -/
theorem soloc_Uinf_hasFDerivAt (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) (k e : Fin d) {s : ℝ} (hs0 : 0 < s) (b : Fin d) (z : Vec d) :
    HasFDerivAt (fun y ↦ soloc_Uinf μ₀ hd k e s y b)
      (∑ a, soloc_Winf μ₀ hd k e s z a b • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin d ↦ ℝ) a) z := by
  have h := (soloc_sin_hasFDerivAt (soloc_Uhat_integrable hlaw hs hR hd k e hs0 b)
    (fun a ↦ by
      simp only [soloc_mul_Uhat]
      exact soloc_What_integrable hlaw hs hR hd k e hs0 a b) z).const_mul
    (((2 * π) ^ d)⁻¹ : ℝ)
  simp only [soloc_mul_Uhat] at h
  refine h.congr_fderiv ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ smul_smul _ _ _

/-- `-Δ𝖴^∞_s = ∇·𝖩^∞_s`, weakly. -/
theorem soloc_inf_weak (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) (k e : Fin d) {s : ℝ} (hs0 : 0 < s) (b : Fin d) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ z, ∑ a, (soloc_Winf μ₀ hd k e s z a b + soloc_Jinf μ₀ hd k e s z a b) *
      fderiv ℝ φ z (Pi.single a 1) = 0 := by
  set g : Fin d → Vec d → ℝ := fun a p ↦
    soloc_What μ₀ hd k e s p a b + soloc_Jhat μ₀ hd k e s p a b with hg
  have hgi : ∀ a, Integrable (g a) := fun a ↦
    (soloc_What_integrable hlaw hs hR hd k e hs0 a b).add
      (soloc_Jhat_integrable hlaw hs hR hd k e hs0 a b)
  set Dφ : Fin d → Vec d → ℝ := fun a z ↦ fderiv ℝ φ z (Pi.single a 1) with hDφ
  have hDc : ∀ a, Continuous (Dφ a) := fun a ↦
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDi : ∀ a, Integrable (Dφ a) := fun a ↦
    (hDc a).integrable_of_hasCompactSupport (hφc.fderiv_apply ℝ _)
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hdot : ∀ z : Vec d, Continuous fun p : Vec d ↦ p ⬝ᵥ z := fun z ↦ by
    unfold dotProduct; fun_prop
  have hsum : ∀ z a, soloc_Winf μ₀ hd k e s z a b + soloc_Jinf μ₀ hd k e s z a b =
      ((2 * π) ^ d)⁻¹ * ∫ p : Vec d, Real.cos (p ⬝ᵥ z) * g a p := by
    intro z a
    simp only [soloc_Winf, soloc_Jinf, Matrix.of_apply, hg, mul_add]
    rw [integral_add (soloc_cos_integrable (soloc_What_integrable hlaw hs hR hd k e hs0 a b) z)
      (soloc_cos_integrable (soloc_Jhat_integrable hlaw hs hR hd k e hs0 a b) z), mul_add]
  have hibp : ∀ (a : Fin d) (p : Vec d), ∫ z : Vec d, Real.cos (p ⬝ᵥ z) * Dφ a z =
      p a * ∫ z : Vec d, Real.sin (p ⬝ᵥ z) * φ z := by
    intro a p
    have hd1 : ∀ z : Vec d, HasFDerivAt (fun z : Vec d ↦ Real.cos (p ⬝ᵥ z))
        (-Real.sin (p ⬝ᵥ z) • ∑ i, p i • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin d ↦ ℝ) i) z := by
      intro z
      have h1 : HasFDerivAt (fun z : Vec d ↦ p ⬝ᵥ z)
          (∑ i, p i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) z := by
        refine (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ ?_)
        simp [dotProduct]
      exact h1.cos
    have hc : Continuous fun z : Vec d ↦ Real.cos (p ⬝ᵥ z) := by unfold dotProduct; fun_prop
    have hsn : Continuous fun z : Vec d ↦ Real.sin (p ⬝ᵥ z) := by unfold dotProduct; fun_prop
    have hfd : ∀ z : Vec d, fderiv ℝ (fun z : Vec d ↦ Real.cos (p ⬝ᵥ z)) z (Pi.single a 1) =
        -(Real.sin (p ⬝ᵥ z) * p a) := by
      intro z
      rw [(hd1 z).fderiv]
      simp [Pi.single_apply]
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Vec d)))
      (f := fun z : Vec d ↦ Real.cos (p ⬝ᵥ z)) (g := φ) (v := Pi.single a 1)
      (by
        simp only [hfd]
        exact ((hsn.mul_const _).neg.mul hφ.continuous).integrable_of_hasCompactSupport
          hφc.mul_left)
      ((hc.mul (hDc a)).integrable_of_hasCompactSupport (hφc.fderiv_apply ℝ _).mul_left)
      ((hc.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (fun z _ ↦ (hd1 z).differentiableAt) (fun z _ ↦ (hφ.differentiable one_ne_zero) z)
    rw [h, ← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [hfd]
    ring
  have hswap : ∀ a, ∫ z : Vec d, (∫ p : Vec d, Real.cos (p ⬝ᵥ z) * g a p) * Dφ a z =
      ∫ p : Vec d, p a * g a p * ∫ z : Vec d, Real.sin (p ⬝ᵥ z) * φ z := by
    intro a
    have hI : Integrable (Function.uncurry fun (z p : Vec d) ↦
        Real.cos (p ⬝ᵥ z) * g a p * Dφ a z) (volume.prod volume) := by
      have hm : AEStronglyMeasurable (fun q : Vec d × Vec d ↦ Real.cos (q.2 ⬝ᵥ q.1))
          (volume.prod volume) :=
        (by unfold dotProduct; fun_prop :
          Continuous fun q : Vec d × Vec d ↦ Real.cos (q.2 ⬝ᵥ q.1)).aestronglyMeasurable
      refine (((hDi a).mul_prod (hgi a)).bdd_mul (c := 1) hm
        (Filter.Eventually.of_forall fun q ↦ by simpa using Real.abs_cos_le_one _)).congr
        (Filter.Eventually.of_forall fun q ↦ ?_)
      simp only [Function.uncurry]
      ring
    simp only [← integral_mul_const]
    rw [integral_integral_swap hI]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only []
    have e : ∀ z : Vec d, Real.cos (p ⬝ᵥ z) * g a p * Dφ a z =
        g a p * (Real.cos (p ⬝ᵥ z) * Dφ a z) := fun z ↦ by ring
    simp only [e]
    rw [integral_const_mul, hibp]
    ring
  have hint : ∀ a, Integrable fun z : Vec d ↦
      (∫ p : Vec d, Real.cos (p ⬝ᵥ z) * g a p) * Dφ a z := fun a ↦
    ((soloc_trig_continuous (hgi a) Real.continuous_cos Real.abs_cos_le_one).mul
      (hDc a)).integrable_of_hasCompactSupport (hφc.fderiv_apply ℝ _).mul_left
  have hpi : ∀ a, Integrable fun p : Vec d ↦
      p a * g a p * ∫ z : Vec d, Real.sin (p ⬝ᵥ z) * φ z := by
    intro a
    have h1 : Integrable fun p : Vec d ↦ ∫ z : Vec d, Real.cos (p ⬝ᵥ z) * g a p * Dφ a z := by
      have hI : Integrable (fun q : Vec d × Vec d ↦ Real.cos (q.1 ⬝ᵥ q.2) * g a q.1 * Dφ a q.2)
          (volume.prod volume) := by
        have hm : AEStronglyMeasurable (fun q : Vec d × Vec d ↦ Real.cos (q.1 ⬝ᵥ q.2))
            (volume.prod volume) :=
          (by unfold dotProduct; fun_prop :
            Continuous fun q : Vec d × Vec d ↦ Real.cos (q.1 ⬝ᵥ q.2)).aestronglyMeasurable
        refine (((hgi a).mul_prod (hDi a)).bdd_mul (c := 1) hm
          (Filter.Eventually.of_forall fun q ↦ by simpa using Real.abs_cos_le_one _)).congr
          (Filter.Eventually.of_forall fun q ↦ ?_)
        ring
      exact hI.integral_prod_left
    refine h1.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    have e : ∀ z : Vec d, Real.cos (p ⬝ᵥ z) * g a p * Dφ a z =
        g a p * (Real.cos (p ⬝ᵥ z) * Dφ a z) := fun z ↦ by ring
    simp only [e]
    rw [integral_const_mul, hibp]
    ring
  have hdiv : ∀ p : Vec d, ∑ a, p a * g a p = 0 := by
    intro p
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    have hv := (soloc_vecNorm_pos hp).ne'
    have h1 : ∑ a, p a * soloc_n p a = Book.Ch02.vecNorm p := by
      have h2 : ∑ a, p a * p a = Book.Ch02.vecNorm p ^ 2 := (soloc_vecNorm_sq p).symm
      simp only [soloc_n, ← mul_div_assoc, ← Finset.sum_div, h2]
      field_simp
    have ec : ∀ a, p a * g a p = soloc_n p k * soloc_f μ₀ hd s p *
        ((if a = e then p a * soloc_n p b else 0) - soloc_n p e * soloc_n p b *
          (p a * soloc_n p a)) := by
      intro a
      simp only [hg, soloc_What, soloc_Jhat, soloc_perp]
      split_ifs <;> ring
    simp only [ec, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, h1]
    have : soloc_n p e * Book.Ch02.vecNorm p = p e := div_mul_cancel₀ _ hv
    rw [show soloc_n p e * soloc_n p b * Book.Ch02.vecNorm p =
      (soloc_n p e * Book.Ch02.vecNorm p) * soloc_n p b by ring, this, sub_self, mul_zero]
  change ∫ z, ∑ a, (soloc_Winf μ₀ hd k e s z a b + soloc_Jinf μ₀ hd k e s z a b) * Dφ a z = 0
  simp only [hsum, mul_assoc]
  rw [integral_finsetSum _ fun a _ ↦ (hint a).const_mul _]
  simp only [integral_const_mul, hswap, ← Finset.mul_sum]
  rw [← integral_finsetSum _ fun a _ ↦ hpi a]
  simp only [← Finset.sum_mul, hdiv, zero_mul, integral_zero, mul_zero]

end IntermittentField
