module

public import QuenchedIntermittency.Gaussian.Density.Fields
public import QuenchedIntermittency.Gaussian.Density.Transverse
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import IntermittentField.Second.Difference.Weak
import IntermittentField.Second.Spectrum.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fourier symbols of compactly supported skew divergences

The divergence of a smooth compactly supported skew field defines a Schwartz function
whose Fourier transform is transverse. Its real part is analytic by the cosine-transform formula.
-/

public section

open MeasureTheory IntermittentField Homogenization
open scoped FourierTransform SchwartzMap LineDeriv Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Gaussian

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "H" => EuclideanSpace ℂ (Fin d)

@[expose] noncomputable def densityCoordinates : E ≃L[ℝ] Vec d :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)

/-- The complex Euclidean Schwartz function associated with a smooth compactly supported
real vector field. -/
noncomputable def densitySchwartz {b : Vec d → Vec d}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) : 𝓢(E, H) :=
  (hbc.comp_homeomorph densityCoordinates.toHomeomorph |>.comp_left (map_zero densityCoordinates.symm)
      |>.comp_left (map_zero euclideanOfReal)).toSchwartzMap
    (euclideanOfReal.contDiff.comp (densityCoordinates.symm.contDiff.comp
      (hb.comp densityCoordinates.contDiff)))

@[simp] theorem densitySchwartz_apply {b : Vec d → Vec d}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) (x : E) (i : Fin d) :
    densitySchwartz hb hbc x i = (b (densityCoordinates x) i : ℂ) :=
  euclideanOfReal_apply _ _

private noncomputable def densityCoordinate (i : Fin d) : H →L[ℂ] ℂ :=
  PiLp.proj 2 (fun _ : Fin d ↦ ℂ) i

/-- The real part of the Fourier symbol of a smooth compactly supported real field is analytic. -/
theorem densitySchwartz_fourier_re_analytic {b : Vec d → Vec d}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) :
    AnalyticOnNhd ℝ (euclideanRe ∘ 𝓕 (⇑(densitySchwartz hb hbc))) Set.univ := by
  let f := densitySchwartz hb hbc
  have he (ξ : E) (i : Fin d) : euclideanRe (𝓕 (⇑f) ξ) i =
      ∫ x : Vec d, Real.cos (((2 * Real.pi) • densityCoordinates ξ) ⬝ᵥ x) * b x i := by
    let P := densityCoordinate (d := d) i
    have hg : Integrable (fun x : E ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I)
        • f x) := by
      apply f.integrable.norm.mono'
      · fun_prop
      · exact Filter.Eventually.of_forall fun x ↦ by
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [euclideanRe_apply]
    change (P (𝓕 (⇑f) ξ)).re = _
    rw [Real.fourier_eq', ← P.integral_comp_comm hg]
    change Complex.reCLM (∫ x : E, P (Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) *
      Complex.I) • f x)) = _
    rw [← Complex.reCLM.integral_comp_comm (P.integrable_comp hg)]
    rw [← (PiLp.volume_preserving_ofLp (Fin d)).integral_comp
      densityCoordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change ((Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I)) *
      f x i).re = _
    rw [densitySchwartz_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.exp_ofReal_mul_I_re, neg_mul, neg_mul, Real.cos_neg]
    change _ = Real.cos (((2 * Real.pi) • densityCoordinates ξ) ⬝ᵥ densityCoordinates x) *
      b (densityCoordinates x) i
    rw [smul_dotProduct, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  change AnalyticOnNhd ℝ (euclideanRe ∘ 𝓕 (⇑f)) Set.univ
  intro ξ _
  apply (densityCoordinates.symm.analyticAt _).comp
  apply AnalyticAt.pi
  intro i
  change AnalyticAt ℝ (fun η ↦ euclideanRe (𝓕 (⇑f) η) i) ξ
  simp only [he]
  exact ((sospec_analytic_fourier (continuous_pi_iff.mp hb.continuous i)
    (hbc.comp_left (g := fun w : Vec d ↦ w i) rfl)) _ (Set.mem_univ _)).comp
      (((2 * Real.pi) • densityCoordinates.toContinuousLinearMap).analyticAt ξ)

private theorem density_fourier_coordinate (f : 𝓢(E, H)) (i : Fin d) (ξ : E) :
    (𝓕 (SchwartzMap.postcompCLM (densityCoordinate i) f) : 𝓢(E, ℂ)) ξ =
      (𝓕 (⇑f) ξ) i := by
  let P := densityCoordinate (d := d) i
  change 𝓕 (P ∘ ⇑f) ξ = P (𝓕 (⇑f) ξ)
  rw [Real.fourier_eq, Real.fourier_eq, ← P.integral_comp_comm
    ((Real.fourierIntegral_convergent_iff ξ).2 f.integrable)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    (P.map_smul ((Real.fourierChar (-(inner ℝ x ξ))) : ℂ) (f x)).symm)

private theorem density_fourier_div_sum (f : 𝓢(E, H)) (ξ : E)
    (hsum : (∑ i, ∂_{EuclideanSpace.single i (1 : ℝ)}
      (SchwartzMap.postcompCLM (densityCoordinate i) f)) = 0) :
    ∑ i, (ξ i : ℂ) * (𝓕 (⇑f) ξ) i = 0 := by
  have hhξ := congrArg (fun u : 𝓢(E, ℂ) ↦ u ξ)
    (congrArg (FourierTransform.fourierCLM ℂ 𝓢(E, ℂ)) hsum)
  simp only [map_sum, map_zero, FourierTransform.fourierCLM_apply, sum_apply,
    zero_apply] at hhξ
  simp_rw [SchwartzMap.fourier_lineDerivOp_eq] at hhξ
  have hgrowth (i : Fin d) : (inner ℝ · (EuclideanSpace.single i (1 : ℝ))).HasTemperateGrowth :=
    ((innerSL ℝ).flip (EuclideanSpace.single i (1 : ℝ))).hasTemperateGrowth
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply (hgrowth _),
    density_fourier_coordinate, smul_eq_mul] at hhξ
  have hinner (i : Fin d) : inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) = ξ i := by
    simp [EuclideanSpace.inner_single_right]
  simp only [hinner, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul,
    ← Finset.mul_sum] at hhξ
  exact (mul_eq_zero.mp hhξ).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)

/-- The Fourier transform of a compactly supported skew divergence is transverse. -/
theorem densitySchwartz_fourier_transverse {h : Vec d → Mat d}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hskew : ∀ x, (h x).transpose = -h x) (ξ : E) :
    let b := sopathDiv_smooth_compact hh hhc
    let a := 𝓕 (⇑(densitySchwartz b.1 b.2)) ξ
    euclideanRe a ∈ (ℝ ∙ ξ)ᗮ ∧ euclideanIm a ∈ (ℝ ∙ ξ)ᗮ := by
  let hb := sopathDiv_smooth_compact hh hhc
  let f := densitySchwartz hb.1 hb.2
  let e (i : Fin d) : E := EuclideanSpace.single i 1
  let G (i : Fin d) := SchwartzMap.postcompCLM (densityCoordinate i) f
  have he (i : Fin d) : densityCoordinates (e i) = Pi.single i 1 := rfl
  have hD (i : Fin d) (x : E) :
      ∂_{e i} (G i) x = (fderiv ℝ (fun y ↦ sopathDiv h y i)
        (densityCoordinates x) (Pi.single i 1) : ℂ) := by
    let g : Vec d → ℝ := fun y ↦ sopathDiv h y i
    have hg : Differentiable ℝ g :=
        by
        change Differentiable ℝ ((ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ) ∘ sopathDiv h)
        exact (ContinuousLinearMap.contDiff _ |>.comp hb.1).differentiable (by simp)
    have hG : (G i : E → ℂ) = Complex.ofRealCLM ∘ g ∘ densityCoordinates := by
      funext y
      exact densitySchwartz_apply hb.1 hb.2 y i
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hG]
    have hd := Complex.ofRealCLM.hasFDerivAt.comp x
      ((hg (densityCoordinates x)).hasFDerivAt.comp x
        densityCoordinates.toContinuousLinearMap.hasFDerivAt)
    rw [hd.fderiv]
    change Complex.ofRealCLM (fderiv ℝ g (densityCoordinates x) (densityCoordinates (e i))) = _
    rw [he]
    rfl
  have hsum : (∑ i, ∂_{e i} (G i)) = 0 := by
    ext x
    simp only [sum_apply, hD, ← Complex.ofReal_sum, zero_apply]
    rw [sdiff_div_div (hh.of_le (by simp)) hskew, Complex.ofReal_zero]
  have hξ := density_fourier_div_sum f ξ hsum
  change euclideanRe (𝓕 (⇑f) ξ) ∈ (ℝ ∙ ξ)ᗮ ∧ euclideanIm (𝓕 (⇑f) ξ) ∈ (ℝ ∙ ξ)ᗮ
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  constructor
  · have hr := congrArg Complex.re hξ
    simpa [PiLp.inner_apply, Complex.mul_re, mul_comm] using hr
  · have hi := congrArg Complex.im hξ
    simpa [PiLp.inner_apply, Complex.mul_im, mul_comm] using hi

end QuenchedIntermittency.Gaussian
