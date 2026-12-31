module

public import SpontaneousStochasticity.EuclideanProjection.Exhaustion
import SpontaneousStochasticity.Gaussian.Nondeg.Fourier.Coordinates
import SpontaneousStochasticity.TranslationSpectral.FourierTranslation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Strong translation derivatives are potential fields

On the scalar Fourier carrier, strong translation differentiation multiplies by
the linear frequency. This identifies the gradient with its Euclidean projection.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open EuclideanProjection Filter Homogenization MeasureTheory Riesz TranslationSpectral
open scoped ENNReal FourierTransform RealInnerProductSpace Topology

noncomputable section

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

private def scalarPullback :
    Lp ℝ 2 (volume : Measure (Vec d)) →L[ℝ] ProjectionComplexL2 d :=
  (Complex.ofRealCLM.compLpL 2 volume).comp
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ WithLp.ofLp
      (PiLp.volume_preserving_ofLp (Fin d))).toContinuousLinearMap

private theorem ae_scalarPullback (f : Lp ℝ 2 (volume : Measure (Vec d))) :
    scalarPullback f =ᵐ[volume] fun ξ => (f ξ.ofLp : ℂ) := by
  refine (Complex.ofRealCLM.coeFn_compLpL (p := 2)
    (Lp.compMeasurePreserving WithLp.ofLp (PiLp.volume_preserving_ofLp (Fin d)) f)).trans ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f (PiLp.volume_preserving_ofLp (Fin d))]
    with ξ hξ
  exact congrArg Complex.ofReal hξ

private theorem scalarPullback_translate (f : Lp ℝ 2 (volume : Measure (Vec d))) (t : Vec d) :
    scalarPullback (Lp.compMeasurePreserving (fun x => x + t)
      (measurePreserving_add_right volume t) f) =
    Lp.compMeasurePreserving (fun ξ : E d => ξ + WithLp.toLp 2 t)
      (measurePreserving_add_right volume (WithLp.toLp 2 t : E d)) (scalarPullback f) := by
  apply Lp.ext
  let v : E d := WithLp.toLp 2 t
  let h₁ := measurePreserving_add_right volume t
  let h₂ := measurePreserving_add_right volume v
  filter_upwards [ae_scalarPullback (Lp.compMeasurePreserving _ h₁ f),
    Lp.coeFn_compMeasurePreserving (scalarPullback f) h₂,
    (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f h₁),
    h₂.quasiMeasurePreserving.ae_eq_comp (ae_scalarPullback f)] with ξ ha hb hc he
  exact ha.trans ((congrArg Complex.ofReal hc).trans (hb.trans he).symm)

private theorem phase_quotient_tendsto (a : ℝ) (z : ℂ) :
    Tendsto (fun t : ℝ => t⁻¹ • ((Real.fourierChar (t * a) : ℂ) * z - z))
      (𝓝[≠] 0) (𝓝 ((↑(2 * Real.pi * a) : ℂ) * Complex.I * z)) := by
  let k : ℂ := (↑(2 * Real.pi * a) : ℂ) * Complex.I
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (k * (t : ℂ)) * z) (k * z) 0 := by
    have hl := (((hasDerivAt_id (0 : ℂ)).const_mul k).cexp.mul_const z).comp_ofReal
    simpa [k, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one] using hl
  have h := hd.tendsto_slope_zero
  have he (t : ℝ) : (Real.fourierChar (t * a) : ℂ) = Complex.exp (k * (t : ℂ)) := by
    rw [Real.fourierChar_apply]
    congr 1
    simp only [k, Complex.ofReal_mul]
    ring
  simpa only [he, zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using h

private theorem ae_fourier_strongDerivative (f g : ProjectionComplexL2 d) (v : E d)
    (h : Tendsto (fun t : ℝ => t⁻¹ •
      (Lp.compMeasurePreserving (fun x => x + t • v)
        (measurePreserving_add_right volume (t • v)) f - f)) (𝓝[≠] 0) (𝓝 g)) :
    ∀ᵐ ξ ∂(volume : Measure (E d)),
      (𝓕 g) ξ = (↑(2 * Real.pi * ⟪v, ξ⟫) : ℂ) * Complex.I * (𝓕 f) ξ := by
  let Q := fun t : ℝ => 𝓕 (t⁻¹ • (Lp.compMeasurePreserving (fun x => x + t • v)
    (measurePreserving_add_right volume (t • v)) f - f))
  have hQ : Tendsto Q (𝓝[≠] 0) (𝓝 (𝓕 g)) :=
    (Lp.fourierTransformₗᵢ (E d) ℂ).continuous.continuousAt.tendsto.comp h
  obtain ⟨ts, ht, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hQ).exists_seq_tendsto_ae'
  have hrep (t : ℝ) : ∀ᵐ ξ ∂(volume : Measure (E d)),
      Q t ξ = t⁻¹ • ((Real.fourierChar (t * ⟪v, ξ⟫) : ℂ) * (𝓕 f) ξ - (𝓕 f) ξ) := by
    let T := Lp.compMeasurePreserving (fun x => x + t • v)
      (measurePreserving_add_right volume (t • v)) f
    let FT := (Lp.fourierTransformₗᵢ (E d) ℂ).toLinearIsometry.restrictScalars ℝ
    have he : Q t = t⁻¹ • ((𝓕 T) - (𝓕 f)) := by
      change FT (t⁻¹ • (T - f)) = t⁻¹ • (FT T - FT f)
      rw [map_smul, map_sub]
    rw [he]
    filter_upwards [Lp.coeFn_smul t⁻¹ ((𝓕 T) - (𝓕 f)), Lp.coeFn_sub (𝓕 T) (𝓕 f),
      ae_fourier_shell_add_right (t • v) f] with ξ h₁ h₂ h₃
    change (𝓕 T) ξ = (Real.fourierChar ⟪t • v, ξ⟫ : ℂ) • (𝓕 f) ξ at h₃
    simp only [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, real_inner_smul_left, smul_eq_mul]
  filter_upwards [hlim, ae_all_iff.2 fun n => hrep (ts n)] with ξ hξ hrep'
  have hphase := (phase_quotient_tendsto ⟪v, ξ⟫ ((𝓕 f) ξ)).comp ht
  exact tendsto_nhds_unique hξ (hphase.congr fun n => (hrep' n).symm)

/-- The strong L² derivatives for translations x ↦ x - t eᵢ form a fixed point of the
whole-space Euclidean gradient projection. -/
theorem fixed_of_translationDerivative (hd : 2 ≤ d) (f : Lp ℝ 2 (volume : Measure (Vec d)))
    (g : SpatialVectorL2 d)
    (h : ∀ i : Fin d, Tendsto (fun t : ℝ => t⁻¹ •
      (Lp.compMeasurePreserving (fun x => x + (-t) • basisVec i)
        (measurePreserving_add_right volume ((-t) • basisVec i)) f - f))
      (𝓝[≠] 0) (𝓝 ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).compLpL 2 volume g))) :
    euclideanGradientProjection d g = g := by
  let coords : Fin d → SpatialVectorL2 d →L[ℝ] ProjectionComplexL2 d := fun i =>
    (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℝ WithLp.ofLp
      (PiLp.volume_preserving_ofLp (Fin d))).toContinuousLinearMap.comp (rieszComplexCoordinate i)
  have hcoords : ∀ i F, (⇑(coords i F)) =ᵐ[volume] fun ξ => (F ξ.ofLp i : ℂ) :=
    ae_gaussian_fourierCoordinatePullback
  let A := fun i => 𝓕 (coords i g)
  let v : Fin d → E d := fun i => -EuclideanSpace.single i 1
  have hcoord (i : Fin d) : scalarPullback
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).compLpL 2 volume g) = coords i g := by
    apply Lp.ext
    filter_upwards [ae_scalarPullback
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).compLpL 2 volume g),
      hcoords i g,
      (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).coeFn_compLpL (p := 2) g)] with ξ he₁ he₂ he₃
    rw [he₁, he₂]
    exact congrArg Complex.ofReal he₃
  have hfreq (i : Fin d) : ∀ᵐ ξ ∂(volume : Measure (E d)),
      A i ξ = (ξ i : ℂ) * ((↑(-2 * Real.pi) : ℂ) * Complex.I * (𝓕 (scalarPullback f)) ξ) := by
    have hlim := scalarPullback.continuous.continuousAt.tendsto.comp (h i)
    simp only [Function.comp_def, map_smul, map_sub, scalarPullback_translate, hcoord] at hlim
    have he (t : ℝ) : (WithLp.toLp 2 ((-t) • basisVec i) : E d) = t • v i := by
      change (-t) • EuclideanSpace.single i (1 : ℝ) = t • -EuclideanSpace.single i (1 : ℝ)
      rw [neg_smul, smul_neg]
    simp only [he] at hlim
    filter_upwards [ae_fourier_strongDerivative _ _ _ hlim] with ξ hξ
    have hi : ⟪v i, ξ⟫ = -ξ i := by
      simp only [v, inner_neg_left, EuclideanSpace.inner_single_left, RCLike.conj_to_real,
        one_mul]
    rw [show A i ξ = (𝓕 (coords i g)) ξ from rfl, hξ, hi]
    push_cast
    ring
  have hF (i : Fin d) : 𝓕 (coords i (euclideanGradientProjection d g)) = A i := by
    apply Lp.ext
    have : NeZero d := ⟨by omega⟩
    filter_upwards [gaussianProjection_fourier_of_coordinateMap coords hcoords hd g, ae_all_iff.2 hfreq,
      (volume : Measure (E d)).ae_ne 0] with ξ hξ hf hz
    let u : ℂ := (↑(-2 * Real.pi) : ℂ) * Complex.I * (𝓕 (scalarPullback f)) ξ
    have hN : (↑(‖ξ‖ ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
    change (𝓕 (coords i (euclideanGradientProjection d g))) ξ = A i ξ
    rw [hξ i, hf i]
    change (∑ j, (euclideanGradientSymbol ξ i j : ℂ) * A j ξ) = (ξ i : ℂ) * u
    calc
      _ = ((ξ i : ℂ) * u / (↑(‖ξ‖ ^ 2) : ℂ)) * ∑ j : Fin d, (ξ j : ℂ) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hf j]
        change (euclideanGradientSymbol ξ i j : ℂ) * ((ξ j : ℂ) * u) = _
        simp only [euclideanGradientSymbol, Complex.ofReal_div, Complex.ofReal_mul]
        ring
      _ = _ := by
        have hnorm : (∑ j : Fin d, (ξ j : ℂ) ^ 2) = (↑(‖ξ‖ ^ 2) : ℂ) := by
          exact_mod_cast (EuclideanSpace.real_norm_sq_eq ξ).symm
        rw [hnorm, div_mul_cancel₀ _ hN]
  have hreal (i : Fin d) : coords i (euclideanGradientProjection d g) = coords i g :=
    (Lp.fourierTransformₗᵢ (E d) ℂ).injective (hF i)
  apply Lp.ext
  suffices he : ∀ᵐ ξ ∂(volume : Measure (E d)), euclideanGradientProjection d g ξ.ofLp = g ξ.ofLp by
    exact (PiLp.volume_preserving_toLp (Fin d)).quasiMeasurePreserving.ae_eq_comp he
  filter_upwards [ae_all_iff.2 fun i => hcoords i
    (euclideanGradientProjection d g), ae_all_iff.2 fun i => hcoords i g]
    with ξ hp hg
  apply PiLp.ext
  intro i
  exact Complex.ofReal_injective ((hp i).symm.trans ((congrArg (fun w : ProjectionComplexL2 d =>
    w ξ) (hreal i)).trans (hg i)))

end

end SpontaneousStochasticity.Gaussian
