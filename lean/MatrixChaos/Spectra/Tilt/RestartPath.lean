module

public import MatrixChaos.Spectra.Tilt.ScaleMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The deterministic part of the restart (`12-spectra.tex:86`): the limit measure is the rescaled
limit of the quotients, weighted by the density at the restart time. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal CompactlySupported

namespace MatrixChaos.Spectra

variable {d : ℕ}

/-- If the quotients `w_j / w₀` converge in the coordinates of the scale `e^{-n}`, also against
`w₀`, then the limit of the `w_j` is the rescaled limit of the quotients with the density `w₀`. -/
theorem scaleMeasure_restart {ι : Type*} {n : ℕ} {σ τ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsLocallyFiniteMeasure σ] [IsLocallyFiniteMeasure τ]
    {g : ι → C_c(EuclideanSpace ℝ (Fin d), ℝ)}
    (hg : ∀ μ ν : Measure (EuclideanSpace ℝ (Fin d)), IsLocallyFiniteMeasure μ →
      IsLocallyFiniteMeasure ν → (∀ k, ∫ x, g k x ∂μ = ∫ x, g k x ∂ν) → μ = ν)
    {w₀ h : EuclideanSpace ℝ (Fin d) → ℝ} {w : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : Measurable w₀) (hpos : ∀ x, 0 < w₀ x) (hh : Continuous h) (hw : ∀ x, w₀ x ≤ h x)
    (hi : ∀ j, LocallyIntegrable (fun y =>
      w j (Real.exp (-(n : ℝ)) • y) / w₀ (Real.exp (-(n : ℝ)) • y)) volume)
    (hlim : ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ), Tendsto (fun j => ∫ y, f y *
      (w j (Real.exp (-(n : ℝ)) • y) / w₀ (Real.exp (-(n : ℝ)) • y))) atTop (𝓝 (∫ y, f y ∂τ)))
    (hgτ : ∀ k, Tendsto (fun j => ∫ y,
        g k (Real.exp (-(n : ℝ)) • y) * w₀ (Real.exp (-(n : ℝ)) • y) *
          (w j (Real.exp (-(n : ℝ)) • y) / w₀ (Real.exp (-(n : ℝ)) • y))) atTop
      (𝓝 (∫ y, g k (Real.exp (-(n : ℝ)) • y) * w₀ (Real.exp (-(n : ℝ)) • y) ∂τ)))
    (hgσ : ∀ k, Tendsto (fun j => ∫ x, g k x * w j x) atTop (𝓝 (∫ x, g k x ∂σ))) :
    IsLocallyFiniteMeasure (scaleMeasure n τ) ∧
      σ = (scaleMeasure n τ).withDensity (fun x => ENNReal.ofReal (w₀ x)) ∧
      (∀ j, LocallyIntegrable (fun x => w j x / w₀ x) volume) ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun j => ∫ x, f x * (w j x / w₀ x)) atTop (𝓝 (∫ x, f x ∂scaleMeasure n τ)) := by
  refine ⟨inferInstance, hg _ _ inferInstance ?_ fun k => ?_, fun j => ?_, fun f hf hfs => ?_⟩
  · have := IsLocallyFiniteMeasure.withDensity_ofReal (μ := scaleMeasure n τ) hh
    exact Measure.isLocallyFiniteMeasure_of_le (withDensity_mono (.of_forall fun x =>
      ENNReal.ofReal_le_ofReal (hw x)))
  · have h₂ := tendsto_integral_scaleMeasure (n := n) (f := fun x => g k x * w₀ x)
      (q := fun j x => w j x / w₀ x) (hgτ k)
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (tendsto_nhds_unique (hgσ k) (h₂.congr fun j =>
      integral_congr_ae (.of_forall fun x => ?_))).trans (integral_congr_ae (.of_forall fun x => ?_))
    · simp only
      rw [mul_assoc, mul_div_cancel₀ _ (hpos x).ne']
    · simp only [smul_eq_mul]
      rw [ENNReal.toReal_ofReal (hpos x).le, mul_comm]
  · rw [← scaleMeasure_volume n]
    exact locallyIntegrable_scaleMeasure (hi j)
  · exact tendsto_integral_scaleMeasure (q := fun j x => w j x / w₀ x)
      (hlim ⟨⟨fun y => f (Real.exp (-(n : ℝ)) • y), hf.comp (continuous_const_smul _)⟩,
        hfs.comp_homeomorph (Homeomorph.smulOfNeZero _ (Real.exp_pos (-(n : ℝ))).ne')⟩)

end MatrixChaos.Spectra
