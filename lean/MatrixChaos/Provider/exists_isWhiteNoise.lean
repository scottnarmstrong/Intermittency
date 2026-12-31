module

public import MatrixChaos.Frozen.Defs.IsWhiteNoise
import MatrixChaos.Common.Gaussian.Isotropy
import MatrixChaos.Common.Isonormal.Basic
import MatrixChaos.Fields.Exist.Features
import MatrixChaos.Fields.Exist.GaussianField
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Proof of `MatrixChaos.exists_isWhiteNoise`.

The white noise is an isonormal process on `L²(dz ds)` tensored with the features of a Gaussian
matrix of covariance `𝖢`, followed by the trace projection. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MatrixChaos.Provider

open Fields

variable {d : ℕ}

/-- Non-vacuity of `IsWhiteNoise` (not a statement of the paper): for `σ_S², σ_Ω² ≥ 0` a white noise
on `ℝ^d × [0, ∞)` with values in `sl(d)` and covariance `𝖢(σ_S², σ_Ω²)` exists. -/
theorem exists_isWhiteNoise (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → Ω → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ IsWhiteNoise P W σS2 σΩ2 := by
  let μ := whiteNoiseMeasure d
  have : SFinite μ := by
    dsimp only [μ, whiteNoiseMeasure]
    infer_instance
  let T := isoTensor d σS2 σΩ2
  have hT : Gaussian.IsCovTensor T := Gaussian.isCovTensor_isoTensor hd hS hΩ
  let H := Lp ℝ 2 (μ.prod (Gaussian.gaussianMatrix T))
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : MeasurableSpace.CountablyGenerated (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have : TopologicalSpace.SeparableSpace H := by
    have : SecondCountableTopology (Lp ℝ 2 (μ.prod (Gaussian.gaussianMatrix T))) := by
      infer_instance
    exact TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨Ω, mΩ, P, B, hP, hBm, hB, hB0, hBc, -⟩ := exists_isonormal H
  classical
  let g (f : {f // MemLp f 2 μ}) (i j : Fin d) : H := fieldFeature hT (f.2.toLp f.1) i j
  let Y (f : {f // MemLp f 2 μ}) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j => B (g f i j) ω
  have hK (f f' : {f // MemLp f 2 μ}) (i j k l : Fin d) :
      ⟪g f i j, g f' k l⟫_ℝ = T i j k l * ∫ p, f.1 p * f'.1 p ∂μ := by
    refine (inner_fieldFeature hT _ _ _ _ _ _).trans (congrArg (T i j k l * ·) ?_)
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [f.2.coeFn_toLp, f'.2.coeFn_toLp] with p hf hf'
    rw [hf, hf', RCLike.inner_apply, conj_trivial, mul_comm]
  obtain ⟨hGauss, hMean, hCov⟩ := isonormal_matrix_version hd hB hB0 hBc g hK
    (Y := Y) (fun _ _ _ => .rfl)
  let W (f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
    if hf : MemLp f 2 μ then fieldTraceProjection (Y ⟨f, hf⟩ ω) else 0
  have hW (f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (hf : MemLp f 2 μ) :
      W f = fun ω => fieldTraceProjection (Y ⟨f, hf⟩ ω) :=
    funext fun _ => dite_eq_left hf
  have hW' : (fun f : {f // MemLp f 2 μ} => W f.1) =
      fun f ω => fieldTraceProjection (Y f ω) :=
    funext fun f => hW f.1 f.2
  refine ⟨Ω, mΩ, P, W, hP, ⟨fun f hf => ?_, ?_, fun f hf i j => ?_, fun f hf ω => ?_,
    fun f f' hf hf' i j k l => ?_⟩⟩
  · rw [hW f hf]
    exact continuous_fieldTraceProjection.measurable.comp
      (Measurable.of_eval fun i => Measurable.of_eval fun j => hBm _)
  · change IsGaussianProcess (fun f : {f // MemLp f 2 μ} => W f.1) P
    rw [hW']
    exact hGauss
  · rw [hW f hf]
    exact hMean ⟨f, hf⟩ i j
  · rw [hW f hf]
    exact trace_fieldTraceProjection hd _
  · rw [hW f hf, hW f' hf']
    exact hCov ⟨f, hf⟩ ⟨f', hf'⟩ i j k l

end MatrixChaos.Provider
