module

public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Common.Gaussian.Isotropy
import MatrixChaos.Common.Isonormal.Basic
import MatrixChaos.Common.Kolmogorov.Modification
import MatrixChaos.Fields.Exist.Features
import MatrixChaos.Fields.Exist.GaussianField
import MatrixChaos.Fields.Exist.KernelFeatures
import MatrixChaos.Kernel.K2
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Proof of `MatrixChaos.exists_isSepNoise`: non-vacuity of Definition 4.2: for every (K2) kernel with `κ₀ = 1` and
`σ_S², σ_Ω² ≥ 0` a separable noise exists. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MatrixChaos.Provider

open Fields

variable {d : ℕ}

/-- Non-vacuity of Definition 4.2 (not a statement of the paper): for `σ_S², σ_Ω² ≥ 0` and every kernel which
satisfies (K2) with `κ₀ = 1` (hence (K1) with `κ₀ = 1`), a noise as in Definition 4.2 exists. -/
theorem exists_isSepNoise (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ IsSepNoise P X σS2 σΩ2 k₀ := by
  let V := EuclideanSpace ℝ (Fin d)
  let μ : Measure (ℝ × V) := (volume : Measure ℝ).prod volume
  let T := isoTensor d σS2 σΩ2
  have hT : Gaussian.IsCovTensor T := Gaussian.isCovTensor_isoTensor hd hS hΩ
  let H := Lp ℝ 2 (μ.prod (Gaussian.gaussianMatrix T))
  let g (t : ℝ≥0) (x : V) (i j : Fin d) : H := fieldFeature hT (timeFeature hk₀ t x) i j
  have hg (t u : ℝ≥0) (x y : V) (i j k l : Fin d) :
      ⟪g t x i j, g u y k l⟫_ℝ = T i j k l * kernelK k₀ (min t u) x y := by
    exact (inner_fieldFeature hT _ _ _ _ _ _).trans (congrArg (T i j k l * ·) (inner_timeFeature hk₀ ..))
  have hk (s : ℝ≥0) (x : V) : kernelK k₀ s x x = s := by
    simp [kernelK, Kernel.k2_apply_zero hk₀]
  have hdist (s t : ℝ≥0) (x : V) (i j : Fin d) :
      ‖g s x i j - g t x i j‖ ^ 2 = T i j i j * dist s t := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [hg, hk, min_self, min_comm t s, NNReal.coe_min, NNReal.dist_eq]
    rcases le_total (s : ℝ) t with hst | hst
    · rw [min_eq_left hst, abs_of_nonpos (sub_nonpos.2 hst)]
      ring
    · rw [min_eq_right hst, abs_of_nonneg (sub_nonneg.2 hst)]
      ring
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : MeasurableSpace.CountablyGenerated (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have : TopologicalSpace.SeparableSpace H := by
    dsimp only [H, μ, V]
    infer_instance
  obtain ⟨Ω, mΩ, P, W, hP, hWm, hW, hW0, hWc, hWlin⟩ := exists_isonormal H
  have hmod (x : V) (i j : Fin d) : ∃ Z : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Z t)) ∧
      (∀ ω, Continuous fun t => Z t ω) ∧ ∀ t, Z t =ᵐ[P] W (g t x i j) := by
    obtain ⟨M, hM⟩ := isonormal_increment_bound hW hWm hW0 hWc hWlin
      (q := 2) (by norm_num) ⟨|T i j i j|, abs_nonneg _⟩
    refine Kolmogorov.exists_continuous_modification_nnreal (fun t => hWm (g t x i j))
      (p := 2 * 2) (q := 2) (by norm_num) (by norm_num) fun _ =>
      ⟨M, fun s _ t _ => ?_⟩
    rw [edist_nndist]
    apply hM
    rw [hdist]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg
  choose Z hZm hZc hZa using hmod
  let Y (p : ℝ≥0 × V) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j => Z p.2 i j p.1 ω
  let X (t : ℝ≥0) (ω : Ω) (x : V) := fieldTraceProjection (Y (t, x) ω)
  obtain ⟨hGauss, hMean, hCov⟩ := isonormal_matrix_version hd hW hW0 hWc
    (fun p : ℝ≥0 × V => g p.1 p.2)
    (fun s t => hg s.1 t.1 s.2 t.2) (Y := Y) (fun p i j => hZa p.2 i j p.1)
  refine ⟨Ω, mΩ, P, X, hP, ⟨?_, hGauss, fun t x => hMean (t, x), ?_,
    fun t ω x => trace_fieldTraceProjection hd _, fun t t' x y => hCov (t, x) (t', y)⟩⟩
  · intro t x
    exact continuous_fieldTraceProjection.measurable.comp
      (Measurable.of_eval fun i => Measurable.of_eval fun j => hZm x i j t)
  · intro ω x
    exact continuous_fieldTraceProjection.comp (continuous_matrix fun i j => hZc x i j ω)

end MatrixChaos.Provider
