module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import MatrixChaos.Common.FieldLaw.Freezing

/-! # Rotating an independent random matrix by a past-measurable orthogonal frame

`sections/06-pf-brownian.tex:47`: if `U` is independent of `𝒢`, its law is invariant under
orthogonal conjugation, and `O` is `𝒢`-measurable with values in `O(d)`, then `Oᵗ U O` is
independent of `𝒢` and has the law of `U`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace MatrixChaos

/-- `Oᵗ U O` is independent of `𝒢` and has the law of `U` when `O` is a `𝒢`-measurable orthogonal
frame and `U` is `𝒢`-independent with an orthogonally invariant law. -/
theorem indep_identDistrib_conj {d : ℕ} {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ)
    {U O : Ω → Matrix (Fin d) (Fin d) ℝ} (hU : Measurable U) (hO : Measurable[𝒢] O)
    (hOo : ∀ ω, O ω ∈ orthogonalGroup (Fin d) ℝ)
    (hind : Indep (MeasurableSpace.comap U inferInstance) 𝒢 P)
    (hlaw : ∀ R ∈ orthogonalGroup (Fin d) ℝ, IdentDistrib (fun ω => R * U ω * Rᵀ) U P P) :
    Indep (MeasurableSpace.comap (fun ω => (O ω)ᵀ * U ω * O ω) inferInstance) 𝒢 P ∧
      IdentDistrib (fun ω => (O ω)ᵀ * U ω * O ω) U P P := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hO' : Measurable O := hO.mono h𝒢 le_rfl
  obtain ⟨Φ, hΦ, hΦd⟩ : ∃ Φ : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin d) ℝ, Measurable Φ ∧ ∀ a b, Φ (a, b) = aᵀ * b * a :=
    ⟨fun p => p.1ᵀ * p.2 * p.1, ((continuous_fst.matrix_transpose.matrix_mul
      continuous_snd).matrix_mul continuous_fst).measurable, fun _ _ => rfl⟩
  have hY : Measurable fun ω => (O ω)ᵀ * U ω * O ω := by
    simp_rw [← hΦd]
    exact hΦ.comp (hO'.prodMk hU)
  have key : ∀ B : Set Ω, MeasurableSet[𝒢] B → ∀ A : Set (Matrix (Fin d) (Fin d) ℝ),
      MeasurableSet A →
      P (B ∩ (fun ω => (O ω)ᵀ * U ω * O ω) ⁻¹' A) = P B * P (U ⁻¹' A) := by
    intro B hB A hA
    let h : (Matrix (Fin d) (Fin d) ℝ × ℝ≥0∞) × Matrix (Fin d) (Fin d) ℝ → ℝ≥0∞ :=
      fun p => p.1.2 * A.indicator 1 (Φ (p.1.1, p.2))
    have hAm : Measurable fun p : (Matrix (Fin d) (Fin d) ℝ × ℝ≥0∞) × Matrix (Fin d) (Fin d) ℝ =>
        A.indicator (1 : Matrix (Fin d) (Fin d) ℝ → ℝ≥0∞) (Φ (p.1.1, p.2)) :=
      (measurable_one.indicator hA).comp (hΦ.comp (measurable_fst.comp measurable_fst |>.prodMk
        measurable_snd))
    have hh : Measurable h := (measurable_snd.comp measurable_fst).mul hAm
    have hY𝒢 : Measurable[𝒢] fun ω => (O ω, B.indicator (1 : Ω → ℝ≥0∞) ω) :=
      hO.prodMk (by let _ : MeasurableSpace Ω := 𝒢; exact measurable_one.indicator hB)
    have h1 := lintegral_comp_indep_eq (P := P) h𝒢 hY𝒢 hU hind hh
    have e1 : ∫⁻ ω, h ((O ω, B.indicator (1 : Ω → ℝ≥0∞) ω), U ω) ∂P =
        P (B ∩ (fun ω => (O ω)ᵀ * U ω * O ω) ⁻¹' A) := by
      rw [← lintegral_indicator_one ((h𝒢 _ hB).inter (hY hA))]
      refine lintegral_congr fun ω => ?_
      by_cases hωB : ω ∈ B <;> by_cases hωA : (O ω)ᵀ * U ω * O ω ∈ A <;>
        simp [h, hΦd, hωB, hωA, Set.indicator]
    have e2 : ∀ ω, ∫⁻ ω', h ((O ω, B.indicator (1 : Ω → ℝ≥0∞) ω), U ω') ∂P =
        B.indicator (1 : Ω → ℝ≥0∞) ω * P (U ⁻¹' A) := by
      intro ω
      have hR : (O ω)ᵀ ∈ orthogonalGroup (Fin d) ℝ := by
        rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
        exact (mem_orthogonalGroup_iff' (Fin d) ℝ).1 (hOo ω)
      have hl := (hlaw _ hR).measure_mem_eq hA
      simp only [transpose_transpose] at hl
      have hY' : Measurable fun ω' => (O ω)ᵀ * U ω' * O ω := by
        simp_rw [← hΦd]
        exact hΦ.comp (measurable_const.prodMk hU)
      have hm : Measurable fun ω' => A.indicator (1 : Matrix (Fin d) (Fin d) ℝ → ℝ≥0∞)
          (Φ (O ω, U ω')) :=
        (measurable_one.indicator hA).comp (hΦ.comp (measurable_const.prodMk hU))
      simp only [h]
      rw [lintegral_const_mul _ hm]
      congr 1
      rw [← hl, ← lintegral_indicator_one (hY' hA)]
      refine lintegral_congr fun ω' => ?_
      by_cases hω' : (O ω)ᵀ * U ω' * O ω ∈ A <;> simp [Set.indicator, hΦd, hω']
    rw [e1] at h1
    simp_rw [e2] at h1
    rw [h1, lintegral_mul_const _ (measurable_one.indicator (h𝒢 _ hB)), lintegral_indicator_one (h𝒢 _ hB)]
  have hlawY : ∀ A, MeasurableSet A →
      P ((fun ω => (O ω)ᵀ * U ω * O ω) ⁻¹' A) = P (U ⁻¹' A) := fun A hA => by
    simpa using key Set.univ MeasurableSet.univ A hA
  refine ⟨?_, ⟨hY.aemeasurable, hU.aemeasurable, Measure.ext fun A hA => ?_⟩⟩
  · rw [Indep_iff]
    rintro _ B ⟨A, hA, rfl⟩ hB
    rw [Set.inter_comm, key B hB A hA, hlawY A hA, mul_comm]
  · rw [Measure.map_apply hY hA, Measure.map_apply hU hA, hlawY A hA]

end MatrixChaos
