module

public import SpontaneousStochasticity.Compare.LpInverse
public import SpontaneousStochasticity.Compare.CoefficientOperator
import SpontaneousStochasticity.Compare.Radius

/-! # The comparison inverse with sharp Euclidean projection bounds -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Grad Homogenization MeasureTheory EuclideanProjection
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem comparison_radius_cz_product (hd : 2 ≤ d) {C : ℝ≥0∞}
    (hC : C ≤ ‖euclideanGradientProjection64 hd‖ₑ) :
    C.toReal * comparisonRadius hd ≤ 1 / 4 := by
  let c := ‖euclideanGradientProjection64 hd‖
  have hc : 0 < c := comparison_euclideanProjection64_norm_pos hd
  have hC' : C.toReal ≤ c := by
    simpa only [toReal_enorm] using ENNReal.toReal_mono enorm_ne_top hC
  refine (mul_le_mul_of_nonneg_right hC' (comparisonRadius_pos_of_dimension hd).le).trans ?_
  have hρ : comparisonRadius hd ≤ 1 / (4 * c) := min_le_right _ _
  refine (mul_le_mul_of_nonneg_left hρ hc.le).trans_eq ?_
  field_simp

private theorem comparison_memLp_two_le {p : ℝ} (hp : 2 ≤ p) : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_ofNat]
  exact ENNReal.ofReal_le_ofReal hp

private theorem comparison_cutoff_is_local (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0)
    (G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi})
    (hG : shellIndexSigma (Set.Ioc (m + h0) (m + h)) ≤ G.1) :
    @AEStronglyMeasurable _ _ _ G.1 _
      (⇑(clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero)) P.toMeasure := by
  have hm := (clippedUpperBlock_measurable_upper hP nu m h h0 hd hcont 0).mono hG le_rfl
  have hs := stronglyMeasurable_shellSkewOperator_of_measurable_at_origin (m := G) hm
  exact hs.aestronglyMeasurable.congr
    (ae_clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero).symm

/-- The signed stationary inverse, conditional on `l.stationary.riesz`
(`Riesz.shellPotentialProjection_memLp_eLpNorm_le_LpNorm`) and its Euclidean form. The supremum over
the common domain is the Euclidean Lᵖ constant. -/
theorem existsUnique_comparison_inverse_cond
    (hProjection : ∀ {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
      (_hd : 2 ≤ d) (_hP : ShellLaw d gamma cstar P) {p : ℝ}, 2 ≤ p →
      ∀ F : ShellGradientL2 P, MemLp (⇑F) (ENNReal.ofReal p) P.toMeasure →
        let Q := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
        let C := ⨆ f : {f : SpatialVectorL2 d // MemLp (⇑f) (ENNReal.ofReal p) volume},
          eLpNorm (⇑(euclideanGradientProjection d f.1)) (ENNReal.ofReal p) volume /
            eLpNorm (⇑f.1) (ENNReal.ofReal p) volume
        MemLp (⇑(Q F)) (ENNReal.ofReal p) P.toMeasure ∧
          eLpNorm (⇑(Q F)) (ENNReal.ofReal p) P.toMeasure ≤
            C * eLpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure)
    (hEuclidean : ∀ {d : ℕ} (hd : 2 ≤ d) {p : ℝ}, 2 ≤ p → p ≤ 64 →
      (⨆ f : {f : SpatialVectorL2 d // MemLp (⇑f) (ENNReal.ofReal p) volume},
        eLpNorm (⇑(euclideanGradientProjection d f.1)) (ENNReal.ofReal p) volume /
          eLpNorm (⇑f.1) (ENNReal.ofReal p) volume) ≤ ‖euclideanGradientProjection64 hd‖ₑ)
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d)
    {psi : ℝ → ℝ} (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) (sign : ℝ) (hs : |sign| = 1)
    (p : ℝ) (hp : 2 ≤ p) (hp64 : p ≤ 64)
    (H : ShellGradientL2 P) (hH : MemLp (⇑H) (ENNReal.ofReal p) P.toMeasure) :
    let K := clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero
    let C := ⨆ f : {f : SpatialVectorL2 d // MemLp (⇑f) (ENNReal.ofReal p) volume},
      eLpNorm (⇑(euclideanGradientProjection d f.1)) (ENNReal.ofReal p) volume /
        eLpNorm (⇑f.1) (ENNReal.ofReal p) volume
    ∃ V : ShellGradientL2 P, IsComparisonSolution K sign H V ∧
      MemLp (⇑V) (ENNReal.ofReal p) P.toMeasure ∧
      lpNorm (⇑V) (ENNReal.ofReal p) P.toMeasure ≤
        (4 / 3) * C.toReal * lpNorm (⇑H) (ENNReal.ofReal p) P.toMeasure ∧
      (∀ V' : ShellGradientL2 P, IsComparisonSolution K sign H V' → V' = V) ∧
      ∀ (G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}),
        (∀ y : Vec d, @Measurable _ _ G.1 G.1 (ShellField.translateSequence y)) →
        shellIndexSigma (Set.Ioc (m + h0) (m + h)) ≤ G.1 →
        @AEStronglyMeasurable _ _ _ G.1 _ (⇑H) P.toMeasure →
        @AEStronglyMeasurable _ _ _ G.1 _ (⇑V) P.toMeasure := by
  intro K C
  have hC : C ≤ ‖euclideanGradientProjection64 hd‖ₑ := hEuclidean hd hp hp64
  have hρ : ‖K‖ ≤ comparisonRadius hd :=
    norm_clippedUpperBlockOperator_le hP nu m h h0 hd hcont hpsi hzero
  have hK : ‖K‖ ≤ 1 / 4 := hρ.trans ((comparisonRadius_le_tenth hd).trans (by norm_num))
  have hsmall : C.toReal * ‖K‖ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hρ ENNReal.toReal_nonneg).trans (comparison_radius_cz_product hd hC)
  have hp₂ := comparison_memLp_two_le hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨(by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp₂⟩
  obtain ⟨V, hV, hVp, hnorm⟩ :=
    exists_comparison_solution_of_projection_bound hp₂ (ne_top_of_le_ne_top enorm_ne_top hC)
      (hProjection hd hP hp) K hsmall sign hs H hH
  obtain ⟨_, _, _, huniq⟩ := existsUnique_comparison_solution_two K hK sign hs H
  refine ⟨V, hV, hVp, hnorm, fun V' hV' => (huniq V' hV').trans (huniq V hV).symm, ?_⟩
  intro G hG hGU hHG
  exact comparison_solution_aestronglyMeasurable hP G hG K hK
    (comparison_cutoff_is_local hP nu m h h0 hd hcont hpsi hzero G hGU) sign hs H V hHG hV

end SpontaneousStochasticity.Compare
