module

public import SpontaneousStochasticity.Composite.CutoffLargeCube
public import SpontaneousStochasticity.CoarseObservables.Multiscale
import SpontaneousStochasticity.Tiling.IndexComparison

/-! # The joint defect and ellipticity tail on larger cutoff cubes -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Section3 Homogenization Homogenization.Book.Ch02 MeasureTheory
open SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

private theorem cutoff_preserving_orientation {d : ℕ} (M : ABKModel d) (z : Vec d) (adjoint : Bool) :
    MeasurePreserving (Cutoff.translateCutoffSample z ∘
      (if adjoint then Cutoff.negateCutoffSample else id))
      (Cutoff.cutoffSampleLaw M).toMeasure (Cutoff.cutoffSampleLaw M).toMeasure := by
  have ht : MeasurePreserving (Cutoff.translateCutoffSample z)
      (Cutoff.cutoffSampleLaw M).toMeasure (Cutoff.cutoffSampleLaw M).toMeasure :=
    ⟨Cutoff.measurable_translateCutoffSample z, Cutoff.map_translateCutoffSample_cutoffSampleLaw M z⟩
  cases adjoint
  · exact ht.comp (MeasurePreserving.id _)
  · exact ht.comp ⟨Cutoff.measurable_negateCutoffSample, Cutoff.map_negateCutoffSample_cutoffSampleLaw M⟩

private theorem cutoff_preserving_real_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {F : Ω → ℝ}
    (hF : AEMeasurable F μ) (t : ℝ) :
    μ.real {ω | t < F (T ω)} = μ.real {ω | t < F ω} := by
  have hm := nullMeasurableSet_lt (aemeasurable_const (b := t)) hF
  have hs : NullMeasurableSet {ω | t < F ω} (Measure.map T μ) := by
    rw [hT.map_eq]
    exact hm
  change μ.real (T ⁻¹' {ω | t < F ω}) = _
  rw [Measure.real, Measure.real, ← Measure.map_apply₀ hT.measurable.aemeasurable hs, hT.map_eq]

private theorem cutoff_ellipticity_tail_subset {d : ℕ} [NeZero d] {Ω : Type*}
    (Q : TriadicCube d) (a : Ω → TriadicCoeffFamily d) (S : {r : ℝ // 0 < r})
    {t : ℝ} (ht : 0 < t) :
    {ω | 10 * (1 + t) ^ 2 < relativeCoarseEllipticity Q (a ω) (1 / 32) S} ⊆
      {ω | t < Book.Ch02.HomogenizationErrorOnCube Q (1 / 64) .infinity (.finite 2)
        (a ω) (scalarMatrix S.1)} := by
  intro ω hω
  let F := Book.Ch02.HomogenizationErrorOnCube Q (1 / 64) .infinity (.finite 2)
    (a ω) (scalarMatrix S.1)
  have h := Tiling.tiling_index_comparison Q (a ω) S (u := 1 / 64) (by norm_num)
  norm_num only [show (2 : ℝ) * (1 / 64) = 1 / 32 by norm_num] at h
  change _ ≤ 4 + 6 * F ^ 2 at h
  have hf : 0 ≤ F := by
    dsimp only [F, Book.Ch02.HomogenizationErrorOnCube, Book.Ch02.HomogenizationError,
      Book.Ch02.HomogenizationErrorFinite]
    apply Real.rpow_nonneg
    apply tsum_nonneg
    intro n
    apply mul_nonneg
    · rw [geometricWeight_eq_old]
      exact Homogenization.geometricWeight_nonneg n (by norm_num)
    · exact Real.rpow_nonneg (Book.Ch02.scaleResponseAtScale_infinity_nonneg Q
        (sub_le_self _ (Int.natCast_nonneg n)) _ _) _
  change t < F
  by_contra! hle
  have hsq := pow_le_pow_left₀ hf hle 2
  change _ < relativeCoarseEllipticity Q (a ω) (1 / 32) S at hω
  nlinarith only [h, hω, hsq, ht.le, sq_nonneg t]

/-- At scale at depth l above the cutoff, the probability of exceeding
either the defect level t or the corresponding ellipticity level is bounded
by the number of tiles times a disorder-exponential bound. The defect has
Lᵖ size √γ at each fixed p and l. -/
theorem cutoff_large_cube_tail_and_moment (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
      (∀ t : ℝ, 0 < t → ∃ b : ℝ, 0 < b ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
            (Q : TriadicCube d) (l : ℕ) (z : Vec d) (adjoint : Bool) (ν : {v : ℝ // 0 < v}),
            letI : NeZero d := ⟨by have := (cutoffABKModel P hP ν).shellPrefix.dimension; omega⟩
            let M := cutoffABKModel P hP ν
            let m := Q.scale - (l : ℤ)
            let S := effectiveDiffusivity P hP m ν
            let T := Cutoff.translateCutoffSample z ∘
              (if adjoint then Cutoff.negateCutoffSample else id)
            let a := fun ω => Cutoff.coefficientCutoffTriadicCoeffFamily M m (T ω)
            let μ := (Cutoff.cutoffSampleLaw M).toMeasure
            let E := fun ω => HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
              (a ω) (scalarMatrix S.1)
            let Z := fun ω => relativeCoarseEllipticity Q (a ω) (1 / 32) S
            μ.real {ω | t < E ω} + μ.real {ω | 10 * (1 + t) ^ 2 < Z ω} ≤
              4 * Real.exp 1 * (3 : ℝ) ^ (d * l) * Real.exp (-b / γ)) ∧
      (∀ p : ℝ, 1 ≤ p → ∀ l : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
            (Q : TriadicCube d) (z : Vec d) (adjoint : Bool) (ν : {v : ℝ // 0 < v}),
            letI : NeZero d := ⟨by have := (cutoffABKModel P hP ν).shellPrefix.dimension; omega⟩
            let M := cutoffABKModel P hP ν
            let m := Q.scale - (l : ℤ)
            let T := Cutoff.translateCutoffSample z ∘
              (if adjoint then Cutoff.negateCutoffSample else id)
            let E := fun ω => HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
              (Cutoff.coefficientCutoffTriadicCoeffFamily M m (T ω))
              (scalarMatrix (effectiveDiffusivity P hP m ν : ℝ))
            eLpNorm E (ENNReal.ofReal p) (Cutoff.cutoffSampleLaw M).toMeasure ≤
              ENNReal.ofReal (C * Real.sqrt γ)) := by
  obtain ⟨g₁, hg₁, hg₁s, htail₁, hnorm₁⟩ :=
    cutoff_large_cube_defect d cstar hcstar (1 / 64) (1 / 32) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨g₂, hg₂, _, htail₂, hnorm₂⟩ :=
    cutoff_large_cube_defect d cstar hcstar (1 / 128) (1 / 64) (by norm_num) (by norm_num) (by norm_num)
  let g := min g₁ g₂
  refine ⟨g, lt_min hg₁ hg₂, (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans hg₁s, ?_, ?_⟩
  · intro t ht
    obtain ⟨b₁, hb₁, ht₁⟩ := htail₁ t ht
    obtain ⟨b₂, hb₂, ht₂⟩ := htail₂ t ht
    let b := min b₁ b₂
    refine ⟨b, lt_min hb₁ hb₂, ?_⟩
    intro γ hγ hγg P hP Q l z adjoint ν M m S T a μ E Z
    let : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
    let F (v : ℝ) := fun ω => Book.Ch02.HomogenizationErrorOnCube Q v .infinity (.finite 2)
      (Cutoff.coefficientCutoffTriadicCoeffFamily M m ω) (scalarMatrix S.1)
    have hT : MeasurePreserving T μ μ := cutoff_preserving_orientation M z adjoint
    have hσ : S = Annealed.sigmaBar M m := effectiveDiffusivity_eq_sigmaBar P hP m ν
    have hg₁' := hγg.trans (min_le_left _ _)
    have hg₂' := hγg.trans (min_le_right _ _)
    obtain ⟨C₁, _, hn₁⟩ := hnorm₁ 1 le_rfl l
    obtain ⟨C₂, _, hn₂⟩ := hnorm₂ 1 le_rfl l
    have hnF₁ : MemLp (F (1 / 32)) (ENNReal.ofReal 1) μ := by
      rw [memLp_iff]
      dsimp only [F]
      rw [hσ]
      exact (hn₁ γ hγ hg₁' P hP Q ν).trans_lt ENNReal.ofReal_lt_top
    have hnF₂ : MemLp (F (1 / 64)) (ENNReal.ofReal 1) μ := by
      rw [memLp_iff]
      dsimp only [F]
      rw [hσ]
      exact (hn₂ γ hγ hg₂' P hP Q ν).trans_lt ENNReal.ofReal_lt_top
    have hE : μ.real {ω | t < E ω} ≤
        2 * Real.exp 1 * (3 : ℝ) ^ (d * l) * Real.exp (-b₁ / γ) := by
      change μ.real {ω | t < F (1 / 32) (T ω)} ≤ _
      rw [cutoff_preserving_real_tail hT hnF₁.aestronglyMeasurable.aemeasurable]
      dsimp only [F]
      rw [hσ]
      exact ht₁ γ hγ hg₁' P hP Q l ν
    have hsub : {ω | 10 * (1 + t) ^ 2 < Z ω} ⊆ {ω | t < F (1 / 64) (T ω)} :=
      cutoff_ellipticity_tail_subset Q a S ht
    have hZ : μ.real {ω | 10 * (1 + t) ^ 2 < Z ω} ≤
        2 * Real.exp 1 * (3 : ℝ) ^ (d * l) * Real.exp (-b₂ / γ) := by
      refine (measureReal_mono hsub).trans ?_
      rw [cutoff_preserving_real_tail hT hnF₂.aestronglyMeasurable.aemeasurable]
      dsimp only [F]
      rw [hσ]
      exact ht₂ γ hγ hg₂' P hP Q l ν
    have hbase : 0 ≤ 2 * Real.exp 1 * (3 : ℝ) ^ (d * l) := by positivity
    have hm (x : ℝ) (hx : b ≤ x) : Real.exp (-x / γ) ≤ Real.exp (-b / γ) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hx) hγ.le)
    exact (add_le_add (hE.trans (mul_le_mul_of_nonneg_left (hm b₁ (min_le_left _ _)) hbase))
      (hZ.trans (mul_le_mul_of_nonneg_left (hm b₂ (min_le_right _ _)) hbase))).trans_eq (by ring)
  · intro p hp l
    obtain ⟨C, hC, hnorm⟩ := hnorm₁ p hp l
    refine ⟨C, hC, ?_⟩
    intro γ hγ hγg P hP Q z adjoint ν M m T E
    let : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
    let F := fun ω => Book.Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
      (Cutoff.coefficientCutoffTriadicCoeffFamily M m ω) (scalarMatrix (Annealed.sigmaBar M m : ℝ))
    let μ := (Cutoff.cutoffSampleLaw M).toMeasure
    have ht : MeasurePreserving T μ μ := cutoff_preserving_orientation M z adjoint
    have h : eLpNorm F (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * Real.sqrt γ) :=
      hnorm γ hγ (hγg.trans (min_le_left _ _)) P hP Q ν
    have hm : MemLp F (ENNReal.ofReal p) μ := memLp_iff.mpr (h.trans_lt ENNReal.ofReal_lt_top)
    have hσ := effectiveDiffusivity_eq_sigmaBar P hP m ν
    dsimp only [E]
    rw [hσ]
    change eLpNorm (F ∘ T) (ENNReal.ofReal p) μ ≤ _
    rw [eLpNorm_comp_measurePreserving hm.aestronglyMeasurable ht]
    exact h

end SpontaneousStochasticity.Composite
