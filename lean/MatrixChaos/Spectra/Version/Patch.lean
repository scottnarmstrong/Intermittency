module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Separable.Smooth.Version.Spatial
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # The common determinant event for smooth continuous versions -/

public section

open MeasureTheory Matrix Set
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀} {β : ℝ}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The determinant of a separately continuous version is deterministic on a single
full-measure event, for all times and spatial points. -/
theorem ae_det_of_contJointVersion_of_continuous_space
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hE : IsContJointVersion hX β E) (hspace : ∀ t ω, Continuous (E t ω)) :
    ∀ᵐ ω ∂P, ∀ t x, (E t ω x).det = Real.exp (-(d * β ^ 2 * tensorH σS2 σΩ2 * t) / 2) := by
  obtain ⟨F, hF, _, hdet, _⟩ := Smooth.exists_sepChaos_spatialSmooth hd hS hΩ hne hk₀ hX β
  let D (t : ℝ≥0) : ℝ := Real.exp (-(d * β ^ 2 * tensorH σS2 σΩ2 * t) / 2)
  have hD : Continuous D := by fun_prop
  obtain ⟨times, htimes, htd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  obtain ⟨points, hpoints, hxd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin d))
  let : Countable times := htimes.to_subtype
  let : Countable points := hpoints.to_subtype
  have he (t : times) (x : points) : ∀ᵐ ω ∂P, (E t ω x).det = D t := by
    filter_upwards [hE.2.2.2 t x, hF.2 t x, hdet t] with ω h₁ h₂ h₃
    rw [h₁.trans h₂.symm]
    exact h₃ x
  filter_upwards [ae_all_iff.2 fun t => ae_all_iff.2 (he t)] with ω hω
  have ht (x : points) (t : ℝ≥0) : (E t ω x).det = D t :=
    (Set.EqOn.closure (fun s hs => hω ⟨s, hs⟩ x) (hE.2.1 ω x).matrix_det hD) (htd t)
  exact fun t x => (Set.EqOn.closure (fun y hy => ht ⟨y, hy⟩ t)
    (hspace t ω).matrix_det continuous_const) (hxd x)

/-- The common determinant event patches a jointly measurable witness with both path regularities. -/
theorem exists_isSmoothContVersion_of_spatially_smooth_witness (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (hcommon : ∃ V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsContJointVersion hX β V ∧
        ∀ t ω i j, ContDiff ℝ (⊤ : ℕ∞) fun x => V t ω x i j) :
    ∃ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsSmoothContVersion hX β E' := by
  classical
  obtain ⟨E, hE, hs⟩ := hcommon
  have hdet := ae_det_of_contJointVersion_of_continuous_space hd hS hΩ hne hk₀ hE
    (fun t ω => continuous_matrix fun i j => (hs t ω i j).continuous)
  let bad := toMeasurable P {ω | ¬ ∀ t x, (E t ω x).det =
    Real.exp (-(d * β ^ 2 * tensorH σS2 σΩ2 * t) / 2)}
  have hm : MeasurableSet bad := measurableSet_toMeasurable _ _
  have hab : ∀ᵐ ω ∂P, ω ∉ bad := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq, bad, measure_toMeasurable] using ae_iff.mp hdet
  let E' (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :=
    if ω ∈ bad then (1 : Matrix (Fin d) (Fin d) ℝ) else E t ω x
  refine ⟨E', ⟨Measurable.ite (hm.preimage measurable_fst) measurable_const hE.1,
    ?_, fun t => Measurable.ite (hm.preimage measurable_fst) measurable_const (hE.2.2.1 t),
    ?_⟩, ?_, ?_⟩
  · intro ω x
    by_cases h : ω ∈ bad
    · simpa only [E', ite_eq_left h] using
        (continuous_const : Continuous fun _ : ℝ≥0 => (1 : Matrix (Fin d) (Fin d) ℝ))
    · simpa only [E', ite_eq_right h] using hE.2.1 ω x
  · intro t x
    filter_upwards [hab, hE.2.2.2 t x] with ω h he
    simpa only [E', ite_eq_right h] using he
  · intro t ω i j
    by_cases h : ω ∈ bad
    · simp only [E', ite_eq_left h]
      exact contDiff_const
    · simpa only [E', ite_eq_right h] using hs t ω i j
  · intro t ω x
    by_cases h : ω ∈ bad
    · rw [show E' t ω x = 1 from ite_eq_left h, det_one]
      exact one_ne_zero
    · have hω : ∀ s y, (E s ω y).det =
          Real.exp (-(d * β ^ 2 * tensorH σS2 σΩ2 * s) / 2) :=
        not_not.mp fun hb => h (subset_toMeasurable _ _ hb)
      rw [show E' t ω x = E t ω x from ite_eq_right h, hω]
      exact Real.exp_ne_zero _

end MatrixChaos
