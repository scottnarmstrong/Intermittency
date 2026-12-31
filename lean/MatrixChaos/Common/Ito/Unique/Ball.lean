module

public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Analysis.Matrix.MeasurableSpace
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Predictable truncation events of a continuous adapted process

`itoPathBall D n s` is the event `{sup_{u ≤ s} |D u|_F ≤ n}`.  It is `𝓕 s`-measurable when `D` is
continuous and adapted, decreases in `s`, and exhausts `Ω` as `n → ∞`: it replaces the stopping time
`inf{t : |D_t| ≥ n}` in localization arguments, with the indicator `1_{s_j < τ}` of the stopped
Riemann sum replaced by the `𝓕 s_j`-measurable indicator of this event.
-/

public section
open Set Filter MeasureTheory
open scoped NNReal

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*}

/-- The event that the path of `D` stays in the closed Frobenius ball of radius `n` up to time `s`. -/
@[expose] def itoPathBall (D : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (n : ℝ) (s : ℝ≥0) : Set Ω :=
  {ω | ∀ u ≤ s, frobNorm (D u ω) ≤ n}

theorem itoPathBall_anti {D : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {n : ℝ} {s t : ℝ≥0} (hst : s ≤ t) :
    itoPathBall D n t ⊆ itoPathBall D n s := fun _ hω u hu => hω u (hu.trans hst)

/-- A countable set whose closure contains `[0, Λ]`. -/
theorem exists_countable_closure_Iic (Λ : ℝ≥0) :
    ∃ S : Set ℝ≥0, S.Countable ∧ S ⊆ Iic Λ ∧ Iic Λ ⊆ closure S := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (Iic Λ)
  refine ⟨Subtype.val '' D, hDc.image _, by rintro _ ⟨u, -, rfl⟩; exact u.2, fun u hu => ?_⟩
  have := hD ⟨u, hu⟩
  rwa [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image] at this

/-- A continuous function on `[0, Λ]` with values in a closed set on a set `S` with closure
containing `[0, Λ]` has values in that set on all of `[0, Λ]`. -/
theorem forall_mem_of_countable_closure {E : Type*} [TopologicalSpace E] {Λ : ℝ≥0} {f : ℝ≥0 → E}
    (hf : ContinuousOn f (Iic Λ)) {C : Set E} (hC : IsClosed C) {S : Set ℝ≥0} (hS : S ⊆ Iic Λ)
    (hd : Iic Λ ⊆ closure S) (h : ∀ u ∈ S, f u ∈ C) : ∀ u ≤ Λ, f u ∈ C := fun u hu =>
  closure_minimal (image_subset_iff.2 h) hC
    (((hf u hu).mono hS).mem_closure_image (hd hu))

variable {D : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Λ : ℝ≥0}

private theorem itoUnique_continuous_frobNorm :
    Continuous (frobNorm : Matrix (Fin d) (Fin d) ℝ → ℝ) := by
  simpa only [Real.rpow_one] using (continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one)

/-- Adaptedness of the truncation event. -/
theorem measurableSet_itoPathBall {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (hDa : ∀ t ≤ Λ, Measurable[𝓕 t] (D t)) (hDc : ∀ ω, ContinuousOn (fun s => D s ω) (Iic Λ))
    (n : ℝ) {s : ℝ≥0} (hs : s ≤ Λ) : MeasurableSet[𝓕 s] (itoPathBall D n s) := by
  obtain ⟨S, hSc, hSs, hSd⟩ := exists_countable_closure_Iic s
  have he : itoPathBall D n s = ⋂ u ∈ S, {ω | frobNorm (D u ω) ≤ n} := by
    ext ω
    simp only [itoPathBall, mem_ofPred_eq, mem_iInter]
    refine ⟨fun h u hu => h u (hSs hu), fun h => ?_⟩
    exact forall_mem_of_countable_closure
      (itoUnique_continuous_frobNorm.comp_continuousOn ((hDc ω).mono (Iic_subset_Iic.2 hs)))
      isClosed_Iic hSs hSd h
  rw [he]
  refine MeasurableSet.biInter hSc fun u hu => ?_
  have hm : Measurable[𝓕 s] (D u) := (hDa u ((hSs hu).trans hs)).mono (𝓕.mono (hSs hu)) le_rfl
  exact measurableSet_le (itoUnique_continuous_frobNorm.measurable.comp hm) measurable_const

/-- Every continuous path stays in some ball up to time `s`. -/
theorem exists_mem_itoPathBall (hDc : ∀ ω, ContinuousOn (fun s => D s ω) (Iic Λ)) {s : ℝ≥0}
    (hs : s ≤ Λ) (ω : Ω) : ∃ n : ℕ, ω ∈ itoPathBall D n s := by
  have hcomp : IsCompact (Iic s) := by
    have : Icc (0 : ℝ≥0) s = Iic s := by ext; simp
    rw [← this]; exact isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
    (itoUnique_continuous_frobNorm.comp_continuousOn ((hDc ω).mono (Iic_subset_Iic.2 hs)))
  obtain ⟨n, hn⟩ := exists_nat_ge C
  exact ⟨n, fun u hu => (le_abs_self _).trans ((hC u hu).trans hn)⟩
end MatrixChaos
