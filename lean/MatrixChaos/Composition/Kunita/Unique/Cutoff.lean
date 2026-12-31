module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! # The running-supremum cutoff of two continuous paths

`kunitaBall X X' R s u` is the event that the paths `X`, `X'` stay in the closed ball of radius `R`
during `[s, u]`. It decreases in `u`, is measurable for any σ-algebra for which the paths are
adapted (a countable dense set of times suffices by continuity), and every `ω` lies in it for `R`
large (`sections/07-pf-composition.tex:3`: stopping at the exit time of a ball, in the form of a
predictable cutoff, which needs no stopping times).
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace MatrixChaos

variable {Ω E : Type*} [NormedAddCommGroup E]

/-- The paths `X`, `X'` stay in the closed ball of radius `R` on `[s, u]`. -/
@[expose] def kunitaBall (X X' : ℝ≥0 → Ω → E) (R : ℝ) (s u : ℝ≥0) : Set Ω :=
  {ω | ∀ r ∈ Icc s u, ‖X r ω‖ ≤ R ∧ ‖X' r ω‖ ≤ R}

theorem kunitaBall_anti {X X' : ℝ≥0 → Ω → E} {R : ℝ} {s u u' : ℝ≥0} (h : u ≤ u') :
    kunitaBall X X' R s u' ⊆ kunitaBall X X' R s u :=
  fun _ hω r hr => hω r ⟨hr.1, hr.2.trans h⟩

theorem kunitaBall_norm_le {X X' : ℝ≥0 → Ω → E} {R : ℝ} {s u r : ℝ≥0} (hr : r ∈ Icc s u) {ω : Ω}
    (hω : ω ∈ kunitaBall X X' R s u) : ‖X r ω‖ ≤ R ∧ ‖X' r ω‖ ≤ R := hω r hr

/-- Continuous paths are bounded on `[s, u]`. -/
theorem exists_nat_mem_kunitaBall {X X' : ℝ≥0 → Ω → E} {s u : ℝ≥0}
    (hX : ∀ ω, ContinuousOn (fun r => X r ω) (Icc s u))
    (hX' : ∀ ω, ContinuousOn (fun r => X' r ω) (Icc s u)) (ω : Ω) :
    ∃ R : ℕ, ω ∈ kunitaBall X X' R s u := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn (isCompact_Icc (a := s) (b := u)) (hX ω)
  obtain ⟨C', hC'⟩ := IsCompact.exists_bound_of_continuousOn (isCompact_Icc (a := s) (b := u)) (hX' ω)
  obtain ⟨R, hR⟩ := exists_nat_ge (max C C')
  exact ⟨R, fun r hr => ⟨(hC r hr).trans ((le_max_left _ _).trans hR),
    (hC' r hr).trans ((le_max_right _ _).trans hR)⟩⟩

/-- The cutoff event is measurable for any σ-algebra making the paths adapted on `[s, u]`. -/
theorem measurableSet_kunitaBall {𝓖 : MeasurableSpace Ω} {X X' : ℝ≥0 → Ω → E} {R : ℝ}
    {s u : ℝ≥0} [MeasurableSpace E] [OpensMeasurableSpace E]
    (hXm : ∀ r ∈ Icc s u, Measurable[𝓖] (X r)) (hXm' : ∀ r ∈ Icc s u, Measurable[𝓖] (X' r))
    (hX : ∀ ω, ContinuousOn (fun r => X r ω) (Icc s u))
    (hX' : ∀ ω, ContinuousOn (fun r => X' r ω) (Icc s u)) :
    MeasurableSet[𝓖] (kunitaBall X X' R s u) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc s u)
  have key : kunitaBall X X' R s u =
      ⋂ r ∈ (Subtype.val '' D : Set ℝ≥0), {ω | ‖X r ω‖ ≤ R ∧ ‖X' r ω‖ ≤ R} := by
    ext ω
    simp only [kunitaBall, mem_ofPred_eq, mem_iInter, mem_image, forall_exists_index, and_imp]
    refine ⟨fun h r q hq hqr => hqr ▸ h q q.2, fun h r hr => ?_⟩
    have hcl : IsClosed {q : Icc s u | ‖X q ω‖ ≤ R ∧ ‖X' q ω‖ ≤ R} :=
      (isClosed_le (((hX ω).domRestrict).norm) continuous_const).inter
        (isClosed_le (((hX' ω).domRestrict).norm) continuous_const)
    have := closure_minimal (s := D) (fun q hq => h q q hq rfl) hcl
    rw [hDd.closure_eq] at this
    exact this (mem_univ ⟨r, hr⟩)
  rw [key]
  refine MeasurableSet.biInter (hDc.image _) fun r hr => ?_
  obtain ⟨q, -, rfl⟩ := hr
  exact (measurableSet_le (hXm q q.2).norm measurable_const).inter
    (measurableSet_le (hXm' q q.2).norm measurable_const)

end MatrixChaos
