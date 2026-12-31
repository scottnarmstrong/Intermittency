module

public import MatrixChaos.Composition.Backward.Freezing
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import MatrixChaos.Common.Law.NullSets
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Measurable representatives of backward Euler limits remain measurable
for the null-set augmented interval σ-algebra. -/

public section

open MeasureTheory Filter
open scoped NNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {s t : ℝ≥0}

/-- An ambient-measurable limit in probability of interval-measurable functions
is itself interval-measurable. -/
theorem backFlow_measurable_limit (hW : IsCompNoise P W Q) {F : Type*}
    [MetricSpace F] [CompleteSpace F] [Nonempty F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {A : ℕ → Ω → F} {L : Ω → F}
    (hA : ∀ n, Measurable[compSigma P W s t] (A n)) (hL : Measurable L)
    (h : TendstoInMeasure P A atTop L) : Measurable[compSigma P W s t] L := by
  obtain ⟨i, _, hi⟩ := h.exists_seq_tendsto_ae
  let L' (ω : Ω) := limUnder atTop (fun n => A (i n) ω)
  have hL' : Measurable[compSigma P W s t] L' := by
    let _ : MeasurableSpace Ω := compSigma P W s t
    exact (StronglyMeasurable.limUnder (l := atTop) fun n => (hA (i n)).stronglyMeasurable).measurable
  have he : L =ᵐ[P] L' := hi.mono fun ω hω => hω.limUnder_eq.symm
  have hm := measurable_sup_nullSets_of_ae_eq (backFlow_compSigma_le hW s t) hL hL' he
  have hsig : compSigma P W s t ⊔ MeasurableSpace.generateFrom {a | MeasurableSet a ∧ P a = 0} =
      compSigma P W s t := by
    unfold compSigma
    rw [sup_assoc, sup_idem]
  exact hsig ▸ hm

end MatrixChaos
