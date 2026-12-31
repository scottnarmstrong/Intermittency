module

public import MatrixChaos.Frozen.Defs.IsEnergyLimit
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Bases

/-! Agreement of continuous versions and uniqueness of their vague energy limits. -/

public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped NNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Two continuous versions have equal energies for every time and test function
on a common event of full probability. -/
theorem ae_energyM_eq_of_contJointVersion
    (hE : IsContJointVersion hX β E) (hE' : IsContJointVersion hX β E') :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ),
      energyM σS2 σΩ2 β E t f ω = energyM σS2 σΩ2 β E' t f ω := by
  have h (n : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume,
      E (denseSeq ℝ≥0 n) ω x = E' (denseSeq ℝ≥0 n) ω x := by
    let t := denseSeq ℝ≥0 n
    have hm : MeasurableSet {p : Ω × EuclideanSpace ℝ (Fin d) | E t p.1 p.2 = E' t p.1 p.2} := by
      have hs : {p : Ω × EuclideanSpace ℝ (Fin d) | E t p.1 p.2 = E' t p.1 p.2} =
          ⋂ i : Fin d, ⋂ j : Fin d, {p | E t p.1 p.2 i j = E' t p.1 p.2 i j} := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h i j => congrArg (fun A => A i j) h, Matrix.ext⟩
      rw [hs]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_eq_fun ((hE.2.2.1 t).eval.eval) ((hE'.2.2.1 t).eval.eval)
    exact (Measure.ae_ae_comm hm).2 <|
      ae_of_all _ fun x => (hE.2.2.2 t x).trans (hE'.2.2.2 t x).symm
  filter_upwards [ae_all_iff.2 h] with ω hω
  have hx : ∀ᵐ x ∂volume, ∀ t, E t ω x = E' t ω x := by
    filter_upwards [ae_all_iff.2 hω] with x hx
    intro t
    exact (denseRange_denseSeq ℝ≥0).induction_on
      (p := fun s => E s ω x = E' s ω x) t
      (isClosed_eq (hE.2.1 ω x) (hE'.2.1 ω x)) hx
  intro t f
  ext i j
  apply integral_congr_ae
  filter_upwards [hx] with x hx
  simp only [energyDensity, hx t]

end MatrixChaos.Energy
