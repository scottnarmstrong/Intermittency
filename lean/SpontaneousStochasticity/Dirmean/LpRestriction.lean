module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # Restriction of classes to a smaller measure -/

public section

namespace SpontaneousStochasticity.Dirmean

open MeasureTheory
open scoped ENNReal

/-- Restricting an order-two class to a dominated measure is continuous
and agrees almost everywhere for the smaller measure. -/
theorem exists_dirichlet_Lp_restriction {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ ν : Measure X} (h : μ ≤ ν) :
    ∃ R : Lp E 2 ν → Lp E 2 μ, Continuous R ∧
      ∀ p : Lp E 2 ν, (R p : X → E) =ᵐ[μ] (p : X → E) := by
  let R (p : Lp E 2 ν) : Lp E 2 μ := ((Lp.memLp p).mono_measure h).toLp p
  have hR (p : Lp E 2 ν) : (R p : X → E) =ᵐ[μ] (p : X → E) :=
    ((Lp.memLp p).mono_measure h).coeFn_toLp
  have hLip : LipschitzWith 1 R := by
    apply LipschitzWith.of_edist_le
    intro p q
    change edist (((Lp.memLp p).mono_measure h).toLp p)
      (((Lp.memLp q).mono_measure h).toLp q) ≤ edist p q
    rw [Lp.edist_toLp_toLp, Lp.edist_def]
    exact eLpNorm_mono_measure _ h
  exact ⟨R, hLip.continuous, hR⟩

end SpontaneousStochasticity.Dirmean
