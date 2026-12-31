module

public import SpontaneousStochasticity.Interfaces.Oplimit
import SpontaneousStochasticity.Provider.OmegaRegProperties

/-! # The common current event and its bounded-viscosity subsequence -/

public section

namespace SpontaneousStochasticity.CurrentOperatorLimit

open Filter MeasureTheory Interfaces.Oplimit
open scoped ENNReal

/-- The intersection at line 209 is measurable and has full probability.
This interface takes the component events with their measure properties. -/
theorem currentsEventStmt_cond : currentsEventStmt := by
  intro d gamma cstar P hP cells Aop Astar Adiss hCells hOp hOpOne
    hStar hStarOne hDiss hDissOne
  obtain ⟨hReg, hRegOne, _, _, _⟩ := Provider.omegaReg_properties P hP
  have hAll : MeasurableSet (⋂ M, cells M) :=
    MeasurableSet.iInter fun M => (hCells M).1
  have hAllAe : (⋂ M, cells M) ∈ ae P.toMeasure := by
    change ∀ᵐ j ∂P.toMeasure, j ∈ ⋂ M, cells M
    simp only [Set.mem_iInter]
    exact ae_all_iff.2 fun M => (mem_ae_iff_prob_eq_one (hCells M).1).2 (hCells M).2
  have hMeas : MeasurableSet (omegaCur gamma cells Aop Astar Adiss) :=
    (((hReg.inter hAll).inter hOp).inter hStar).inter hDiss
  refine ⟨hMeas, (mem_ae_iff_prob_eq_one hMeas).1 ?_⟩
  exact inter_mem (inter_mem (inter_mem (inter_mem
      ((mem_ae_iff_prob_eq_one hReg).2 hRegOne) hAllAe)
    ((mem_ae_iff_prob_eq_one hOp).2 hOpOne))
    ((mem_ae_iff_prob_eq_one hStar).2 hStarOne))
    ((mem_ae_iff_prob_eq_one hDiss).2 hDissOne)

/-- The finite liminf on the current event gives a single increasing
sequence and bound for the sample and cube before choosing the data. -/
theorem currentsBoundedViscositiesStmt_cond : currentsBoundedViscositiesStmt := by
  intro d gamma hg cells Aop Astar Adiss hCells j hj M
  have hjAll : j.1 ∈ ⋂ N, cells N := hj.1.1.1.2
  obtain ⟨B, indices, hB, hmono, hbound⟩ :=
    Cellprob.cellprob_bounded_dyadic_subsequence
      (hCells M j (Set.mem_iInter.1 hjAll M)).2.1
  exact ⟨indices, B, hmono, hB, hbound⟩

end SpontaneousStochasticity.CurrentOperatorLimit
