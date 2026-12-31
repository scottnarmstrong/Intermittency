module

public import SpontaneousStochasticity.Interfaces.Oplimit
import SpontaneousStochasticity.CurrentOperatorLimit.Event
import SpontaneousStochasticity.Chain.Limit
import SpontaneousStochasticity.LimitSelection.InviscidFamily

/-! # The common current event for a supplied inviscid family -/

public section

namespace SpontaneousStochasticity.CurrentOperatorLimit

open Homogenization MeasureTheory Interfaces.Event Interfaces.Oplimit
open scoped ENNReal

/-- On the overlap of the current event and a supplied inviscid locus,
the two laws agree at every start. That overlap is full in the supplied
locus, and the supplied law is jointly measurable on its entire locus. -/
theorem oplimit_current_event_on_family {d : ℕ} (hd : 2 ≤ d) {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    {cells : ℕ+ → Set (ShellSequence d)} {Aop Astar Adiss : Set (ShellSequence d)}
    (hcells : ∀ M, MeasurableSet (cells M) ∧ P.toMeasure (cells M) = 1)
    (hOp : MeasurableSet Aop) (hOpOne : P.toMeasure Aop = 1)
    (hStar : MeasurableSet Astar) (hStarOne : P.toMeasure Astar = 1)
    (hDiss : MeasurableSet Adiss) (hDissOne : P.toMeasure Adiss = 1)
    (hStarReg : Astar ⊆ OmegaReg d gamma) (Lstar : Astar → Vec d → PathLaw d)
    (hSelected : selectedOnEvent hd hg hStarReg Lstar)
    (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d)
    (hvis : ∀ j nu, IsViscousPathFamily hg j nu (viscous j nu))
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma) (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P viscous A hAreg L) :
    let E := omegaCur gamma cells Aop Astar Adiss ∩ A
    MeasurableSet E ∧ P.toMeasure E = 1 ∧
    @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) ∧
    (∀ (j : A) (hj : j.1 ∈ E), ∀ x, L j x = Lstar ⟨j.1, hj.1.1.2⟩ x) ∧
    (∀ᵐ j : A ∂P.toMeasure.comap ((↑) : A → ShellSequence d),
      ∃ hj : j.1 ∈ E, L j = Lstar ⟨j.1, hj.1.1.2⟩) := by
  intro E
  obtain ⟨hCur, hCurOne⟩ := currentsEventStmt_cond d gamma cstar P hP
    cells Aop Astar Adiss hcells hOp hOpOne hStar hStarOne hDiss hDissOne
  have hA := hL.2.1
  have hAOne := hL.2.2.1
  have hE : MeasurableSet E := hCur.inter hA
  have hEOne : P.toMeasure E = 1 := (mem_ae_iff_prob_eq_one hE).1
    (Filter.inter_mem ((mem_ae_iff_prob_eq_one hCur).2 hCurOne)
      ((mem_ae_iff_prob_eq_one hA).2 hAOne))
  have heq (j : A) (hj : j.1 ∈ E) : L j = Lstar ⟨j.1, hj.1.1.2⟩ :=
    LimitSelection.isInviscidLimitFamily_eq_selectedPathLaw hd hg hvis hL j
      (hSelected ⟨j.1, hj.1.1.2⟩)
  refine ⟨hE, hEOne, Chain.chain_measurable_limit hd hg hvis hL,
    fun j hj x => congrFun (heq j hj) x, ?_⟩
  let val : A → ShellSequence d := Subtype.val
  let μ := P.toMeasure.comap val
  have hval : MeasurableEmbedding val := MeasurableEmbedding.subtype_coe hA
  have hμ : IsProbabilityMeasure μ := ⟨by
    rw [hval.comap_apply, Set.image_univ, Subtype.range_coe, hAOne]⟩
  have hvalE : val '' (val ⁻¹' E) = E := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    exact Set.inter_eq_left.mpr Set.inter_subset_right
  have hμE : μ (val ⁻¹' E) = 1 := by rw [hval.comap_apply, hvalE, hEOne]
  have hae : ∀ᵐ j : A ∂μ, j.1 ∈ E :=
    (mem_ae_iff_prob_eq_one (hE.preimage hval.measurable)).2 hμE
  exact hae.mono fun j hj => ⟨hj, heq j hj⟩

end SpontaneousStochasticity.CurrentOperatorLimit
