module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.Lindelof

/-! # Measurability of square-integrable spatial slices -/

public section

namespace SpontaneousStochasticity.Dirmean

open MeasureTheory
open scoped ENNReal

private theorem dirichlet_measurable_of_edist {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : Ω → E} (hf : ∀ z, Measurable (fun ω => edist (f ω) z)) : Measurable f := by
  refine measurable_of_isOpen fun U hU => ?_
  let V := {zr : E × ℝ≥0∞ | Metric.eball zr.1 zr.2 ⊆ U}
  let B := fun p : V => Metric.eball p.1.1 p.1.2
  have hc : U ⊆ ⋃ j, B j := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := EMetric.isOpen_iff.mp hU x hx
    exact Set.mem_iUnion.mpr ⟨⟨(x, r), hsub⟩, Metric.mem_eball_self hr⟩
  obtain ⟨J, hJ, hcov⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover B
    (fun _ => Metric.isOpen_eball) hc
  have he : U = ⋃ j ∈ J, B j :=
    Set.Subset.antisymm hcov (Set.iUnion₂_subset fun j _ => j.2)
  rw [he, Set.preimage_iUnion]
  simp_rw [Set.preimage_iUnion]
  exact MeasurableSet.biUnion hJ fun j _ => measurableSet_lt (hf j.1.1) measurable_const

private theorem dirichlet_measurable_eLpNorm_slice {Ω X E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {η : Measure X} [SFinite η] {g : Ω → X → E}
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun ω => eLpNorm (g ω) 2 η) := by
  have hm : Measurable (fun ω => ∫⁻ x, ‖g ω x‖ₑ ^ (2 : ℝ) ∂η) :=
    ((hg.enorm).pow_const (2 : ℝ)).lintegral_prod_right
  have hf (ω) : eLpNorm (g ω) 2 η = (∫⁻ x, ‖g ω x‖ₑ ^ (2 : ℝ) ∂η) ^ (1 / 2 : ℝ) := by
    have H : AEStronglyMeasurable (g ω) η :=
      (hg.comp (measurable_prodMk_left : Measurable (Prod.mk ω : X → Ω × X))).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) H]
    norm_num
  simp_rw [hf]
  exact hm.pow_const _

/-- A jointly measurable field gives measurable L² classes on the slices
where its spatial norm is finite. -/
theorem exists_dirichlet_measurable_l2_slice {Ω X E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {η : Measure X} [IsFiniteMeasure η] {g : Ω → X → E}
    (hg : Measurable (Function.uncurry g)) :
    ∃ G : Ω → Lp E 2 η, @Measurable _ _ _ (borel _) G ∧
      ∀ ω (hω : MemLp (g ω) 2 η), G ω = hω.toLp (g ω) := by
  classical
  let : MeasurableSpace (Lp E 2 η) := borel (Lp E 2 η)
  let : BorelSpace (Lp E 2 η) := ⟨rfl⟩
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : TopologicalSpace.SeparableSpace E := inferInstance
  let G (ω : Ω) : Lp E 2 η := if hω : MemLp (g ω) 2 η then hω.toLp (g ω) else 0
  refine ⟨G, dirichlet_measurable_of_edist ?_, fun ω hω => dite_eq_left hω⟩
  intro v
  have hgs : MeasurableSet {ω | MemLp (g ω) 2 η} :=
    measurableSet_lt (dirichlet_measurable_eLpNorm_slice hg) measurable_const
  have hdiff : Measurable (fun ω => eLpNorm (g ω - (v : X → E)) 2 η) :=
    dirichlet_measurable_eLpNorm_slice (hg.sub ((Lp.stronglyMeasurable v).measurable.comp measurable_snd))
  have he (ω : Ω) : edist (G ω) v =
      (if MemLp (g ω) 2 η then eLpNorm (g ω - (v : X → E)) 2 η else edist 0 v) := by
    by_cases h : MemLp (g ω) 2 η
    · dsimp only [G]
      rw [dite_eq_left h, ite_eq_left h]
      have hv : (Lp.memLp v).toLp (v : X → E) = v := Lp.toLp_coeFn v (Lp.memLp v)
      exact (congrArg (edist (h.toLp (g ω))) hv.symm).trans (Lp.edist_toLp_toLp _ _ _ _)
    · dsimp only [G]
      rw [dite_eq_right h, ite_eq_right h]
  simp_rw [he]
  exact hdiff.ite hgs measurable_const

end SpontaneousStochasticity.Dirmean
