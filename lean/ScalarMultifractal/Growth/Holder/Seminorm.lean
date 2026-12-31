module

public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Measurability of the Hölder seminorm of a random continuous function

The Hölder seminorm of a continuous function on a separable space is the supremum of the difference
quotients over a countable dense set of pairs, hence a measurable function of the values.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace ScalarMultifractal.Growth.Holder

/-- The Hölder seminorm of a continuous function is the supremum of its difference quotients over
the pairs of a dense sequence. -/
theorem eHolderNorm_eq_iSup_denseSeq {X Y : Type*} [MetricSpace X] [SeparableSpace X] [Nonempty X]
    [MetricSpace Y] (r : ℝ≥0) {f : X → Y} (hf : Continuous f) :
    eHolderNorm r f = ⨆ (i : ℕ) (j : ℕ), edist (f (denseSeq X i)) (f (denseSeq X j)) /
      edist (denseSeq X i) (denseSeq X j) ^ (r : ℝ) := by
  set g := ⨆ (i : ℕ) (j : ℕ), edist (f (denseSeq X i)) (f (denseSeq X j)) /
    edist (denseSeq X i) (denseSeq X j) ^ (r : ℝ) with hg
  refine le_antisymm ?_ (iSup₂_le fun i j ↦ le_iInf₂ fun C hC ↦ ENNReal.div_le_of_le_mul (hC _ _))
  rcases eq_or_ne g ⊤ with htop | htop
  · exact htop ▸ le_top
  lift g to ℝ≥0 using htop with C hCg
  refine HolderWith.eHolderNorm_le fun x y ↦ ?_
  have hcl : IsClosed {p : X × X | edist (f p.1) (f p.2) ≤ C * edist p.1 p.2 ^ (r : ℝ)} :=
    isClosed_le (by fun_prop) ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      (ENNReal.continuous_rpow_const.comp continuous_edist))
  have hd : DenseRange (Prod.map (denseSeq X) (denseSeq X)) :=
    (denseRange_denseSeq X).prodMap (denseRange_denseSeq X)
  refine hd.induction_on (p := fun p : X × X ↦ edist (f p.1) (f p.2) ≤
    C * edist p.1 p.2 ^ (r : ℝ)) (x, y) hcl ?_
  rintro ⟨i, j⟩
  simp only [Prod.map_apply]
  have hle : edist (f (denseSeq X i)) (f (denseSeq X j)) /
      edist (denseSeq X i) (denseSeq X j) ^ (r : ℝ) ≤ C :=
    hg ▸ le_iSup₂ (f := fun i j ↦ edist (f (denseSeq X i)) (f (denseSeq X j)) /
      edist (denseSeq X i) (denseSeq X j) ^ (r : ℝ)) i j
  rcases eq_or_ne (denseSeq X i) (denseSeq X j) with h | h
  · simp [h]
  · exact (ENNReal.div_le_iff_le_mul
      (Or.inl (ENNReal.rpow_pos (edist_pos.2 h) (edist_ne_top _ _)).ne')
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg r.2 (edist_ne_top _ _)))).1 hle

/-- The Hölder seminorm of a random continuous function is a.e. measurable once every value is. -/
theorem aemeasurable_eHolderNorm {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [MetricSpace X]
    [SeparableSpace X] [Nonempty X] (r : ℝ≥0) {F : Ω → X → ℝ} (hc : ∀ ω, Continuous (F ω))
    (hm : ∀ x, AEMeasurable (fun ω ↦ F ω x) μ) :
    AEMeasurable (fun ω ↦ eHolderNorm r (F ω)) μ := by
  simp_rw [fun ω ↦ eHolderNorm_eq_iSup_denseSeq r (hc ω)]
  exact AEMeasurable.iSup fun i ↦ AEMeasurable.iSup fun j ↦ ((hm _).edist (hm _)).div_const _

end ScalarMultifractal.Growth.Holder
