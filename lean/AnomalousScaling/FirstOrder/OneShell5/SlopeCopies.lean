module

public import AnomalousScaling.FirstOrder.OneShell5.CapCopies

/-!
# Measurable slope norms on the joint sample

Use the measurable version from the proof of Proposition 3.16(a) to
form the exceptional-event remainder. Both evaluations of that version
agree almost surely with the slopes in the proposition.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The sum of the two norms in the exceptional contribution, using
the measurable versions of the slopes. -/
@[expose] noncomputable def oneShellSlopeSize {d : ℕ} [NeZero d] (M : ABKModel d)
    {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (k : ℤ) (z : (ℤ → ShellField d) × ShellField d × ShellField d) : ℝ≥0∞ :=
  ENNReal.ofReal (matrixOperatorNorm (osaG M hs i m z.1) +
    matrixOperatorNorm (osaG M hs i m (Function.update z.1 k z.2.1)))

/-- The exceptional contribution uses the exact slope norms almost surely. -/
theorem oneShell_slopeSize_ae {d : ℕ} [NeZero d] (M : ABKModel d)
    {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (k : ℤ) :
    let ν := Measure.map (fun ω : ℤ → ShellField d ↦ ω k) M.P.toMeasure
    Measurable (oneShellSlopeSize M hs i k) ∧
      (oneShellSlopeSize M hs i k =ᵐ[M.P.toMeasure.prod (ν.prod ν)] fun z ↦
        ENNReal.ofReal (matrixOperatorNorm (coarseSlope M hs i z.1) +
          matrixOperatorNorm (resampledSlope M hs i k z.1 z.2.1))) := by
  intro ν
  let Ω := (ℤ → ShellField d) × ShellField d × ShellField d
  let P := M.P.toMeasure
  have hmk : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmk.aemeasurable).2 inferInstance
  have hfst : MeasurePreserving (Prod.fst : Ω → ℤ → ShellField d)
      (P.prod (ν.prod ν)) P := measurePreserving_fst
  have hu : MeasurePreserving (fun z : Ω ↦ Function.update z.1 k z.2.1)
      (P.prod (ν.prod ν)) P :=
    (oneShell_update_measurePreserving M k).comp ((MeasurePreserving.id P).prod measurePreserving_fst)
  have hM := ShellField.continuous_matrixOperatorNorm.measurable.comp (measurable_osaG M hs i m)
  refine ⟨((hM.comp measurable_fst).add (hM.comp hu.measurable)).ennreal_ofReal, ?_⟩
  have htop := osaG_top_ae M hs i
  filter_upwards [hfst.quasiMeasurePreserving.ae htop, hu.quasiMeasurePreserving.ae htop] with z h₁ h₂
  dsimp only [oneShellSlopeSize, resampledSlope]
  rw [h₁, h₂]

end AnomalousScaling.FirstOrder
