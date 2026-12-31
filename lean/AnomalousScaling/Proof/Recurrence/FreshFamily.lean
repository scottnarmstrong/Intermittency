module

public import AnomalousScaling.Proof.Recurrence.Cells
public import AnomalousScaling.Frozen.Defs.blockFresh
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Frozen.Defs.sigmaLE
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Proof.Recurrence.FreshMoment
import AnomalousScaling.Root.Defs.Expansion

/-! # The fresh multiplier for local families -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Proof

variable {d : ℕ} {n L' L m : ℤ}

/-- Independence transfers the fixed-direction multiplier to the order-`p` moment
of an arbitrary local family of observations (AZ Proposition 4.1 Step 2). -/
theorem recurrence_fresh_family (M : ABKModel d)
    {p : ℝ} (hp : 0 < p) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (X : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → (ℤ → ShellField d) → Vec d)
    (hX : ∀ i y, Measurable[sigmaLE M L Set.univ] (X i y))
    (hInt : ∀ i y, Integrable (fun ω ↦ vecNorm (X i y ω) ^ p) M.P.toMeasure)
    (hT : ∀ i, Measurable[sigmaIoc M L m] (blockFresh M hs i))
    (hind : ∀ i, Indep (MeasurableSpace.comap (blockFresh M hs i) inferInstance)
      (sigmaLE M L Set.univ) M.P.toMeasure)
    {D : ℝ} (hD : pairCellAvg (fun i y ↦ ∫ ω, vecNorm (X i y ω) ^ p ∂M.P.toMeasure) = D)
    {mult ε : ℝ} (hεmult : ε < mult)
    (hfix : ∀ (i : pairIndex d n L' L m) (x : Vec d),
      |(∫ ω, vecNorm (matVecMul (matTranspose (1 + blockFresh M hs i ω)) x) ^ p ∂M.P.toMeasure) -
        mult * vecNorm x ^ p| ≤ ε * vecNorm x ^ p) :
    let ζ (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :=
      matVecMul (matTranspose (1 + blockFresh M hs i ω)) (X i y ω)
    (∀ i y, Integrable (fun ω ↦ vecNorm (ζ i y ω) ^ p) M.P.toMeasure) ∧
    |(∫ ω, pairCellAvg (fun i y ↦ vecNorm (ζ i y ω) ^ p) ∂M.P.toMeasure) -
        mult * D| ≤
      ε * D := by
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  let ζ (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :=
    matVecMul (matTranspose (1 + blockFresh M hs i ω)) (X i y ω)
  have hh (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :
      Integrable (fun ω ↦ vecNorm (ζ i y ω) ^ p) M.P.toMeasure ∧
      |(∫ ω, vecNorm (ζ i y ω) ^ p ∂M.P.toMeasure) -
        mult * (∫ ω, vecNorm (X i y ω) ^ p ∂M.P.toMeasure)| ≤
        ε * (∫ ω, vecNorm (X i y ω) ^ p ∂M.P.toMeasure) := by
    have hXae : AEMeasurable (X i y) M.P.toMeasure :=
      NullMeasurable.aemeasurable ((hX i y).mono (AnomalousScaling.Root.sigmaLE_le_completedSigma M L _) le_rfl)
    exact recurrence_fresh_moment_transfer hp hεmult hXae
      (recurrence_aemeasurable_sigmaIoc (hT i))
      (recurrence_indepFun_sigmaLE (hind i) (hX i y)).symm (hInt i y) (hfix i)
  refine ⟨fun i y ↦ (hh i y).1, ?_⟩
  change |(∫ ω, pairCellAvg (fun i y ↦ vecNorm (ζ i y ω) ^ p) ∂M.P.toMeasure) - _| ≤ _
  rw [recurrence_integral_pairCellAvg_sections (fun i y ↦ (hh i y).1), ← hD]
  exact recurrence_abs_pairCellAvg_sub_smul_le (fun i y ↦ (hh i y).2)

end AnomalousScaling.Proof
