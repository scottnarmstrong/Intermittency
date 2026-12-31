module

public import MatrixChaos.Composition.Driver.Euler
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
import MatrixChaos.Composition.Instance.Driver
import MatrixChaos.Composition.Jacobian.Limit
import Mathlib.Analysis.SpecificLimits.Basic

/-! Backward Euler limits of the composition noise, for positions and spatial derivatives. -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : ℝ≥0 → ℝ}

/-- Positions and spatial derivatives of the backward Euler schemes have limits in every
finite moment of order at least two. The derivative limit is jointly measurable. -/
theorem backFlow_limit (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    (hg : Continuous g) {s t : ℝ≥0} (hst : s ≤ t) :
    ∃ (L : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (J : Ω → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))),
      (∀ x, Measurable fun ω => L ω x) ∧ Measurable (Function.uncurry J) ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)) (q : ℕ), 2 ≤ q →
        (MemLp (fun ω => L ω x) q P ∧ MemLp (fun ω => J ω x) q P) ∧
        Tendsto (fun n : ℕ =>
          eLpNorm (fun ω => compEulerBack W g s t (2 ^ n) ω x - L ω x) q P) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ =>
          eLpNorm (fun ω => fderiv ℝ (compEulerBack W g s t (2 ^ n) ω) x - J ω x) q P) atTop (𝓝 0) := by
  let κ (v : ℝ≥0) := Real.sqrt (g (t - v))
  have hκ : Continuous κ := Real.continuous_sqrt.comp (hg.comp (continuous_const.sub continuous_id))
  have hb (a v : ℝ≥0) (hav : a ≤ v) : ∃ τ ∈ Icc a v, κ v = κ τ :=
    ⟨v, ⟨hav, le_rfl⟩, rfl⟩
  have h := hW.isFlowDriver_rev hd hQ t
  choose L hLm hL using fun x =>
    flowDriver_exists_limit h hκ (b := fun _ v => κ v) hb le_rfl zero_le tsub_le_self x
  obtain ⟨J, hJm, hJ⟩ :=
    flowDriver_jacobian_limit h hκ (b := fun _ v => κ v) hb le_rfl zero_le tsub_le_self
  refine ⟨fun ω x => L x ω, J, hLm, hJm, fun x q hq => ?_⟩
  have hN : Tendsto (fun n : ℕ => 2 ^ n : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hpart : ∀ᶠ n : ℕ in atTop, IsFlowPartition 0 (t - s) (gridOn 0 (t - s) (2 ^ n)) :=
    Eventually.of_forall fun _ => isFlowPartition_gridOn zero_le (pow_pos (by decide) _)
  have hmesh := tendsto_mesh_gridOn hN 0 (t - s)
  obtain ⟨hLp, hLc⟩ := hL x q hq
  obtain ⟨hJp, hJc⟩ := hJ x q (ENNReal.natCast_ne_top q)
  refine ⟨⟨hLp, hJp⟩, ?_, ?_⟩
  · refine (hLc atTop _ hpart hmesh).congr fun n => ?_
    rw [compEulerBack_eq_flowEuler W g hst _ (pow_pos (by decide) _)]
  · refine (hJc atTop _ hpart hmesh).congr fun n => ?_
    rw [compEulerBack_eq_flowEuler W g hst _ (pow_pos (by decide) _)]

end MatrixChaos
