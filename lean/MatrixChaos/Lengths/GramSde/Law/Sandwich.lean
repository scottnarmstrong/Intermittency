module

public import MatrixChaos.Common.Euler.L2.Energy
public import MatrixChaos.Lengths.GramSde.Unique.Step
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Probability.Independence.Integration

/-! # A centred independent sandwich is orthogonal to the past

`sections/06-pf-brownian.tex:47` (law of the Gram process). For `𝒢`-measurable `S, X, Y` and a
centred square-integrable `U` independent of `𝒢`, the sandwich `X U Y` is entrywise orthogonal to
`S` (the orthogonality half of `gramStep_energy_le`, which states only the energy inequality).
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}

/-- `∫ S_ij (X U Y)_ij = 0` for a centred `U` independent of the `𝒢`-measurable `S, X, Y`. -/
theorem integral_mul_sandwich_eq_zero {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ) {U S X Y : Ω → Matrix (Fin d) (Fin d) ℝ} (hind : Indep (MeasurableSpace.comap U inferInstance) 𝒢 P)
    (hS : Measurable[𝒢] S) (hX : Measurable[𝒢] X) (hY : Measurable[𝒢] Y)
    (hU : ∀ i j, MemLp (fun ω => U ω i j) 2 P) (hmean : ∀ i j, ∫ ω, U ω i j ∂P = 0)
    {B : ℝ} (hB : 0 ≤ B) (hSb : ∀ ω, frobNorm (S ω) ≤ B) (hXb : ∀ ω, frobNorm (X ω) ≤ B)
    (hYb : ∀ ω, frobNorm (Y ω) ≤ B) (i j : Fin d) :
    ∫ ω, S ω i j * (X ω * U ω * Y ω) i j ∂P = 0 := by
  have hT : Measurable[𝒢] fun ω => (S ω, X ω, Y ω) := hS.prodMk (hX.prodMk hY)
  have hi : IndepFun U (fun ω => (S ω, X ω, Y ω)) P :=
    (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_right hind hT.comap_le)
  have hXm : Measurable X := hX.mono h𝒢 le_rfl
  have hYm : Measurable Y := hY.mono h𝒢 le_rfl
  have hSm : Measurable S := hS.mono h𝒢 le_rfl
  have heq (ω : Ω) : S ω i j * (X ω * U ω * Y ω) i j =
      ∑ a, ∑ b, U ω a b * (S ω i j * X ω i a * Y ω b j) := by
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hW (a b : Fin d) : Integrable (fun ω => S ω i j * X ω i a * Y ω b j) P := by
    refine Integrable.of_bound ?_ (B * B * B) (.of_forall fun ω => ?_)
    · exact ((hSm.eval_matrix.mul hXm.eval_matrix).mul hYm.eval_matrix).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h0 := (abs_apply_le_frobNorm (S ω) i j).trans (hSb ω)
      have h1 := (abs_apply_le_frobNorm (X ω) i a).trans (hXb ω)
      have h2 := (abs_apply_le_frobNorm (Y ω) b j).trans (hYb ω)
      gcongr
  have hUW (a b : Fin d) :
      IndepFun (fun ω => U ω a b) (fun ω => S ω i j * X ω i a * Y ω b j) P := by
    have hg : Measurable fun t : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ×
        Matrix (Fin d) (Fin d) ℝ => t.1 i j * t.2.1 i a * t.2.2 b j :=
      (((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst).mul
        ((Matrix.measurable_apply (i := i) (j := a)).comp (measurable_fst.comp measurable_snd))).mul
        ((Matrix.measurable_apply (i := b) (j := j)).comp (measurable_snd.comp measurable_snd))
    exact hi.comp (Matrix.measurable_apply (i := a) (j := b)) hg
  have hUi (a b : Fin d) : Integrable (fun ω => U ω a b * (S ω i j * X ω i a * Y ω b j)) P :=
    (hUW a b).integrable_mul ((hU a b).integrable one_le_two) (hW a b)
  simp only [heq]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hUi a b]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hUi a b]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [(hUW a b).integral_fun_mul_eq_mul_integral (hU a b).aestronglyMeasurable
    (hW a b).aestronglyMeasurable, hmean, zero_mul]

end MatrixChaos
