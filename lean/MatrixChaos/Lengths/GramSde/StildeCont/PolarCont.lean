module

public import MatrixChaos.Lengths.GramSde.StildeCont.Polar
import MatrixChaos.Lengths.GramSde.Eq.Orth
import MatrixChaos.Lengths.GramSde.Unique.Sqrt
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! # Measurability and continuity of the orthogonal factor of the polar decomposition -/

public section
open Matrix MeasureTheory
open scoped MatrixOrder

namespace MatrixChaos
variable {d : ℕ}

private theorem gram_inv_eq (A : Matrix (Fin d) (Fin d) ℝ) : A⁻¹ = (A.det)⁻¹ • A.adjugate := by
  rw [inv_def, Ring.inverse_eq_inv']

private theorem gram_continuousAt_inv {X : Type*} [TopologicalSpace X] {g : X → Matrix (Fin d) (Fin d) ℝ}
    {x : X} (hg : ContinuousAt g x) (hdet : (g x).det ≠ 0) : ContinuousAt (fun y => (g y)⁻¹) x := by
  simp only [gram_inv_eq]
  exact (((continuous_id.matrix_det.continuousAt).comp hg).inv₀ hdet).smul
    ((continuous_id.matrix_adjugate.continuousAt).comp hg)

open scoped Matrix.Norms.L2Operator in
private theorem gram_continuousOn_sqrt :
    ContinuousOn (CFC.sqrt : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) {a | 0 ≤ a} :=
  CFC.continuousOn_sqrt

/-- `Y ↦ gramPolar Y` is measurable for any σ-algebra for which `Y` is. -/
theorem gramPolar_measurable {Ω : Type*} {m : MeasurableSpace Ω} {Y : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : Measurable[m] Y) : Measurable[m] fun ω => gramPolar (Y ω) := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  have hinv : Measurable fun A : Matrix (Fin d) (Fin d) ℝ => A⁻¹ := by
    simp only [gram_inv_eq]
    exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  have hset : MeasurableSet {A : Matrix (Fin d) (Fin d) ℝ | A.det = 0} :=
    (isClosed_eq continuous_id.matrix_det continuous_const).measurableSet
  have hT : Measurable[m] fun ω => (Y ω)ᵀ := continuous_id.matrix_transpose.measurable.comp hY
  have hs := gramSqrt_measurable (gram_measurable_mul hT hY)
  show Measurable[m] fun ω => if (Y ω).det = 0 then 1 else Y ω * (CFC.sqrt ((Y ω)ᵀ * Y ω))⁻¹
  exact Measurable.ite (hY hset) measurable_const (gram_measurable_mul hY (hinv.comp hs))

/-- `gramPolar` is continuous at invertible matrices. -/
theorem gramPolar_continuousAt {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    ContinuousAt gramPolar A := by
  have hne : ∀ᶠ B in nhds A, B.det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt (x := A)).eventually_ne hA
  have hcont : ContinuousAt (fun B : Matrix (Fin d) (Fin d) ℝ => B * (CFC.sqrt (Bᵀ * B))⁻¹) A := by
    refine continuousAt_id.mul (gram_continuousAt_inv ?_ ?_)
    · have hc : Continuous fun B : Matrix (Fin d) (Fin d) ℝ => Bᵀ * B :=
        continuous_id.matrix_transpose.mul continuous_id
      exact gram_continuousOn_sqrt.comp_continuous hc gram_transpose_mul_nonneg |>.continuousAt
    · exact gram_isUnit_sqrt hA |>.ne_zero
  refine hcont.congr (hne.mono fun B hB => ?_)
  simp only [gramPolar, hB, ↓reduceIte]

end MatrixChaos
