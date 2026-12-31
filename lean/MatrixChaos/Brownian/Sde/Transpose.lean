module

public import MatrixChaos.Brownian.Sde.Right
import MatrixChaos.Common.Ito.Sum.Algebra

/-! # The transposed Itô equation `d𝐅ᵗ = dGᵗ 𝐅ᵗ`

Transposition of the Itô sums (`stochSum_transpose`) turns the equation `d𝐅 = 𝐅 dG` into
`d𝐅ᵗ = dGᵗ 𝐅ᵗ` (`sections/01-statements.tex:94`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- **Itô equation for `𝐅ᵗ`**: `d𝐅ᵗ = dGᵗ 𝐅ᵗ`. -/
theorem tendstoInMeasure_stochSum_transpose_brownianSL (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG))
    (t : ℝ≥0) (i j : Fin d) :
    TendstoInMeasure P
      (fun n ω => stochSum 0 (fun t ω => (G t ω)ᵀ) (fun _ _ => 1) (fun t ω => (Y t ω)ᵀ) 0 t
        (2 ^ n) ω i j) atTop (fun ω => ((Y t ω)ᵀ - 1) i j) := by
  have e (n : ℕ) (ω : Ω) : stochSum 0 (fun t ω => (G t ω)ᵀ) (fun _ _ => 1) (fun t ω => (Y t ω)ᵀ) 0 t
      (2 ^ n) ω i j = stochSum 0 G Y (fun _ _ => 1) 0 t (2 ^ n) ω j i := by
    have := congrFun (congrFun (stochSum_transpose 0 G Y (fun _ _ => 1) 0 t (2 ^ n) ω) i) j
    simpa only [transpose_apply, transpose_one] using this.symm
  have et : (fun ω => ((Y t ω)ᵀ - 1) i j) = fun ω => (Y t ω - 1) j i := by
    funext ω
    simp [Matrix.sub_apply, Matrix.one_apply, eq_comm]
  simpa only [e, et] using tendstoInMeasure_stochSum_brownianSL hG hY t j i

end MatrixChaos
