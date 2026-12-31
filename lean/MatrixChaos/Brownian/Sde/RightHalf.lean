module

public import MatrixChaos.Brownian.Sde.Right
import MatrixChaos.Common.Ito.Exist.Right

/-! # The Stratonovich equation for `𝐅`

Since `h(Ĉ) = 0`, the dyadic Stratonovich sums `∑ Y(s_j) (ΔG_j)` with the midpoint average converge
in probability to `Y_t - 1` as well (`sections/06-pf-brownian.tex:21`, Step 3;
`01-statements.tex:89`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- **Stratonovich equation for `𝐅`**: the midpoint sums of `𝐅` against `G` converge in
probability to `𝐅_t - 1`. -/
theorem tendstoInMeasure_stochSum_half_brownianSL (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG))
    (t : ℝ≥0) (i j : Fin d) :
    TendstoInMeasure P (fun n ω => stochSum (1 / 2) G Y (fun _ _ => 1) 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Y t ω - 1) i j) := by
  obtain ⟨_, _, h⟩ := exists_isEulerDriver_self hG t
  have hΔ : ∀ a b : ℝ≥0, a ≤ b → b ≤ t → ∀ i k,
      ∫ ω, ((G b ω - G a ω) * (G b ω - G a ω)) i k ∂P =
        ((b : ℝ) - a) * ((0 : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) i k) := fun a b hab _ i k => by
    simpa [tensorH] using integral_increment_sq hd (by norm_num) (by norm_num) hG 1 hab i k
  simpa only [zero_mul, zero_div, Real.exp_zero, one_smul] using
    tendstoInMeasure_stochSum_half_right h hΔ (fun s _ => tendstoInL2_brownianSL_version hG hY s)
      le_rfl i j

end MatrixChaos
