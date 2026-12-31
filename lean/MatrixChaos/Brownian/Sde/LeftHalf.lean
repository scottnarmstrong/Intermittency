module

public import MatrixChaos.Brownian.Sde.Left
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Ito.Exist.Half

/-! # The Stratonovich equation for `𝐇°`

The dyadic Stratonovich sums of `𝐇°_t = e^{β² h(𝖢) t/2} 𝐇_t` converge in probability to
`𝐇°_t - 1` (`sections/06-pf-brownian.tex:21`, Step 3; `01-statements.tex:95`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- **Stratonovich equation for `𝐇°`**: the midpoint sums of `𝐇°` against `β G` converge in
probability to `𝐇°_t - 1`. -/
theorem tendstoInMeasure_stochSum_half_leftBrownian (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β))
    (t : ℝ≥0) (i j : Fin d) :
    TendstoInMeasure P
      (fun n ω => stochSum (1 / 2) (fun t ω => β • G t ω) (fun _ _ => 1)
        (fun t ω => Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2) • Y t ω) 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2) • Y t ω - 1) i j) :=
  tendstoInMeasure_stochSum_half_left (hG.isEulerDriver β t) (hh := β ^ 2 * tensorH σS2 σΩ2)
    (fun _ _ hab _ i k => integral_increment_sq hd hS hΩ hG β hab i k)
    (fun s _ => tendstoInL2_leftBrownian_version hG β hY s) le_rfl i j

end MatrixChaos
