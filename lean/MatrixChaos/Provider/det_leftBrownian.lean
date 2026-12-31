module

public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorH
import MatrixChaos.Brownian.Det.Basic
import MatrixChaos.Frozen.leftBrownian_spec

/-! Proof of `MatrixChaos.det_leftBrownian`: Proposition 2.5(iii), almost surely
`det 𝐇_t = e^{-d β² h(𝖢) t / 2}` for all `t`, for every continuous version of `𝐇`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

variable {σS2 σΩ2 : ℝ}

/-- Proposition 2.5(iii), the determinant: almost surely `det 𝐇_t = e^{-d β² h(𝖢) t / 2}` for
every `t ≥ 0` (for every continuous version of `𝐇`); this is `det 𝐇°_t = 1` for
`𝐇°_t := e^{β² h(𝖢) t / 2} 𝐇_t` (`01-statements.tex:92`). -/
theorem det_leftBrownian (hd : 2 ≤ d) (_hS : 0 ≤ σS2) (_hΩ : 0 ≤ σΩ2)
    (_hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (Y t ω).det = Real.exp (-(d * β ^ 2 * tensorH σS2 σΩ2 * t) / 2) := by
  refine Brownian.ae_forall_det_of_continuousVersion hY (by fun_prop) fun t => ?_
  exact Brownian.ae_det_dyadicLimit hd hG β t (leftBrownian_spec hG β t).1

end MatrixChaos.Provider
