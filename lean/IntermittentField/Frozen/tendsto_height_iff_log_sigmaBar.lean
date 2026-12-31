module

import IntermittentField.Provider.tendsto_height_iff_log_sigmaBar
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.height

/-! # `tendsto_height_iff_log_sigmaBar`

Source: *The intermittent field*, `sections/01-statements.tex:403-405`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Remark 3.14 (i): along a sequence of models at `ν > 0`, `H_m(n) → λ` if and only if
`log(σ̄_m/σ̄_n) → λ` (by Lemma 2.4(3)). -/
theorem tendsto_height_iff_log_sigmaBar (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (lam : ℝ) :
    Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam) ↔
      Tendsto (fun N ↦ Real.log (sigmaBar (M N) (m N) / sigmaBar (M N) (n N))) atTop (𝓝 lam) :=
  by exact IntermittentField.Provider.tendsto_height_iff_log_sigmaBar d hd cstar hcstar γ hγ hγ0 M hM hRot m n hn lam

end

end IntermittentField
