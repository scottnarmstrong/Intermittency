module

import LagrangianIntermittency.Provider.tendsto_ess_ratio
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.structureFn

/-! # `tendsto_ess_ratio`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:193-195`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Corollary 3.7 (`01-statements.tex:193–195`), `e.E.ratio`: for fixed `R` and `p, q > 2`, along every
sequence of models with `ϱ_{n+2} ≤ R`, `m ≥ n + 2` and `H_m(n)/√γ → ∞`,
`(X_p − (p/2) X_2)/(X_q − (q/2) X_2) → δ_p/δ_q = p(p−2)/(q(q−2))`. -/
theorem tendsto_ess_ratio (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R p q : ℝ) (hp : 2 < p) (hq : 2 < q)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R)
    (hH : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N) / Real.sqrt (γ N)) atTop atTop)
    (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) :
    let X : ℝ → ℕ → ℝ := fun r N ↦ Real.log ((structureFn (M N) e' r (m N) (n N) (hn N)).toReal /
      (structureFn (M N) e' r (n N + 2) (n N) le_rfl).toReal)
    Tendsto (fun N ↦ (X p N - p / 2 * X 2 N) / (X q N - q / 2 * X 2 N)) atTop
      (𝓝 (p * (p - 2) / (q * (q - 2)))) :=
  by exact LagrangianIntermittency.Provider.tendsto_ess_ratio d hd cstar hcstar R p q hp hq γ hγ hγ0 M hM hRot m n hn hϱ hH e' he'

end

end LagrangianIntermittency
