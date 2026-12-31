module

import LagrangianIntermittency.Provider.lagFlatness_log
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError
public import LagrangianIntermittency.Frozen.Defs.lagFlatness

/-! # `lagFlatness_log`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:199-212`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

/-- Corollary 3.8 (`01-statements.tex:199–212`): the flatness `F^L_p(m,n) = S^L_p(m,n)/S^L_2(m,n)^{p/2}` along
the path. `e.E.flatness`: `|log F^L_p − δ_p H| ≤ (C/h) A_d(p) B_R(H) + C p log(1 + p)`, with `0 < F^L_p < ∞`.
Along every sequence of such `(ν, n, m)` at a fixed law with `H_m(n) → ∞`: `e.E.path.ratio` for
`p, q ∈ (2, p♯]` with `δ_q > C h⁻¹ A_d(q)`, and `e.E.near2` for `p ∈ (2, p♯]` (both in `ε`-form).
`δ_p = A_d(p) − p/2`. -/
theorem lagFlatness_log (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    (∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
      ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let H := height M.nu γ cstar m n
        let F := lagFlatness M hd hγ p m n
        0 < F ∧ F < ⊤ ∧
        |Real.log F.toReal - (growthExponent d p - p / 2) * H| ≤
          C / blockLength κ γ * growthExponent d p * heightError R H + C * p * Real.log (1 + p)) ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) γ cstar) → (∀ N, IsRotationInvariant (M N)) →
    (∀ N, (M N).P = (M 0).P) → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
    (∀ N, molecularRatio (M N).nu γ cstar (n N + 2) ≤ R) →
    Tendsto (fun N ↦ height (M N).nu γ cstar (m N) (n N)) atTop atTop →
      let psharp : ℝ := csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      let h : ℝ := blockLength κ γ
      let δ : ℝ → ℝ := fun r ↦ growthExponent d r - r / 2
      let H : ℕ → ℝ := fun N ↦ height (M N).nu γ cstar (m N) (n N)
      let LF : ℝ → ℕ → ℝ := fun r N ↦
        Real.log (lagFlatness (M N) hd hγ r (m N) (n N)).toReal
      (∀ p q : ℝ, 2 < p → p ≤ psharp → 2 < q → q ≤ psharp → C / h * growthExponent d q < δ q →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
          (δ p - C / h * growthExponent d p) / (δ q + C / h * growthExponent d q) - ε ≤
              LF p N / LF q N ∧
            LF p N / LF q N ≤
              (δ p + C / h * growthExponent d p) / (δ q - C / h * growthExponent d q) + ε) ∧
      ∀ p : ℝ, 2 < p → p ≤ psharp → ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        LF p N / H N ≤ δ p * (1 + C / Real.sqrt h) + ε :=
  by exact LagrangianIntermittency.Provider.lagFlatness_log d hd cstar hcstar κ hκ

end

end LagrangianIntermittency
