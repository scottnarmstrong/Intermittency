module

import LagrangianIntermittency.Provider.wings_fixed_pathMaxIncrement
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.sphereProb
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.pathMaxIncrement
public import LagrangianIntermittency.Frozen.Defs.startAverage

/-! # `wings_fixed_pathMaxIncrement`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:255-258`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

open scoped Classical in
/-- Theorem 3.11(a) (`01-statements.tex:255–258`) for `Z = 3^{−n}𝖬*_{τ_n}` (maximal increment):
`F = A_d`, `t₀ = 2`, `x = F'(p) = a + bp`, `I(x) = (x−a)²/(2b)`; at a fixed law along a sequence of `(ν, n, m)` with `ϱ_{n+2} ≤ R` and `H = H_m(n) → ∞`, for a slope with law `σ` or fixed in
`{±e_i}`: `−I(x)(1 + C_R/√h) ≤ liminf H⁻¹ log ℙ[Z ≥ e^{xH}] ≤ limsup … ≤ −I(x)(1 − C_R/h)`
(`ε`-form). -/
theorem wings_fixed_pathMaxIncrement (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧ ∀ R : ℝ, ∃ γR CR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧ 0 ≤ CR ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) γ cstar) → (∀ N, IsRotationInvariant (M N)) →
    (∀ N, (M N).P = (M 0).P) → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
    (∀ N, molecularRatio (M N).nu γ cstar (n N + 2) ≤ R) →
    Tendsto (fun N ↦ height (M N).nu γ cstar (m N) (n N)) atTop atTop →
    ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π],
    (π = (sphereProb d).map (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ∨
      ∃ i : Fin d, π = Measure.dirac (Pi.single i 1) ∨ π = Measure.dirac (-Pi.single i 1)) →
      let H : ℕ → ℝ := fun N ↦ height (M N).nu γ cstar (m N) (n N)
      let a : ℝ := d / (2 * (d + 2))
      let b : ℝ := 1 / (d + 2)
      let x : ℝ := a + b * p
      let I : ℝ := (x - a) ^ 2 / (2 * b)
      let Z : ℕ → (ℤ → ShellField d) × Vec d → ℝ≥0∞ := fun N q ↦
        startAverage (cutoffDiffusion hd hγ ⟨(M N).nu, (M N).nu_pos⟩ (m N) q.1)
          (cube 0 (m N - 2)) fun w ↦
            if ENNReal.ofReal (Real.exp (x * H N)) ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(n N))) *
                pathMaxIncrement (cube 0 (m N)) (continuousSolution (M N) (m N) q.2 q.1) (diffusiveTime (M N) (n N)).toNNReal w
            then 1 else 0
      let Pr : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ q, Z N q ∂((M N).P.toMeasure.prod π)
      (∀ N, AEMeasurable (Z N) ((M N).P.toMeasure.prod π)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        ENNReal.ofReal (Real.exp (H N * (-I * (1 + CR / Real.sqrt (blockLength κ γ)) - ε))) ≤
          Pr N) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        Pr N ≤ ENNReal.ofReal (Real.exp (H N * (-I * (1 - CR / blockLength κ γ) + ε)))) :=
  by exact LagrangianIntermittency.Provider.wings_fixed_pathMaxIncrement d hd cstar hcstar κ hκ

end

end LagrangianIntermittency
