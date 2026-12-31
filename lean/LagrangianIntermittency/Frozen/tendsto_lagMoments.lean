module

import LagrangianIntermittency.Provider.tendsto_lagMoments
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import SpontaneousStochasticity.Brown.Path
public import LagrangianIntermittency.Frozen.Defs.gaussAbsMoment

/-! # `tendsto_lagMoments`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:394-401`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

/-- Corollary 3.19(b) (`01-statements.tex:394–401`), `e.L.moments`: for every real `p > 0`,
`𝔼|3^{−n}𝖬_{τ_n}|^p → 𝔤_p e^{A_d(p)λ}`, `𝔼[(3^{−2n}A_{τ_n})^{p/2}] → 2^{p/2} e^{A_d(p)λ}` and
`𝔼[(3^{−n}𝖬*_{τ_n})^p] → 2^{p/2} 𝔼[(β*)^p] e^{A_d(p)λ}`. These expectations are `3^{−np} S^L_p(m,n;ξ)`,
`3^{−np} D^L_p(m,n;ξ)`, `3^{−np} S^{L,*}_p(m,n;ξ)` of Definition 2.5. -/
theorem tendsto_lagMoments (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) :
    ∀ p : ℝ, 0 < p →
      let s : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * p))
      let G : ℝ := Real.exp (growthExponent d p * lam)
      let βstar : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal (⨆ t : Set.Icc (0 : ℝ≥0) 1, |w t|) ^ p
        ∂brownianMotion 0
      Tendsto (fun N ↦ s N * lagStructureFn (M N) hd (hγ N) p (m N) (n N) ξ) atTop
          (𝓝 (ENNReal.ofReal (gaussAbsMoment p * G))) ∧
        Tendsto (fun N ↦ s N * lagDissipationFn (M N) hd (hγ N) p (m N) (n N) ξ) atTop
          (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G))) ∧
        Tendsto (fun N ↦ s N * lagMaxStructureFn (M N) hd (hγ N) p (m N) (n N) ξ) atTop
          (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G) * βstar)) :=
  by exact LagrangianIntermittency.Provider.tendsto_lagMoments d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam hlam hlim ξ hξ

end

end LagrangianIntermittency
