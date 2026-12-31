module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagFlatness
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFnAvg
public import SpontaneousStochasticity.Brown.Path
public import LagrangianIntermittency.Frozen.Defs.gaussAbsMoment
import LagrangianIntermittency.Frozen.tendsto_law_path
import LagrangianIntermittency.PathLaw.MomentsBind.Normalized

/-! Proof of `LagrangianIntermittency.tendsto_lagStructureFn_normalized` (Corollary 3.19(c),
`01-statements.tex:403–409`): `PathLaw.llcmom_lagStructureFn_normalized_of_lawPath` with the law
along the path (Theorem 3.18) at `t₀ = 1`, for every unit slope. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

theorem tendsto_lagStructureFn_normalized (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) :
    (∀ p : ℝ, 1 ≤ p →
      let s : ℕ → ℝ≥0∞ := fun N ↦
        ENNReal.ofReal (((diffusiveTime (M N) (n N) * sigmaBar (M N) (m N)) ^ (p / 2))⁻¹)
      let G : ℝ := Real.exp ((growthExponent d p - p / 2) * lam)
      let βstar : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal (⨆ t : Set.Icc (0 : ℝ≥0) 1, |w t|) ^ p
        ∂brownianMotion 0
      Tendsto (fun N ↦ s N * lagStructureFn (M N) hd (hγ N) p (m N) (n N) ξ) atTop
          (𝓝 (ENNReal.ofReal (gaussAbsMoment p * G))) ∧
        Tendsto (fun N ↦ s N * lagMaxStructureFn (M N) hd (hγ N) p (m N) (n N) ξ) atTop
          (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G) * βstar)) ∧
        Tendsto (fun N ↦ s N * lagDissipationFn (M N) hd (hγ N) p (m N) (n N) ξ) atTop
          (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G))) ∧
        Tendsto (fun N ↦ s N * lagStructureFnAvg (M N) hd (hγ N) p (m N) (n N)) atTop
          (𝓝 (ENNReal.ofReal (gaussAbsMoment p * G))) ∧
        Tendsto (fun N ↦ s N * lagMaxStructureFnAvg (M N) hd (hγ N) p (m N) (n N)) atTop
          (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G) * βstar)) ∧
        Tendsto (fun N ↦ s N * lagDissipationFnAvg (M N) hd (hγ N) p (m N) (n N)) atTop
          (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G))) ∧
        Tendsto (fun N ↦ lagFlatness (M N) hd (hγ N) p (m N) (n N)) atTop
          (𝓝 ((∫⁻ z, ENNReal.ofReal (|z| ^ p) ∂gaussianReal 0 1) * ENNReal.ofReal G))) ∧
    Tendsto (fun N ↦ lagFlatness (M N) hd (hγ N) 4 (m N) (n N)) atTop
      (𝓝 (ENNReal.ofReal (3 * Real.exp (4 * lam / ((d : ℝ) + 2))))) := by
  exact PathLaw.llcmom_lagStructureFn_normalized_of_lawPath d hd cstar hcstar R γ hγ hγ0 M hM hRot
    m n hmn hϱ lam hlam hlim ξ hξ (fun ξ hξ Ω₀ _ P₀ _ G₀ hG₀ ↦
      (LagrangianIntermittency.tendsto_law_path d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ
        lam hlam hlim ξ hξ 1 one_pos Ω₀ P₀ G₀ hG₀).2.2.2.2)

end

end LagrangianIntermittency.Provider
