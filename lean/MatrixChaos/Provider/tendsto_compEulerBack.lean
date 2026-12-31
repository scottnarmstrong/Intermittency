module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.compEulerBack
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compInvFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.jacobian
import MatrixChaos.Composition.BackProv.Reduction
import MatrixChaos.Composition.BackProv2.Version

/-! Proof of `MatrixChaos.tendsto_compEulerBack`: a `C¹` version `F` of the backward flow with
`φ_{s,t}⁻¹ = F` a.s. (`IsCompFlow.exists_backFlow_version`), then `tendsto_compEulerBack_of_ae_eq`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

theorem tendsto_compEulerBack (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ} (hg : Continuous g) (hφ : IsCompFlow P W g φ)
    {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    (MemLp (fun ω => compInvFlow φ s t ω x) 2 P ∧
      Tendsto (fun n : ℕ =>
        eLpNorm (fun ω => compEulerBack W g s t (2 ^ n) ω x - compInvFlow φ s t ω x) 2 P)
        atTop (𝓝 0)) ∧
    TendstoInL2 P
      (fun (n : ℕ) ω => (jacobian (fun y => (compEulerBack W g s t (2 ^ n) ω y : Fin d → ℝ)) x)ᵀ)
      atTop (fun ω => compE φ s t ω x) := by
  obtain ⟨F, J, hFd, hae, h⟩ := hφ.exists_backFlow_version hd hQ hW hg hst
  exact tendsto_compEulerBack_of_ae_eq hFd hae x (h x).2.1 (h x).2.2

end MatrixChaos.Provider
