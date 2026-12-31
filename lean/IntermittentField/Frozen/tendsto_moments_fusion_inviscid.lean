module

import IntermittentField.Provider.tendsto_moments_fusion_inviscid
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.bK
public import IntermittentField.Frozen.Defs.inviscidCellMatrix

/-! # `tendsto_moments_fusion_inviscid`

Source: *The intermittent field*, `sections/01-statements.tex:320-339`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Corollary 3.8(a), (e.moments.fusion), at `ν = 0`, under the hypotheses of Corollary 3.7(c):
`E[|𝔹_Qe|^p |𝔹_{Q'}e|^q] / (E|𝔹_Qe|^p E|𝔹_{Q'}e|^q) → e^{bpqλ₁}` for `p, q ≥ 0`. -/
theorem tendsto_moments_fusion_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (α : ℝ) (hα : 0 < α ∧ α < 1 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n₁ n₂ : ℕ → ℤ)
    (hn : ∀ N, n₂ N < n₁ N ∧ n₁ N ≤ m N - 2)
    (lam₁ lam₂ : ℝ)
    (hlam : 0 ≤ lam₁ ∧ lam₁ < lam₂)
    (hlim₁ : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n₁ N)) atTop (𝓝 lam₁))
    (hlim₂ : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n₂ N)) atTop (𝓝 lam₂))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    haveI : NeZero d := ⟨by omega⟩
    let Pairs : ℕ → (Fin d → ℤ) → Set ((Fin d → ℤ) × (Fin d → ℤ)) := fun N p ↦
      {c | c.1 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • p ∈ cellIndex d (n₂ N) (n₁ N) ∧
        c.2 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • p ∈ cellIndex d (n₂ N) (n₁ N) ∧
        α * (3 : ℝ) ^ n₁ N ≤ ‖latticePt (n₂ N) c.1 - latticePt (n₂ N) c.2‖}
    let b : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun N y ω ↦
      Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix (m N) (latticePt (n₂ N) y) (n₂ N) ω) e)
    let E : ℕ → ((Fin d → ℤ) × (Fin d → ℤ) → (ℤ → ShellField d) → ℝ) → ℝ≥0∞ := fun N f ↦
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n₁ N) (m N - 2)) fun p ↦
        (∑ᶠ c : Pairs N p, f c ω) / Nat.card (Pairs N p)) ∂(M N).P.toMeasure
    Tendsto (fun N ↦ E N (fun c ω ↦ b N c.1 ω ^ p * b N c.2 ω ^ q) /
        (E N (fun c ω ↦ b N c.1 ω ^ p) * E N (fun c ω ↦ b N c.2 ω ^ q))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (MatrixChaos.bK d 1 * p * q * lam₁)))) :=
  by exact IntermittentField.Provider.tendsto_moments_fusion_inviscid d hd cstar hcstar α hα γ hγ hγ0 M hM hRot m n₁ n₂ hn lam₁ lam₂ hlam hlim₁ hlim₂ e he p q hp hq

end

end IntermittentField
