module

import IntermittentField.Provider.tendsto_designPairLaw
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.Design_HasMarginalConstant
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.profile
public import MatrixChaos.Frozen.Defs.brownianSL
public import IntermittentField.Frozen.Defs.designPairLaw

/-! # `tendsto_designPairLaw`

Source: *The intermittent field*, `sections/01-statements.tex:548-558`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 4.4(2), last sentence: the same for the pair of tuples computed at the same `Q⃗` from
two independent copies of the shells; the limit is `(𝐀¹·F_t, 𝐀²·F'_t)` with `(𝐀¹, 𝐀²) ∼ π₀`, `F`
and `F'` independent (`F'` a copy of `F`: the second integral over `P₀`). -/
theorem tendsto_designPairLaw (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∀ (r : ℕ) (K R B : ℝ) (γ : ℕ → ℝ), (∀ N, 0 < γ N) → Tendsto γ atTop (𝓝 0) →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) (γ N) cstar) →
      (∀ N, IsRotationInvariant (M N)) →
    ∀ nflat : ℕ → ℤ, (∀ N, molecularRatio (M N).nu (γ N) cstar (nflat N + 2) ≤ R) →
    ∀ D : ℕ → Design d r, (∀ N, (D N).HasMarginalConstant K) →
      (∀ N j, nflat N ≤ (D N).slot j) →
    ∀ m : ℕ → ℤ, ∀ hm : ∀ N, (D N).ambient + 2 ≤ m N,
      (∀ N j, height (M N).nu (γ N) cstar (m N) ((D N).slot j) ≤ B) →
    let m₀ : ℕ → ℤ := fun N ↦
      if (D N).ambient + 2 + ((j₁ : ℤ) - 1) * blockLength κ (γ N) ≤ m N then
        m N - blockLength κ (γ N) *
          ((m N - ((D N).ambient + 2 + ((j₁ : ℤ) - 1) * blockLength κ (γ N))) /
            blockLength κ (γ N))
      else m N
    ∀ hm₀ : ∀ N, (D N).ambient + 2 ≤ m₀ N,
    ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun N ↦ Real.log (profile (M N).nu (γ N) cstar (m N) /
        profile (M N).nu (γ N) cstar (m₀ N))) atTop (𝓝 t) →
    ∀ (π₀ : Measure ((Fin r → Mat d) × (Fin r → Mat d))), IsProbabilityMeasure π₀ →
      (∀ g : ((Fin r → Mat d) × (Fin r → Mat d)) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ U, g U ∂designPairLaw (M N) (D N) (m₀ N) (hm₀ N)) atTop
          (𝓝 (∫ U, g U ∂π₀))) →
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      (∀ g : ((Fin r → Mat d) × (Fin r → Mat d)) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ U, g U ∂designPairLaw (M N) (D N) (m N) (hm N)) atTop
          (𝓝 (∫ A, ∫ ω₀, ∫ ω₀', g ((fun j ↦ A.1 j * MatrixChaos.brownianSL hG₀ t.toNNReal ω₀),
            (fun j ↦ A.2 j * MatrixChaos.brownianSL hG₀ t.toNNReal ω₀')) ∂P₀ ∂P₀ ∂π₀))) ∧
      (∀ g : (Fin r → Mat d) × (Fin r → Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ U, |g U| ≤ Cg * (1 + ‖U‖ ^ q)) →
        (∀ᶠ N in atTop, Integrable g (designPairLaw (M N) (D N) (m N) (hm N))) ∧
        Integrable (fun p : ((Fin r → Mat d) × (Fin r → Mat d)) × (Ω₀ × Ω₀) ↦
          g ((fun j ↦ p.1.1 j * MatrixChaos.brownianSL hG₀ t.toNNReal p.2.1),
            (fun j ↦ p.1.2 j * MatrixChaos.brownianSL hG₀ t.toNNReal p.2.2)))
          (π₀.prod (P₀.prod P₀)) ∧
        Tendsto (fun N ↦ ∫ U, g U ∂designPairLaw (M N) (D N) (m N) (hm N)) atTop
          (𝓝 (∫ A, ∫ ω₀, ∫ ω₀', g ((fun j ↦ A.1 j * MatrixChaos.brownianSL hG₀ t.toNNReal ω₀),
            (fun j ↦ A.2 j * MatrixChaos.brownianSL hG₀ t.toNNReal ω₀')) ∂P₀ ∂P₀ ∂π₀))) :=
  by exact IntermittentField.Provider.tendsto_designPairLaw d hd cstar hcstar κ hκ

end

end IntermittentField
