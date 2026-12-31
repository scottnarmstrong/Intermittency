module

import QuenchedIntermittency.Provider.oscillation_gram_spec
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.existsUnique_affineSlope
public import QuenchedIntermittency.Frozen.Defs.Flat_qigramComb
public import QuenchedIntermittency.Frozen.Defs.Flat_qigramMatrix

/-! # `oscillation_gram_spec`

Source: *Quenched intermittency*, `sections/07-flat.tex:5-18`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Set Topology TopologicalSpace Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (normalizedL2On)
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

noncomputable section

/-- Lemma 9.1(a)–(c): the Gram matrix of the oscillations on a cube. -/
theorem oscillation_gram_spec (d : ℕ) (_hd : 2 ≤ d) (x₀ : Vec d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (_hℓ₁ : ℓ ≤ 1) (U : Fin d → Vec d → ℝ)
    (hQ : Metric.ball x₀ (ℓ / 2) ⊆ cube (0 : Vec d) 0)
    (hU : ∀ a, ContinuousOn (U a) (closure (cube (0 : Vec d) 0))) :
    let Q := Metric.ball x₀ (ℓ / 2)
    let G := Flat.qigramMatrix Q U
    (∀ ξ : Vec d, ξ ⬝ᵥ G.mulVec ξ = normalizedL2On Q (Flat.qigramComb Q U ξ) ^ 2) ∧
    (G.det = 0 ↔ ∃ ξ : Vec d, ∑ a, ξ a ^ 2 = 1 ∧
      ∃ c : ℝ, ∀ x ∈ Q, ∑ a, ξ a * U a x = c) ∧
    ((∀ a x, x ∈ closure (cube (0 : Vec d) 0) → U a x = x a) →
      G = (ℓ ^ 2 / 12) • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
    ((∑ a, eLpNorm (fun x ↦ U a x - x a) 2 (volume.restrict (cube (0 : Vec d) 0))) ≤
      ENNReal.ofReal ((4 * Real.sqrt 3)⁻¹ * ℓ ^ (1 + (d : ℝ) / 2)) →
      (∀ ξ : Vec d, ∑ a, ξ a ^ 2 = 1 → ℓ ^ 2 / 48 ≤ ξ ⬝ᵥ G.mulVec ξ) ∧
      (ℓ ^ 2 / 48) ^ d ≤ G.det) :=
  by exact QuenchedIntermittency.Provider.oscillation_gram_spec d _hd x₀ ℓ hℓ _hℓ₁ U hQ hU

end

end QuenchedIntermittency
