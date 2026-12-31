module

import MatrixChaos.Provider.noiseConst_pos
public import MatrixChaos.Frozen.Defs.noiseConst
public import MatrixChaos.Frozen.Defs.IsRadial
public import MatrixChaos.Frozen.Defs.SatisfiesK2

/-! # `noiseConst_pos`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:414`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatrixChaos

variable {d : ℕ}

/-- Theorem 4.6, sentence after (e.noise.const), and Lemma 10.1, first sentence: for `k₀` which
satisfies (K2) (with `κ₀ = 1`) and is radial, and `γ ≥ d`, `c_{γ,k₀} ∈ (0, ∞)` (finiteness is
part of the claim, since a non-integrable integrand has Bochner integral `0`). -/
theorem noiseConst_pos (hd : 2 ≤ d) {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hrad : IsRadial φ) {γ : ℝ} (hγ : (d : ℝ) ≤ γ) :
    0 < noiseConst d γ k₀ :=
  by exact MatrixChaos.Provider.noiseConst_pos hd hk₀ hrad hγ

end MatrixChaos
