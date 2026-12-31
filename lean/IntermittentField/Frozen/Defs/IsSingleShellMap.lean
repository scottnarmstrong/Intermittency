module

public import IntermittentField.Frozen.Defs.unitShell
public import IntermittentField.Frozen.Defs.c1NormOn
public import IntermittentField.Frozen.Defs.shellPotential

/-! # `IsSingleShellMap`

Source: *The intermittent field*, `sections/01-statements.tex:421-425`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix DivergenceFormProcess.Form
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- A single-shell map of index `k` and amplitude `c₀ > 0` (`01-statements.tex:421-425`), along the models
`M N` (scale `m N`, intensity `γ N → 0`): `Φ N true`, `Φ N false` are the maps `Φ_k^{γ_N,±}` of `D` into
itself, `C¹` on `D` and jointly measurable in (shells, `ω'`, `x`), defined on the probability space `ℙ_N ⊗ Q`
of the shells and of an independent random element `ω'`, such that (e.F.maps): for every compact `K' ⊆ D` and
`p ∈ [1, ∞)`,
`γ_N^{−1/2}(Φ^{γ_N,±} − id) → ±c₀ ψ^{[k]}` in `L^p(ℙ_N ⊗ Q; C¹(K'))`, `ψ^{[k]}` the potential of
`J^{[k]}(3^k ·)`. -/
@[expose] def IsSingleShellMap [NeZero d] (M : ℕ → ABKModel d) (γ : ℕ → ℝ) (m : ℕ → ℤ) (k : ℕ)
    (c₀ : ℝ) {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Φ : ℕ → Bool → (ℤ → ShellField d) → Ω' → Vec d → Vec d) : Prop :=
  0 < c₀ ∧
  (∀ N b, Measurable fun q : ((ℤ → ShellField d) × Ω') × Vec d ↦ Φ N b q.1.1 q.1.2 q.2) ∧
  (∀ N b ω ω', MapsTo (Φ N b ω ω') (cube (0 : Vec d) 0) (cube (0 : Vec d) 0)) ∧
  (∀ N b ω ω', ContDiffOn ℝ 1 (Φ N b ω ω') (cube (0 : Vec d) 0)) ∧
  ∀ K' : Set (Vec d), IsCompact K' → K' ⊆ cube (0 : Vec d) 0 → ∀ p : ℝ, 1 ≤ p → ∀ b : Bool,
    Tendsto (fun N ↦ ∫⁻ q, c1NormOn K' (fun x ↦
        (γ N) ^ (-(1 / 2 : ℝ)) • (Φ N b q.1 q.2 x - x) - (if b then c₀ else -c₀) •
          shellPotential (fun y ↦ unitShell (γ N) (m N) k q.1 ((3 : ℝ) ^ k • y)) x) ^ p
        ∂((M N).P.toMeasure.prod Q)) atTop (𝓝 0)

end

end IntermittentField
