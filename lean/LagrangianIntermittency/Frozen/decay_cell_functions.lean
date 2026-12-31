module

import LagrangianIntermittency.Provider.decay_cell_functions
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime

/-! # `decay_cell_functions`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:579-584`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

noncomputable section

/-- Proposition 4.8 (`01-statements.tex:579–584`), decay on functions of the cells, `e.decay`. `C_*` depends
only on the data, `R`, `λ`, `s₋`, `s₊`. Along every sequence of models (`γ → 0`, each `γ_N ≤ γ_SS`) with
`ϱ_{n+2} ≤ R`, `H_m(n) → λ`, and `n < n' < m − 2` with `n' − n → ∞`, `m − n' → ∞`; for `U = □_{m−o}` with
`o = 2` for every term or `o = 0` for every term; for every `K ≥ 4` and both signs:
`limsup_N sup_{s ∈ [s₋,s₊]} sup_{g ∈ 𝒜_K} 𝔼[⨍_U |𝔼^x_{±ω}[g(ω, X_{sτ_{n'}}) 1_{sτ_{n'} < T(U)}]|² dx]
≤ C_* 3^{−K}`, where `𝒜_K` is the set of jointly measurable `g` with values in `[−2,2]` such that for
every `ω ∈ Ω_♮`, `g(ω,·)` is constant on each cell of `𝒞_n(U)` and has mean zero on each cell of
`𝒞_{n'−K}(U)` (a function on `Ω_♮ × U` extended measurably; values elsewhere never enter). -/
theorem decay_cell_functions (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R lam : ℝ) (hlam : 0 ≤ lam) (sminus splus : ℝ)
    (hs : 0 < sminus ∧ sminus ≤ splus) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧
    ∀ (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32), Tendsto γ atTop (𝓝 0) →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) (γ N) cstar) →
      (∀ N, IsRotationInvariant (M N)) →
    ∀ m n n' : ℕ → ℤ, (∀ N, n N < n' N ∧ n' N < m N - 2) →
      Tendsto (fun N ↦ n' N - n N) atTop atTop → Tendsto (fun N ↦ m N - n' N) atTop atTop →
      (∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) →
      Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam) →
    ∀ o : ℤ, o = 2 ∨ o = 0 → ∀ K : ℤ, 4 ≤ K → ∀ neg : Bool,
      let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N - o)
      let A : ℕ → Set ((ℤ → ShellField d) → Vec d → ℝ) := fun N ↦
        {g | Measurable (Function.uncurry g) ∧ (∀ ω x, |g ω x| ≤ 2) ∧
          ∀ ω ∈ OmegaReg d (γ N),
            (∀ y ∈ cellIndex d (n N) (m N - o), ∀ x ∈ cube (latticePt (n N) y) (n N),
              ∀ x' ∈ cube (latticePt (n N) y) (n N), g ω x = g ω x') ∧
            ∀ y ∈ cellIndex d (n' N - K) (m N - o),
              ∫ x in cube (latticePt (n' N - K) y) (n' N - K), g ω x = 0}
      let E : ℕ → ℝ → ((ℤ → ShellField d) → Vec d → ℝ) → ℝ≥0∞ := fun N s g ↦
        let t : ℝ≥0 := (s * diffusiveTime (M N) (n' N)).toNNReal
        ∫⁻ ω, (volume (U N))⁻¹ * (∫⁻ x in U N, ENNReal.ofReal ((∫ w, Set.indicator
            {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime (U N) w}
            (fun w ↦ g ω (w t)) w
            ∂(cutoffDiffusion hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N)
              (if neg then ShellField.negateSequence ω else ω) x).toMeasure) ^ 2))
          ∂(M N).P.toMeasure
      limsup (fun N ↦ ⨆ s ∈ Set.Icc sminus splus, ⨆ g ∈ A N, E N s g) atTop ≤
        ENNReal.ofReal (Cstar * (3 : ℝ) ^ (-K)) :=
  by exact LagrangianIntermittency.Provider.decay_cell_functions d hd cstar hcstar R lam hlam sminus splus hs

end

end LagrangianIntermittency
