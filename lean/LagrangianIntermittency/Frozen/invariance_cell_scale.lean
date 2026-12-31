module

import LagrangianIntermittency.Provider.invariance_cell_scale
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import SpontaneousStochasticity.Brown.Path
public import LagrangianIntermittency.Frozen.Defs.windowOf

/-! # `invariance_cell_scale`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:542-562`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

noncomputable section

/-- Proposition 4.6 (`01-statements.tex:542–562`), invariance principle at the scale of the cells.
`γ₂ ≤ γ_SS`, `N₂` and `c` depend only on `d`, `c*`, `s₊`; `η : (0,γ₂] × ℕ → [0,∞)` depends only on `d`, `c*`,
`s₋`, `s₊` and tends to `0` as `γ → 0` and `k → ∞`. For a law with `γ ≤ γ₂`, every `ν`, `m ≥ n + N₂` and
`y ∈ ℝ^d`, with `K = min{⌈|log₃γ|/24⌉, ⌊(m−n)/2⌋ − 4}`, `U = y + □_{n+K}`, `η = η(γ, m−n)`, there is an event
`𝒢(y)` with `ℙ[𝒢(y)ᶜ] ≤ exp(−c γ^{−1/3} |log γ|^{−6})` on which, for both signs and every
`x ∈ y + □̄_{n+K−1}`: (a) `e.clt.fixed` for every `s ∈ [s₋,s₊]` and every `ψ : ℝ^d → [−1,1]` with Lipschitz
constant at most one, and `𝖯^x_{±ω}[T(U) ≤ 2s₊τ_n] ≤ η`; (b) `e.clt.path` for every
`Ψ : C([0,s₊];ℝ^d) → [−1,1]` with Lipschitz constant at most one for the uniform norm. (The event is written
through its complement, `ℙ[𝒢ᶜ] ≤ …` with the outer measure, which is equivalent to the existence of a
measurable such event.) -/
theorem invariance_cell_scale (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (splus : ℝ) (hsplus : 0 < splus) :
    ∃ γ₂ : ℝ, ∃ N₂ : ℕ, ∃ c : ℝ, 0 < γ₂ ∧ γ₂ ≤ 1 / 32 ∧ 0 < c ∧
    ∀ sminus : ℝ, 0 < sminus → sminus ≤ splus →
    ∃ η : ℝ → ℕ → ℝ, (∀ g k, 0 ≤ η g k) ∧
      Tendsto (fun q : ℝ × ℕ ↦ η q.1 q.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₂ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + N₂ ≤ m → ∀ y : Vec d,
      let K : ℤ := min ⌈|Real.logb 3 γ| / 24⌉ (⌊((m - n : ℤ) : ℝ) / 2⌋ - 4)
      let U : Set (Vec d) := cube y (n + K)
      let τ : ℝ := diffusiveTime M n
      let e : ℝ := η γ (m - n).toNat
      ∃ G : Set (ℤ → ShellField d),
        M.P.toMeasure Gᶜ ≤
          ENNReal.ofReal (Real.exp (-(c * γ ^ (-(1 / 3 : ℝ)) / |Real.log γ| ^ 6))) ∧
        ∀ ω ∈ G, ∀ ω' ∈ ({ω, ShellField.negateSequence ω} : Set (ℤ → ShellField d)),
        ∀ x ∈ closure (cube y (n + K - 1)),
          let L : Measure (ContinuousPath (Vec d)) :=
            (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω' x).toMeasure
          (∀ s ∈ Set.Icc sminus splus, ∀ ψ : Vec d → ℝ, (∀ v, |ψ v| ≤ 1) →
              (∀ v v', |ψ v - ψ v'| ≤ Book.Ch02.vecNorm (v - v')) →
            |∫ w, Set.indicator
                  {w : ContinuousPath (Vec d) | (((s * τ).toNNReal : ℝ≥0) : ℝ≥0∞) <
                    ContinuousPath.exitTime U w}
                  (fun w ↦ ψ ((3 : ℝ) ^ (-n) • (w (s * τ).toNNReal - x))) w ∂L -
              ∫ v, ψ (Real.sqrt (2 * s) • v) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)| ≤ e) ∧
          L {w | ContinuousPath.exitTime U w ≤ ENNReal.ofReal (2 * splus * τ)} ≤ ENNReal.ofReal e ∧
          ∀ Ψ : C(Set.Icc (0 : ℝ) splus, Vec d) → ℝ, (∀ φ, |Ψ φ| ≤ 1) →
            (∀ φ φ', |Ψ φ - Ψ φ'| ≤ ⨆ s, Book.Ch02.vecNorm (φ s - φ' s)) →
            |∫ w, Ψ (windowOf 0 splus τ fun t ↦ (3 : ℝ) ^ (-n) • (w t - x)) ∂L -
              ∫ w, Ψ (windowOf 0 splus 1 fun t ↦ w t)
                ∂(Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure| ≤ e :=
  by exact LagrangianIntermittency.Provider.invariance_cell_scale d hd cstar hcstar splus hsplus

end

end LagrangianIntermittency
