module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.BrownianMotion.Basic

/-! # `IsCRVData`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:495-500`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The kernels recalled before Theorem 5.3 (`01-statements.tex:495–498`): `θ ∈ (-1, 1/(d - 1)]`, `g_* > 0`,
`L > 0`, `K(z) = g_* log_+(L/|z|) + g(z)` for `z ≠ 0` with `g` bounded and continuous, `K` of positive type
(`∬ K(x - y) f(x) f(y) dx dy ≥ 0` for `f ∈ C_c(ℝ^d)`, the notion used at 11:62), and, for `0 < ε < L`, a
kernel `K_ε` with `K_ε(z) = K(z)` for `|z| > ε` and `K_ε(0) = g_*(log(L/ε) + 1)`. -/
structure IsCRVData (θ gstar L : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (Keps : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- `θ ∈ (-1, 1/(d - 1)]`. -/
  theta_mem : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))
  /-- `g_* > 0`. -/
  gstar_pos : 0 < gstar
  /-- `L > 0`. -/
  L_pos : 0 < L
  /-- `K = g_* log_+(L/|·|) + g` off the origin, `g` bounded and continuous. -/
  exists_g : ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, Continuous g ∧ (∃ C, ∀ z, |g z| ≤ C) ∧
    ∀ z, z ≠ 0 → K z = gstar * max (Real.log (L / ‖z‖)) 0 + g z
  /-- `K` is of positive type. -/
  posType : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
    0 ≤ ∫ x, ∫ y, K (x - y) * f x * f y
  /-- `K_ε = K` off the ball `B(0, ε)`. -/
  Keps_eq : ∀ ε ∈ Set.Ioo 0 L, ∀ z, ε < ‖z‖ → Keps ε z = K z
  /-- `K_ε(0) = g_*(log(L/ε) + 1)`. -/
  Keps_zero : ∀ ε ∈ Set.Ioo 0 L, Keps ε 0 = gstar * (Real.log (L / ε) + 1)

end MatrixChaos
