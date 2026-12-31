module

public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import SpontaneousStochasticity.Gauss.ViscousClock
import LagrangianIntermittency.Process.Negate.Sample

/-! # The Erlang formula for the cutoff diffusion

`sections/10-clt.tex:8–10` and `:23–29` (`e.clt.erlang`): for `ω ∈ Ω_♮`, `k ≥ 0`, a bounded
continuous datum `f` on an axis cube `U` and `x ∈ U`, the `k`-th power of the discounted killed
resolvent of the cutoff diffusion is the expectation of `f(X_t) 1_{t<T(U)}` at an independent sum of
`k` exponential clocks. The proof is SS's formula for the canonical viscous family of `ω^{(m)}`
(`Process.ljnegs_cutoffDiffusion_eq_livePathLawFor`). -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped BoundedContinuousFunction ENNReal NNReal

namespace LagrangianIntermittency.Invariance

variable {d : ℕ}

/-- **Erlang formula** (`e.clt.erlang`) for the cutoff diffusion: for `ω ∈ Ω_♮`, every `k`, every
`f ∈ C_b(U)` on the axis cube `U = openCube z r` and `x ∈ U`, the `k`-th power of SS's discounted
killed resolvent of the cutoff field of `ω` at `f` equals the integral of `f(X_t) 1_{t<T(U)}` against
the product of the law of the `k`-fold exponential clock sum and the cutoff diffusion from `x`. -/
theorem llerl_iterate [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (rate : Set.Ioi (0 : ℝ)) (k : ℕ) (f : openCube z r →ᵇ ℝ) (x : openCube z r) :
    (Gauss.gaussianViscousCubeDiscountedResolvent hd hγ
        ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩ ⟨M.nu, M.nu_pos⟩ z hr rate)^[k] f x =
      ∫ p : ℝ≥0 × ContinuousPath (Vec d),
        {p : ℝ≥0 × ContinuousPath (Vec d) |
          (p.1 : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r) p.2}.indicator
          (fun p ↦ Viscous.extendCubeDatum (openCube z r) f (p.2 p.1)) p
          ∂(Brown.exponentialClockSum rate k).prod
            (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x.1).toMeasure := by
  rw [Process.ljnegs_cutoffDiffusion_eq_livePathLawFor hd hγ _ m hω]
  exact Gauss.gaussian_viscousCubeDiscountedResolvent_iterate_exponentialClockSum hd hγ _ _ z hr
    rate k f x

end LagrangianIntermittency.Invariance
