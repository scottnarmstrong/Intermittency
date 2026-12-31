module

public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant

/-!
# The statement of the insertion at the children (Proposition p.wt.children)

AZ `sections/08-weighted.tex:231-237`, Proposition p.wt.children, as a proposition which can be used as a
hypothesis.

The constants are quantified as in `AnomalousScaling.Interfaces.WeightedMomentsBStmt` (Appendix A, (Q1)–(Q6)).
The children of `V = (I, x, m_b)` are the windows `childWindow h V z`, `z ∈ cellIndex d 0 h`; each
is regarded as a root `(v, c_♯)` with one set `T` of marked scales adapted to the children (scale
`m_{b-1}`, `08:22`). The hypothesis that the product of the expansion of `Y` with the expansion of
`Π_v` (`08:227-229`, rate zero, degree at most `3N`, `12:400`) is admissible is stated as: every
index of the expansion of `Y` is admissible and has degree at most `D - 3N`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.Interfaces

/-- The statement of `p.wt.children` (`08:231-237`): let `b ≥ 1` with `𝓗_K(b)`, `K ∈ [1, 2]`,
`V = (I, x, m_b)`, `c_♯ ∈ [m_b, m_b + (N_* - 1)h]` and `M ≥ 0`. If `Y ≥ 0` has, at every child `v` of `V`
regarded as a root `(v, c_♯)`, an admissible expansion with `𝔫_{8p}(Y) ≤ M` whose product with the expansion
of `Π_v` is admissible, then `E[Y^p 𝖰_V] ≤ (CM)^p E 𝖰_V`, and `E Y ≤ M`. -/
@[expose] def WeightedChildrenStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
  -- (Q1)
  ∃ cb : ℝ, cb ∈ Set.Ioc 0 1 ∧ ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
  ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
  -- (Q2)
  ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
  -- (Q3), (Q4)
  ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    2 ^ 12 * N ≤ D →
  -- (Q5)
  ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
  -- the statement in the range
  ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
  ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
  ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), 1 ≤ b → ∀ K : ℝ, K ∈ Set.Icc 1 2 →
    AlmostMonotone M n e e' p κ r K b →
  ∀ (V : Window d) (z : Fin d → ℤ) (hl : n + 2 ≤ V.scale),
    V.scale = residueScale n (blockLength κ M.gamma) r b → (V.rot : Mat d) = 1 →
    V.centre = (3 : ℝ) ^ n • (fun i ↦ (z i : ℝ)) →
    let h := (blockLength κ M.gamma).toNat
    let rs := rStar cT cstar M.gamma h
    let Q := fun ω ↦ ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hl z e' p ω)
  ∀ (csharp : ℤ), V.scale ≤ csharp → csharp ≤ V.scale + ((Nstar : ℤ) - 1) * h →
  ∀ (Mb : ℝ), 0 ≤ Mb →
  ∀ (T : Finset ℤ), IsMarkedScales h T → IsAdapted n h r (b - 1) T →
  ∀ Y : (ℤ → ShellField d) → ℝ≥0∞,
    (∀ z' ∈ cellIndex d 0 h, ∃ (ι : Type) (_ : Countable ι)
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T (childWindow h V z')
        csharp s₀ rs ι Y),
      (∀ α, (E.index α).Admissible D aStar ∧ (E.index α).factors.length + 3 * N ≤ D) ∧
        E.norm CX (radiusProfile Ct p M.gamma rs) (ENNReal.ofReal (8 * p)) ≤
          ENNReal.ofReal Mb) →
    ∫⁻ ω, Y ω ^ p * Q ω ∂completedLaw M ≤
        ENNReal.ofReal (C * Mb) ^ p * ∫⁻ ω, Q ω ∂M.P.toMeasure ∧
      ∫⁻ ω, Y ω ∂completedLaw M ≤ ENNReal.ofReal Mb

end AnomalousScaling.Interfaces
