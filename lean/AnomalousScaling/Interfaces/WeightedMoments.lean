module

public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.normalization
public import AnomalousScaling.Frozen.Defs.structureFunction

/-!
# The statements on the weighted moments (Theorem t.wt.moments)

AZ `sections/08-weighted.tex:24-42`, Theorem t.wt.moments (a)–(d), as four propositions which can be
used as hypotheses.

**Constants.** After the data `d, c*, κ` come, in the order of Appendix A: (Q1) `C_δ ≥ C_δ₀` and
`c_T ∈ (0, c_b]` (both thresholds are §8 constants), and the count constants
`ε₀ ∈ (0, 1/4]`, `δ_cnt ∈ (0, 1]`, `C_X ≥ 1` of 07:49; (Q2) `N_* ≥ 1`, `a_*` and
`s₀ ∈ (0, 1/32]`; (Q3) a cap exponent `E_* ≥ E₀`; (Q4) `N` subject to the two conditions of (Q4)
and `D ≥ 2¹² N`, with `q_* = 16 (D + 3)`; (Q5) `C_𝔱 ≥ C_fr`. Then the `C` and `c₀` of the
statement, the range constant `c ≤ c₀` and the threshold `γ₀(c)`, as in Definition d.range.

**Objects.** `h = (blockLength κ M.gamma).toNat`, the scales `m_a = residueScale n h r a`,
`L₀ = n + 2`, `S*_V = maximalObservable` with `σ̄ = sigmaBar M`, the root expansions of
`AnomalousScaling.Root.RootExpansion` with the base radius `𝔯_* = rStar c_T c* γ h` and the profiles
`radiusProfile C_𝔱 p γ 𝔯_*`. Means `E` of shell-measurable variables are taken under `M.P`;
means involving a variable with a root expansion under the completed law `completedLaw M`, on
which expansions live.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.Interfaces

/-- The statement of `t.wt.moments`(a) (`08:27-31`): for every integer `b ≥ 0` and every window `V`
of scale `m_b`, `E S*_V(a_{m_b}) ≤ C^p B_p max {𝒮_p(L₀), 𝒮_p(m_a) : 0 ≤ a < b}`. -/
@[expose] def WeightedMomentsAStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
  -- (Q1); the other constants of Appendix A do not enter the statement
  ∃ Cδ₀ : ℝ, 1 ≤ Cδ₀ ∧ ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
  -- the statement in the range
  ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
  ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
  ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (V : Window d),
    V.scale = residueScale n (blockLength κ M.gamma) r b →
    (∫⁻ ω, maximalObservable (sigmaBar M) Cδ n e' p V (coeffField M.nu V.scale ω)
        ∂M.P.toMeasure) ≤
      ENNReal.ofReal (C ^ p * normalization e' p) *
        max (structureFunction M n e e' p (n + 2))
          ((Finset.range b).sup fun a ↦
            structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r a))

/-- The statement of `t.wt.moments`(b) (`08:32-36`): under `𝓗_K(b)`, `K ∈ [1, 2]`, for a window `V`
of scale `m_b` and `S = S*_V(a_{m_b})`, `0 < E S ≤ C^p B_p 𝒮_p(m_b)`, and every `Y ≥ 0` with an
admissible expansion at a root `(V, c_V)` whose marked scales are adapted to `V` (`08:22`) satisfies
`E[Y^p S] ≤ (C 𝔫_{q_* p}(Y))^p E S`. -/
@[expose] def WeightedMomentsBStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
  -- (Q1)
  ∃ Cδ₀ cb : ℝ, 1 ≤ Cδ₀ ∧ cb ∈ Set.Ioc 0 1 ∧
  ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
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
  ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (K : ℝ), K ∈ Set.Icc 1 2 →
    AlmostMonotone M n e e' p κ r K b →
  ∀ V : Window d, V.scale = residueScale n (blockLength κ M.gamma) r b →
    let h := (blockLength κ M.gamma).toNat
    let rs := rStar cT cstar M.gamma h
    let S := fun ω ↦ maximalObservable (sigmaBar M) Cδ n e' p V (coeffField M.nu V.scale ω)
    (0 < ∫⁻ ω, S ω ∂M.P.toMeasure ∧
      ∫⁻ ω, S ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (C ^ p * normalization e' p) * structureFunction M n e e' p V.scale) ∧
    ∀ (T : Finset ℤ) (cV : ℤ), IsAdapted n h r b T → IsRoot h Nstar V cV T →
    ∀ (ι : Type) [Countable ι] (Y : (ℤ → ShellField d) → ℝ≥0∞)
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y),
      (∀ α, (E.index α).Admissible D aStar) →
      ∫⁻ ω, Y ω ^ p * S ω ∂completedLaw M ≤
        (ENNReal.ofReal C * E.norm CX (radiusProfile Ct p M.gamma rs)
            (ENNReal.ofReal (16 * ((D : ℝ) + 3) * p))) ^ p *
          ∫⁻ ω, S ω ∂M.P.toMeasure

/-- The statement of `t.wt.moments`(c) (`08:37-40`): under the hypotheses of (b), for
`V = (I, x, m_b)`, `x = 3^n z`, (b) holds with `S` replaced by the cell moment
`𝖰_V = ⨍_{y ∈ 3^nℤ^d ∩ I_V} |Q^t_{W_V,y} e'|^p`, and `E 𝖰_V = 𝒮_p(m_b)`. -/
@[expose] def WeightedMomentsCStmt : Prop :=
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
  ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (K : ℝ), K ∈ Set.Icc 1 2 →
    AlmostMonotone M n e e' p κ r K b →
  ∀ (V : Window d) (z : Fin d → ℤ) (hl : n + 2 ≤ V.scale),
    V.scale = residueScale n (blockLength κ M.gamma) r b → (V.rot : Mat d) = 1 →
    V.centre = (3 : ℝ) ^ n • (fun i ↦ (z i : ℝ)) →
    let h := (blockLength κ M.gamma).toNat
    let rs := rStar cT cstar M.gamma h
    let Q := fun ω ↦ ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hl z e' p ω)
    (0 < ∫⁻ ω, Q ω ∂M.P.toMeasure ∧
      ∫⁻ ω, Q ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (C ^ p * normalization e' p) * structureFunction M n e e' p V.scale) ∧
    (∀ (T : Finset ℤ) (cV : ℤ), IsAdapted n h r b T → IsRoot h Nstar V cV T →
      ∀ (ι : Type) [Countable ι] (Y : (ℤ → ShellField d) → ℝ≥0∞)
        (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y),
        (∀ α, (E.index α).Admissible D aStar) →
        ∫⁻ ω, Y ω ^ p * Q ω ∂completedLaw M ≤
          (ENNReal.ofReal C * E.norm CX (radiusProfile Ct p M.gamma rs)
              (ENNReal.ofReal (16 * ((D : ℝ) + 3) * p))) ^ p *
            ∫⁻ ω, Q ω ∂M.P.toMeasure) ∧
    ∫⁻ ω, Q ω ∂M.P.toMeasure = structureFunction M n e e' p V.scale

/-- The statement of `t.wt.moments`(d) (`08:41`): for `b ≥ 1`, a window `V` of scale `m_b` and a
root `(V, c_V)`, `c_V ∈ [m_b, m_b + N_* h]`, with marked scales adapted to `V`, every index `ι` of
degree at most `D` and rate at most `a_*`, with any radii, satisfies `‖Y^ι_V‖_{L^{4p}} ≤ 𝔱(ι)`. -/
@[expose] def WeightedMomentsDStmt : Prop :=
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
  ∃ c₀ : ℝ, c₀ ∈ Set.Ioc 0 1 ∧
  ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), 1 ≤ b →
  ∀ V : Window d, V.scale = residueScale n (blockLength κ M.gamma) r b →
    let h := (blockLength κ M.gamma).toNat
    let rs := rStar cT cstar M.gamma h
    ∀ (T : Finset ℤ) (cV : ℤ), IsAdapted n h r b T → IsRoot h Nstar V cV T →
    ∀ ι : PureIndex RootAtom, ι.factors.length ≤ D → ι.rate ≤ aStar →
      eLpNorm (ι.eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V cV)
          (rootError M.nu M.gamma (sigmaBar M) V cV s₀ rs))
        (ENNReal.ofReal (4 * p)) (completedLaw M) ≤
        ι.profile CX (radiusProfile Ct p M.gamma rs)

end AnomalousScaling.Interfaces
