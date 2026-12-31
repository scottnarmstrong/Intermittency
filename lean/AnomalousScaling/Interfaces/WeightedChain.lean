module

public import AnomalousScaling.Weighted.Defs.Decomposition
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Weighted.Weights.Bounds
public import AnomalousScaling.Weighted.Split.Rare
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.structureFunction

/-!
# Statements of the lemmas of §8 on chains

Intermediate statements of AZ §8 (`sections/08-weighted.tex`), written as propositions which can be used as
hypotheses: Proposition `p.wt.tree` (566–571), Corollary `c.wt.root` (633–646) and Lemma `l.wt.leaf` (652–697,
statement part).

Common conventions: the law is `completedLaw M`; `σ = sigmaBar M`; the profiles are `radiusProfile C_𝔱 p γ 𝔯_*` with
`𝔯_* = rStar c_T c_* γ h`; `θ₁ = thetaOne`; the pure factor `Y^ι_w` of the root `(w, c_w)` is
`ι.eval (rootCountExp …) (rootError …)`; the decompositions are `RootDecomposition` (08:476–480) with the bounds of
Lemma `l.wt.split` (08:488) in the form used by Lemma `l.wt.sizes`; `Ξ_{w,v}(ι)` and `Ξ_w(ι)` are `childSize` and
`windowSize` (08:510–514); `𝖬_a = robustMax`, `S^♭_w = flatObservable`, `x_w = windowShellSum γ l̄ w`,
`Φ = phiWeight`, `C_Φ = phiCoefficient C_sl C_χ C_h`, `C_h = badConstant d h`, `Q^{(𝖺)}_v = childWeight`,
`Q̄^{(𝖺)} = childWeightBound`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.Interfaces

/-- The statement of `p.wt.tree` (AZ Proposition 8.13, `08:566-571`).

There is `C_tr ≥ 1` depending only on `d`, `c_*` such that, in the range, for a tree of a window
`V` of scale `m_b` (root cutoff `c_V`, top `l̄ ≥ m_b`, marked scales `T` adapted to `V`), any
decompositions `E w z ι 𝖺` of `Y^ι_w Q^{(𝖺)}_v` at the children `v = childWindow h w z` of the
windows `w` of the tree which are not bottom windows, with the bounds of Lemma `l.wt.split`, every
window `w` of scale `m_a` of the tree and every index `ι` of degree `≤ D` and rate `≤ a_*` (any
radii):
`E[(Y^ι_w)^p S^♭_w | 𝒰_w] ≤ (C_tr 𝔱(ι))^p 𝖬_{a-1} Ξ_w(ι) Φ(x_w)` almost surely.

The constants `C_sl`, `c_b` (Lemma `l.wt.recursion`), the threshold `C_δ ≥ 48 C_ex` (08:533),
and the constant `c_sg` of the weights (08:533,
Lemma `l.wt.shells`(c)) are chosen with `C_tr`, before the range; the threshold `C_fr ≤ C_𝔱`
(Lemma `l.wt.transfer`, `exists_weighted_conditional_sizes`) is chosen after `s₀`, `D`, `a_*` (Appendix A); the number
`ς` of Lemma `l.wt.split` is any number with `0 ≤ ς ≤ C' γ^{b'}`, for constants `C', b' > 0` fixed before the range.
`Ξ_w(ι)` is formed over the children `z ∈ cellIndex d 0 h` if `w` is not a bottom window,
and over no child at a bottom window (08:512). -/
@[expose] def wtTreeStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar κ : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  κ ∈ Set.Ioo (2 / 3) 1 →
  ∃ Ctr ≥ (1 : ℝ), ∃ Csl ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ),
  ∃ csg₀ > (0 : ℝ),
  ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
  ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar D aStar : ℕ), 1 ≤ Nstar →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct csg C' b' : ℝ}, Cδ₀ ≤ Cδ → cT ∈ Set.Ioc 0 cb → Cfr ≤ Ct →
  csg ∈ Set.Ioc 0 csg₀ → 0 < C' → 0 < b' →
  ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ ς : ℝ, 0 ≤ ς → ς ≤ C' * γ ^ b' →
  ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
  ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
  ∀ (cV top : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h r b T → V.scale ≤ top →
    let σ := sigmaBar M
    let θ₁ := thetaOne cT cstar γ h
    let rs := rStar cT cstar γ h
    let ρ := radiusProfile Ct p γ rs
    let q := ENNReal.ofReal (4 * p)
    let cut := treeCutoff h V cV
    let Y := fun (w : Window d) (i : PureIndex RootAtom) ↦
      i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T w (cut w))
        (rootError M.nu M.gamma σ w (cut w) s₀ rs)
    let Q := fun (w : Window d) (z : Fin d → ℤ) ↦
      childWeight M.nu M.gamma σ cb θ₁ h (childWindow h w z)
    let Qbar := childWeightBound d γ h
    let children := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    let CΦ := phiCoefficient Csl (chiConstant d) (badConstant d h)
    ∀ E : ∀ (w : Window d) (z : Fin d → ℤ) (i : PureIndex RootAtom) (k : Fin 3),
      RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T w (cut w) z s₀ rs D aStar
        (fun ω ↦ Y w i ω * Q w z k ω),
    (∀ w, IsTreeWindow n h r V w → w.scale ≠ bottomScale n h r b → ∀ z ∈ cellIndex d 0 h,
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar → ∀ k,
        eLpNorm (E w z i k).free q (completedLaw M) ≤ Qbar k * i.profile CX ρ ∧
        ∑ j, eLpNorm (fun ω ↦ (E w z i k).mult j ω * (E w z i k).selectedProfile CX ρ j ω) q
          (completedLaw M) ≤ ENNReal.ofReal ς * Qbar k * i.profile CX ρ) →
    ∀ w, IsTreeWindow n h r V w → ∀ a : ℤ, w.scale = residueScale n h r a →
    ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
      let t := i.profile CX ρ
      let S := if w.scale = bottomScale n h r b then ∅ else children
      let Ξ := windowSize (completedLaw M) (outsideSigma M w) p t (Y w i) S fun z ↦
        childSize (completedLaw M) (outsideSigma M w) p CX ρ (ENNReal.ofReal ς) t Qbar
          (E w z i)
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M)
            (fun η ↦ Y w i η ^ p * flatObservable σ Cδ M.nu n e' p top w η) ω ≤
          (ENNReal.ofReal Ctr * t) ^ p * robustMax M M.nu γ θ₁ n h r e' p (a - 1) * Ξ ω *
            ENNReal.ofReal (phiWeight csg θ₁ CΦ p (windowShellSum γ top w ω))

/-- The statement of `c.wt.root` (AZ Corollary 8.14, `08:633-646`).

With the constant `C_tr` of Proposition `p.wt.tree`: in the range, for a window `V` of scale
`m_b` and every `Y ≥ 0` with a root expansion at a root `(V, c_V)`, with marked scales adapted to
`V`, whose indices have degree `≤ D` and rate `≤ a_*`,
`E[Y^p S*_V(a_{m_b})] ≤ (√8 C_tr 𝔫_{2p}(Y))^p 𝖬_{b-1}`.

`C_tr` comes before the threshold `C_δ₀` of `C_δ` (so that Lemma `l.wt.leaf` may take
`C_δ ≥ 8√8 C_χ C_tr C_ex`, 08:697). The hypotheses on `s₀, C_X, δ_cnt, ε₀, N_*, D, N, E_*` are
those under which Lemma `l.wt.split` (`exists_weighted_child_split`) provides the decompositions. -/
@[expose] def wtRootStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar κ : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  κ ∈ Set.Ioo (2 / 3) 1 →
  ∃ Ctr ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ),
  ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
  ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
  ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
  Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
  max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct : ℝ}, Cδ₀ ≤ Cδ → cT ∈ Set.Ioc 0 cb → Cfr ≤ Ct →
  ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
  ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
  ∀ (cV : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h r b T →
  ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (ι : Type) [Countable ι]
    (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀
      (rStar cT cstar γ h) ι Y),
    (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
    ∫⁻ ω, Y ω ^ p * maximalObservable (sigmaBar M) Cδ n e' p V
        (coeffField M.nu (residueScale n h r b) ω) ∂completedLaw M ≤
      (ENNReal.ofReal (Real.sqrt 8 * Ctr) *
          E.norm CX (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal (2 * p))) ^ p *
        robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1)

/-- The statement of `l.wt.leaf` (AZ Lemma 8.15, `08:652-656`).

There are `C_sl ≥ 1` and `c_b ∈ (0,1]` (the constants of Lemma `l.wt.recursion`; the profile
constant `c_T` satisfies `c_T ≤ c_b`, 08:533) such that, in the range, for every residue `r` and
every integer `a ≥ 1`,
`(S̄^rob_{m_a})^{1/p} ≤ C_χ C_sl 𝒮_p(m_{a-1})^{1/p} + ½ 𝖬_{a-2}^{1/p}`. -/
@[expose] def wtLeafStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar κ : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  κ ∈ Set.Ioo (2 / 3) 1 →
  ∃ Csl ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∀ cT ∈ Set.Ioc 0 cb,
  ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
  ∀ a : ℤ, 1 ≤ a →
    let θ₁ := thetaOne cT cstar γ h
    robustMean M M.nu γ θ₁ n e' p (residueScale n h r a) ^ (1 / p) ≤
      ENNReal.ofReal (chiConstant d * Csl) *
          structureFunction M n e e' p (residueScale n h r (a - 1)) ^ (1 / p) +
        2⁻¹ * robustMax M M.nu γ θ₁ n h r e' p (a - 2) ^ (1 / p)

end AnomalousScaling.Interfaces
