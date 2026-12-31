module

public import QuenchedIntermittency.Lower.Cells.Far
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.cutoffSum
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Defs.Paths
public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Prelim.RegAB.Exceptional
public import AnomalousScaling.Weighted.Defs.Observables
public import IntermittentField.Frozen.Defs.structureFn

/-! # Good cells (`05-lower.tex:20`, Step 2 of the proof of Theorem 3.1)

For `t ≥ 1` and a cell `Q = cube (latticePt l zQ) l` of scale `l = l_t` (`W_Q = x_Q + □_{l+2}`):

* the *top conditions* are `LowTopErrors` (T1: the errors `e(x_Q + □_r; m'')` of
  `05-lower.tex:17`, i.e. AZ's `pathError` without marked scales, are at most `ε₂` for
  `r ∈ [l+2, l+2+b]`, `m'' ≥ r`) and `LowTopSkew` (T2: `Z⁺_Q ≤ γ^{-1/8}`, where
  `Z⁺_Q = d^{3/2} 3^{-γ(l+2)} (3^{l+2} ‖∇q‖_{L^∞(W_Q)} + 3^{2(l+2)} ‖∇²q‖_{L^∞(W_Q)})`,
  `q = k_m - k_{l+2}`, is `d^{3/2} 3^{-γ(l+2)}` times AZ's `skewSize 1 (l+2) W_Q q`);
* the *bottom conditions* for a cell `J` (index `uJ`, scale `l - 5`) are `LowBottomOne` (B1, with the
  constant `cw` in the `p`-th power form `Y^far(ζ) ≥ cw^p 𝒮_p(l+2; n)` for all unit `ζ`, equivalent to
  the infimum form), `LowBottomTwo` (B2, with AZ's `flatObservable` = `S^♭`) and `LowBottomThree`
  (B3, with AZ's `badScaleCount` = the count `𝒳_K` of AZ Lemma 5.4(b) for `{x : |x - x_K|_∞ <
  (2/3) 3^{l-2}}`, `(l₁, l₂) = (l-2, l-1)`, cutoff `l + 2`, empty marked set).

`LowGoodCell` is the conjunction (with `(3/4) c_win` in (B1)). The constants `cw, K2, Cδ, ε₂, b, ε₀,
δcnt, h, CX` are parameters (`C_6, c_win, γ_win` are the constants of Proposition 6.3 where the event is
used). -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

/-- (T1): `e(x_Q + □_r; m'') ≤ ε₂` for all integers `r ∈ [l+2, l+2+b]` and `m'' ≥ r`. -/
noncomputable def LowTopErrors (M : ABKModel d) (ω : ℤ → ShellField d) (ε₂ : ℝ) (b : ℕ) (l : ℤ)
    (zQ : Fin d → ℤ) : Prop :=
  ∀ r ∈ Finset.Icc (l + 2) (l + 2 + b), ∀ m'' : ℤ, r ≤ m'' →
    pathError M.nu (sigmaBar M) ∅ 1 ω (latticePt l zQ) r m'' ≤ ε₂

/-- `Z⁺_Q` of (T2), for the cutoff `m`, as an extended real. -/
noncomputable def lowSkewTop (M : ABKModel d) (ω : ℤ → ShellField d) (m l : ℤ)
    (zQ : Fin d → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((d : ℝ) ^ (3 / 2 : ℝ) * (3 : ℝ) ^ (-M.gamma * (((l + 2 : ℤ)) : ℝ))) *
    skewSize 1 (l + 2) (cube (latticePt l zQ) (l + 2))
      (fun y ↦ cutoffSum m ω y - cutoffSum (l + 2) ω y)

/-- (T2): `Z⁺_Q ≤ γ^{-1/8}`. -/
noncomputable def LowTopSkew (M : ABKModel d) (ω : ℤ → ShellField d) (m l : ℤ)
    (zQ : Fin d → ℤ) : Prop :=
  lowSkewTop M ω m l zQ ≤ ENNReal.ofReal (M.gamma ^ (-(1 / 8 : ℝ)))

/-- (B1) for the constant `cw`: `Y^far_{W_Q,J}(ζ) ≥ cw^p 𝒮_p(l+2; n)` for every unit `ζ`
(`inf_ζ Y^far(ζ)^{1/p} ≥ cw 𝒮_p(l+2;n)^{1/p}`). -/
noncomputable def LowBottomOne (M : ABKModel d) (ω : ℤ → ShellField d) (e' : Vec d) (p : ℝ)
    (n : ℤ) (cw : ℝ) (l : ℤ) (hnl : n ≤ l) (zQ uJ : Fin d → ℤ) : Prop :=
  ∀ ζ : Vec d, Book.Ch02.vecNorm ζ = 1 →
    ENNReal.ofReal (cw ^ p) * structureFn M e' p (l + 2) n (by lia) ≤
      ENNReal.ofReal (lowCellMoment M.nu_pos (l + 2) (latticePt l zQ) n p
        (lowFarRegion l zQ uJ) ω ζ)

/-- `∑_{a=1}^d S^♭_{K,a}` for the cell `K` of index `u`: AZ's `flatObservable` of the window
`w_K = (Id, x_K, l-3)` with `e'' = e_a` and top `l̄ = l + 2`. -/
noncomputable def lowFlatSum (M : ABKModel d) (ω : ℤ → ShellField d) (Cδ : ℝ) (n : ℤ) (p : ℝ)
    (l : ℤ) (u : Fin d → ℤ) : ℝ≥0∞ :=
  ∑ a : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single a 1) p (l + 2) (lowWindow l u) ω

/-- (B2): `⨍_{K ∈ 𝒦^far_{Q,J}} ∑_a S^♭_{K,a} ≤ K₂^p 𝒮_p(l+2; n)`. -/
noncomputable def LowBottomTwo (M : ABKModel d) (ω : ℤ → ShellField d) (e' : Vec d) (p : ℝ)
    (n : ℤ) (Cδ K2 : ℝ) (l : ℤ) (hnl : n ≤ l) (zQ uJ : Fin d → ℤ) : Prop :=
  (∑ᶠ u ∈ lowFarIndex l zQ uJ, lowFlatSum M ω Cδ n p l u) / (lowFarIndex l zQ uJ).ncard ≤
    ENNReal.ofReal (K2 ^ p) * structureFn M e' p (l + 2) n (by lia)

/-- The count `𝒳_K` of (B3): AZ's `badScaleCount` for `{x : |x - x_K|_∞ < (2/3) 3^{l-2}}`, the
scales `l₁ = l - 2`, the cutoff `l + 2`, the empty marked set, `ϑ = δcnt` and the thresholds
`ε_r = ε₀` (`regularityThreshold ∅ _ h ε₀`). -/
noncomputable def lowCount (M : ABKModel d) (ω : ℤ → ShellField d) (ε₀ δcnt h : ℝ) (l : ℤ)
    (u : Fin d → ℤ) : ℝ≥0∞ :=
  badScaleCount M.nu (sigmaBar M) ∅ 1 ω (l - 2) (l + 2)
    {x | ∀ i, |x i - latticePt (l - 5) u i| < 2 / 3 * (3 : ℝ) ^ (l - 2)} δcnt
    (Prelim.regularityThreshold ∅ (l - 2) h ε₀)

/-- (B3): `𝒳_K ≤ |log γ| / (8 C_X)` for every `K ∈ 𝒦^far_{Q,J}`. -/
noncomputable def LowBottomThree (M : ABKModel d) (ω : ℤ → ShellField d)
    (ε₀ δcnt h CX : ℝ) (l : ℤ) (zQ uJ : Fin d → ℤ) : Prop :=
  ∀ u ∈ lowFarIndex l zQ uJ,
    lowCount M ω ε₀ δcnt h l u ≤ ENNReal.ofReal (|Real.log M.gamma| / (8 * CX))

/-- The cell `Q` of scale `l` and index `zQ` is *good* (`05-lower.tex:20`): the top conditions
(T1), (T2) hold and the bottom conditions (B1) with `(3/4) c_win`, (B2), (B3) hold for some cell
`J ∈ 𝒞_{l-5}(Q)`. -/
noncomputable def LowGoodCell (M : ABKModel d) (ω : ℤ → ShellField d) (e' : Vec d) (p : ℝ)
    (n : ℤ) (cw Cδ K2 ε₂ ε₀ δcnt h CX : ℝ) (b : ℕ) (m l : ℤ) (hnl : n ≤ l)
    (zQ : Fin d → ℤ) : Prop :=
  LowTopErrors M ω ε₂ b l zQ ∧ LowTopSkew M ω m l zQ ∧
    ∃ uJ : Fin d → ℤ, latticePt (l - 5) uJ ∈ cube (latticePt l zQ) l ∧
      LowBottomOne M ω e' p n (3 / 4 * cw) l hnl zQ uJ ∧
      LowBottomTwo M ω e' p n Cδ K2 l hnl zQ uJ ∧
      LowBottomThree M ω ε₀ δcnt h CX l zQ uJ

end QuenchedIntermittency
