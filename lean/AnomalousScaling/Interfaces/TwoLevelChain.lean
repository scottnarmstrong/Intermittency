module

public import AnomalousScaling.Interfaces.ChainDefs
public import AnomalousScaling.TwoLevel.ChainA.Boxes
public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.pairIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Size
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Algsuperdiff.Section4.Support.AffineExcess

/-!
# Statements of the lemmas of §9 on chains

Intermediate statements of AZ §9 (`sections/09-two-levels.tex`), written as propositions which can
be used as hypotheses: Lemma `l.two.window` (242–270) and Lemma `l.two.descent` (322–358, statement
part).

Conventions. A domain `(Ξ, m_Ξ)` is the cube `Ξ = cube zΞ mΞ` (`□_m` with `zΞ = 0`, or `W_z`
with `zΞ = 3^n z`); the statement is made for every cube with `zΞ ∈ 3^{c'-2} ℤ^d`,.
`u = u_Ξ[e] = F(Ξ, e, 0; a_{mΞ})` is any `H¹(Ξ)` solution of `-∇·a_{mΞ}∇u = 0` with
`u - ℓ_e ∈ H¹₀(Ξ)`; `f = u - ℓ_e`. `Ξ_l(x) = cube x l ∩ Ξ`; `M(Q; ·) = cubeOscillation`,
`E(·, Q) = affineExcessScaled`, `∇ℓ(·, Q) = affineSlope`,
`M̄_l(·; U) = averagedOscillation zΞ mΞ l · U` (computed in `Ξ`), `δ_l = sizeDelta`,
`σ̄ = sigmaBar M`. The norm bounds are asserted at the orders `q ∈ [1, Q p]` for any fixed `Q ≥ 1`
(AZ uses `Q = 2^6 M_*`, 09:220), with constants depending on `Q`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling.Root AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.Interfaces

/-- The statement of `l.two.window` (AZ Lemma 9.5 (a), (b), `09:251-262`).

In the range, for every domain cube `Ξ = cube zΞ mΞ`, root scale `c ≤ c' < mΞ` with
`zΞ ∈ 3^{c'-2} ℤ^d`, `n + 2 ≤ c` and `mΞ - c ≤ N_* h`, there are variables `χ_Ξ`, `Y^♮(x)`,
`Y^ϑ_l(x)` (`x ∈ 𝒞' = 3^{c'-2}ℤ^d ∩ Ξ`, `c' ≤ l ≤ mΞ`) and `Y^♮`, admissible at the scale `c'`,
with `𝔫_q(χ_Ξ), 𝔫_q(Y^ϑ_l(x)) ≤ C√(pγ)`, `𝔫_q(Y^♮(x)) ≤ C(1 + mΞ - c')√(pγ)`,
`𝔫_q(Y^♮) ≤ C h √(γ(p+h))`, such that for every unit `e`, (a) and (b) hold. -/
@[expose] def twoWindowABStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar κ : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {ε₀ δcnt CX : ℝ}, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
  ∀ (Nstar : ℕ) {s₀ cT : ℝ}, 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) → cT ∈ Set.Ioc 0 1 →
  ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    2 ^ 12 * N ≤ D →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Ct Q : ℝ}, Cfr ≤ Ct → 1 ≤ Q →
  ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
  ∀ c₁ ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c₁ γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ (n c c' mΞ : ℤ) (zΞ : Vec d), n + 2 ≤ c → c ≤ c' → c' < mΞ → mΞ - c ≤ (Nstar : ℤ) * h →
    (∃ j : Fin d → ℤ, zΞ = latticePt (c' - 2) j) →
    let Ξ := cube zΞ mΞ
    let rs := rStar cT cstar γ h
    let adm := fun (Y : (ℤ → ShellField d) → ℝ≥0∞) (b : ℝ) ↦
      IsAdmissibleAtScale M CX δcnt ε₀ h Nstar s₀ rs Ct p D c' Y (orderBound Q p b)
    ∃ (χ : (ℤ → ShellField d) → ℝ≥0∞) (Ynat : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞)
      (Yth : ℤ → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞)
      (Ynat' : (ℤ → ShellField d) → ℝ≥0∞),
      adm χ (C * Real.sqrt (p * γ)) ∧
      (∀ j, latticePt (c' - 2) j ∈ Ξ →
        adm (Ynat j) (C * (1 + (mΞ - c' : ℝ)) * Real.sqrt (p * γ)) ∧
        ∀ l ∈ Set.Icc c' mΞ, adm (Yth l j) (C * Real.sqrt (p * γ))) ∧
      adm Ynat' (C * h * Real.sqrt (γ * (p + h))) ∧
      ∀ (ω : ℤ → ShellField d) (e : Vec d), vecNorm e = 1 →
      ∀ u : H1Function Ξ, IsDivFormWeakSolutionOn (coeffField M.nu mΞ ω) Ξ u 0 →
      (∃ w : H10Function Ξ, w.toH1Function.toFun =ᵐ[volume.restrict Ξ]
        fun y ↦ u.toFun y - vecDot e y) →
      let f := fun y ↦ u.toFun y - vecDot e y
      -- (a)
      ENNReal.ofReal ((3 : ℝ) ^ (-mΞ) * normalizedL2On Ξ f) ≤ χ ω ∧
      -- (b), at the points of `𝒞'`
      (∀ j, latticePt (c' - 2) j ∈ Ξ → ∀ l ∈ Set.Icc c' mΞ,
        let U := cube (latticePt (c' - 2) j) l ∩ Ξ
        ∀ (hU : IsBox U l) (hf : MemLp f 2 (volume.restrict U)),
          ENNReal.ofReal (cubeOscillation U l f +
              vecNorm (affineSlope U hU.affineDomain (hf.toLp f))) ≤ Ynat j ω ∧
          ENNReal.ofReal (affineExcessScaled l U f) ≤ Yth l j ω) ∧
      -- (b), the boxes
      (∀ (B : Set (Vec d)) (i : ℤ), IsBox B i → B ⊆ Ξ → c' - 1 ≤ i →
        ENNReal.ofReal (cubeOscillation B i f) ≤ Ynat' ω) ∧
      (∀ (U : Set (Vec d)) (i : ℤ), IsBox U i → U ⊆ Ξ → ∀ l, c' - 1 ≤ l →
        ENNReal.ofReal (averagedOscillation zΞ mΞ l f U) ≤ Ynat' ω ∧
        ENNReal.ofReal (averagedOscillation zΞ mΞ l u.toFun U) ≤ 1 + Ynat' ω)

/-- The statement of `l.two.window` (AZ Lemma 9.5 (a)–(d), `09:251-270`).

As `twoWindowABStmt`, with in addition a variable `Y⁰`, admissible at the scale `c'` with
`𝔫_q(Y⁰) ≤ C`, such that (c) `σ̄_c^{-1/2} √ν ‖∇u‖_{L̲²(Ξ_l(x))} ≤ Y⁰` for `x ∈ 𝒞'`,
`c' < l ≤ mΞ + 1`; (d) `∑_{l ≤ i} 3^{-3(i-l)/2} M̄_l(u; Ξ_j(x))² ≤ (Y⁰)²` for `x ∈ 𝒞'` and
`c' < i ≤ j ≤ mΞ + 1`; and `1 + Y^♮ ≤ Y⁰`. The variables of (a), (b) are those of the same
existential, so that (c), (d) refer to them. -/
@[expose] def twoWindowStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar κ : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {ε₀ δcnt CX : ℝ}, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
  ∀ (Nstar : ℕ) {s₀ cT : ℝ}, 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) → cT ∈ Set.Ioc 0 1 →
  ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    2 ^ 12 * N ≤ D →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Ct Q : ℝ}, Cfr ≤ Ct → 1 ≤ Q →
  ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
  ∀ c₁ ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c₁ γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ (n c c' mΞ : ℤ) (zΞ : Vec d), n + 2 ≤ c → c ≤ c' → c' < mΞ → mΞ - c ≤ (Nstar : ℤ) * h →
    (∃ j : Fin d → ℤ, zΞ = latticePt (c' - 2) j) →
    let Ξ := cube zΞ mΞ
    let rs := rStar cT cstar γ h
    let adm := fun (Y : (ℤ → ShellField d) → ℝ≥0∞) (b : ℝ) ↦
      IsAdmissibleAtScale M CX δcnt ε₀ h Nstar s₀ rs Ct p D c' Y (orderBound Q p b)
    ∃ (χ : (ℤ → ShellField d) → ℝ≥0∞) (Ynat : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞)
      (Yth : ℤ → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞)
      (Ynat' Y0 : (ℤ → ShellField d) → ℝ≥0∞),
      adm χ (C * Real.sqrt (p * γ)) ∧
      (∀ j, latticePt (c' - 2) j ∈ Ξ →
        adm (Ynat j) (C * (1 + (mΞ - c' : ℝ)) * Real.sqrt (p * γ)) ∧
        ∀ l ∈ Set.Icc c' mΞ, adm (Yth l j) (C * Real.sqrt (p * γ))) ∧
      adm Ynat' (C * h * Real.sqrt (γ * (p + h))) ∧ adm Y0 C ∧
      (∀ ω, 1 + Ynat' ω ≤ Y0 ω) ∧
      ∀ (ω : ℤ → ShellField d) (e : Vec d), vecNorm e = 1 →
      ∀ u : H1Function Ξ, IsDivFormWeakSolutionOn (coeffField M.nu mΞ ω) Ξ u 0 →
      (∃ w : H10Function Ξ, w.toH1Function.toFun =ᵐ[volume.restrict Ξ]
        fun y ↦ u.toFun y - vecDot e y) →
      let f := fun y ↦ u.toFun y - vecDot e y
      -- (a)
      ENNReal.ofReal ((3 : ℝ) ^ (-mΞ) * normalizedL2On Ξ f) ≤ χ ω ∧
      -- (b), at the points of `𝒞'`
      (∀ j, latticePt (c' - 2) j ∈ Ξ → ∀ l ∈ Set.Icc c' mΞ,
        let U := cube (latticePt (c' - 2) j) l ∩ Ξ
        ∀ (hU : IsBox U l) (hf : MemLp f 2 (volume.restrict U)),
          ENNReal.ofReal (cubeOscillation U l f +
              vecNorm (affineSlope U hU.affineDomain (hf.toLp f))) ≤ Ynat j ω ∧
          ENNReal.ofReal (affineExcessScaled l U f) ≤ Yth l j ω) ∧
      -- (b), the boxes
      (∀ (B : Set (Vec d)) (i : ℤ), IsBox B i → B ⊆ Ξ → c' - 1 ≤ i →
        ENNReal.ofReal (cubeOscillation B i f) ≤ Ynat' ω) ∧
      (∀ (U : Set (Vec d)) (i : ℤ), IsBox U i → U ⊆ Ξ → ∀ l, c' - 1 ≤ l →
        ENNReal.ofReal (averagedOscillation zΞ mΞ l f U) ≤ Ynat' ω ∧
        ENNReal.ofReal (averagedOscillation zΞ mΞ l u.toFun U) ≤ 1 + Ynat' ω) ∧
      -- (c)
      (∀ j, latticePt (c' - 2) j ∈ Ξ → ∀ l, c' < l → l ≤ mΞ + 1 →
        ENNReal.ofReal ((sigmaBar M c) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu *
          normalizedL2On (cube (latticePt (c' - 2) j) l ∩ Ξ) fun y ↦ vecNorm (u.grad y)) ≤
          Y0 ω) ∧
      -- (d)
      (∀ j, latticePt (c' - 2) j ∈ Ξ → ∀ i k : ℤ, c' < i → i ≤ k → k ≤ mΞ + 1 →
        ∑' l : {l : ℤ // l ≤ i}, ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ)) *
          averagedOscillation zΞ mΞ l u.toFun (cube (latticePt (c' - 2) j) k ∩ Ξ) ^ 2) ≤
          Y0 ω ^ 2)

/-- The statement of `l.two.descent` (AZ Lemma 9.6, `09:322-327`).

In the range, for every configuration (scales `IsTwoScales n h J₀ N_* h₃ L' L m`, root scale
`c = L' - h₃`, pair `(z, z') ∈ pairIndex`, child `W_z = cube (3^n z) L`, grandchild
`W' = cube (3^n z') L'`, `V_l = cube (3^n z') l`) there are `Y^♭, Y^♯ ≥ 0`, admissible at the
scales `c` and `L'`, with `𝔫_q(Y^♭) ≤ C` and `𝔫_q(Y^♯) ≤ C√(pγ)`, such that: for every
`f ∈ H¹(W_z)`, `g₀` and `𝔡 ≥ M(W_z; f)` with `-∇·a_L∇f = ∇·g₀` in `W_z` and
`δ_l(Q; g₀) ≤ 𝔡 3^{-(7/8-γ)(L-l)}` for every cube `Q ⊆ W_z` of scale `l ≤ L`,
`max_{L' ≤ l ≤ L-3} (M(V_l; f) + σ̄_c^{-1/2} √ν ‖∇f‖_{L̲²(V_l)}) ≤ Y^♭ 𝔡` and
`E(f, W') ≤ (C√γ + Y^♯) 𝔡`. -/
@[expose] def twoDescentStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar κ : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {ε₀ δcnt CX : ℝ}, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
  ∀ (J0 Nstar : ℕ) {s₀ cT : ℝ}, 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) → cT ∈ Set.Ioc 0 1 →
  ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    2 ^ 12 * N ≤ D →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Ct Q : ℝ}, Cfr ≤ Ct → 1 ≤ Q →
  ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
  ∀ c₁ ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c₁ γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
  ∀ (n L' L m : ℤ) (h3 : ℕ), IsTwoScales n h J0 Nstar h3 L' L m →
  ∀ i ∈ pairIndex d n L' L m,
    let c := L' - h3
    let Wz := cube (latticePt n i.1) L
    let Vl := fun l : ℤ ↦ cube (latticePt n i.2) l
    let rs := rStar cT cstar γ h
    let adm := fun (Y : (ℤ → ShellField d) → ℝ≥0∞) (b : ℝ) ↦
      IsAdmissibleAtScale M CX δcnt ε₀ h Nstar s₀ rs Ct p D c Y (orderBound Q p b) ∧
        IsAdmissibleAtScale M CX δcnt ε₀ h Nstar s₀ rs Ct p D L' Y (orderBound Q p b)
    ∃ Yflat Ysharp : (ℤ → ShellField d) → ℝ≥0∞,
      adm Yflat C ∧ adm Ysharp (C * Real.sqrt (p * γ)) ∧
      ∀ (ω : ℤ → ShellField d) (f : H1Function Wz) (g₀ : Vec d → Vec d) (𝔡 : ℝ),
        cubeOscillation Wz L f.toFun ≤ 𝔡 →
        IsDivFormWeakSolutionOn (coeffField M.nu L ω) Wz f g₀ →
        (∀ (x : Vec d) (l : ℤ), cube x l ⊆ Wz → l ≤ L →
          sizeDelta (sigmaBar M) l (cube x l) g₀ ≤
            ENNReal.ofReal (𝔡 * (3 : ℝ) ^ (-((7 / 8 - γ) * ((L - l : ℤ) : ℝ))))) →
        (∀ l ∈ Set.Icc L' (L - 3),
          ENNReal.ofReal (cubeOscillation (Vl l) l f.toFun +
              (sigmaBar M c) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu *
                normalizedL2On (Vl l) fun y ↦ vecNorm (f.grad y)) ≤
            Yflat ω * ENNReal.ofReal 𝔡) ∧
        ENNReal.ofReal (affineExcessScaled L' (Vl L') f.toFun) ≤
          (ENNReal.ofReal (C * Real.sqrt γ) + Ysharp ω) * ENNReal.ofReal 𝔡

end AnomalousScaling.Interfaces
