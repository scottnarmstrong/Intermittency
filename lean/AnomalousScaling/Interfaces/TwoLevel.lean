module

public import AnomalousScaling.Prelim.RegAB.Triple
public import AnomalousScaling.TwoLevel.Defs.Admissible
public import AnomalousScaling.TwoLevel.Defs.Solutions
public import AnomalousScaling.TwoLevel.Defs.LinearSlope
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Common.SubGaussian.Cond.Hoeffding
public import AnomalousScaling.Ext.Second.OrderRange
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Frozen.Defs.remainderV
public import AnomalousScaling.Frozen.Defs.remainderW
public import AnomalousScaling.Frozen.Defs.laggedFactor
public import Algsuperdiff.Section4.Support.Dirichlet

/-!
# The statements of the comparison on two levels (Theorem t.two.level, Lemma l.two.remainders)

AZ `sections/09-two-levels.tex:59-80` (Theorem t.two.level (a), (b), (c)) and `:81-91` (Lemma l.two.remainders), as
propositions which can be used as hypotheses.

**Objects.** The configuration of Definition d.two.level is `hs : IsTwoScales n h J₀ N_* h₃ L' L m`,
the pair `i = (z, z')` and the root window `V = configWindow hs i v hv`; its functions are those of
`AnomalousScaling.TwoLevel` (`twoU`, `twoV`, `twoW`, `twoG`, `twoW'`, `twoG'`), `Σ = coarseSlope`,
`Σ^lin = twoLinearSlope`, `𝐟_{l,l'} = bandForcing`; admissibility is that of
`AnomalousScaling.TwoLevel.IsAdmissibleAtRoot`/`IsAdmissibleAtV`/`IsAdmissibleForConfig`, with rate bound `a_*`
and the asserted norm bounds at the orders `q ∈ [q_* p, M_* p]` (`B q = ⊤` elsewhere), one
expansion for all these orders. Weak equations are stated as in `AnomalousScaling.LocalStability`: an
`H¹` function equal a.e. to the given representative solves `IsDivFormWeakSolutionOn`.
`L̲²` norms of gradients are taken in `ℝ≥0∞`.

**Constants.** After the data, in the order of Appendix A: (Q1) `C_hom ≥ C_hom₀ ≥ 8`
(the convention of `l_root_moments`; only (b), through `c_H`), `C_δ ≥ 1` (only (a), (c)), `c_T ∈ (0, 1]`, `ε₀`, `δ_cnt`, `C_X`; (Q2) `J₀`,
`N_*`, `a_*`, `s_f ∈ (0, (128 N_*)⁻¹]`, `s₀ ∈ (0, min (1/32) (s_f/8))`; (Q3)–(Q4) `E_* ≥ E₀`, `N`,
`D ≥ 2¹² N`, `q_* = 16 (D + 3)`, `M_* = 2¹⁴ N q_*`; (Q5) `C_𝔱 ≥ C_𝔱₀`; then `C`, `c₀`, `c`,
`γ₀(c)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling.Root AnomalousScaling.TwoLevel
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Interfaces

/-- The constants and order range in which the configuration estimates hold. -/
@[expose] def twoLevelInRange (a κ : ℝ) (claim : (C γ p : ℝ) → Prop) : Prop :=
  ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
  ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ γ p : ℝ, (γ, p) ∈ Second.orderRange a κ c γ₀ →
  claim C γ p

/-- The shared quantification of Theorem 9.2 after its part-specific constants. -/
@[expose] def twoLevelForConstants (a : ℝ) (d : ℕ) [NeZero d] (cstar κ : ℝ)
    (claim : (ε₀ δcnt CX : ℝ) → (J0 Nstar aStar D : ℕ) → (s₀ Ct C γ p : ℝ) →
      ABKModel d → (h : ℕ) → (rs qs : ℝ) → (N : ℕ) → Prop) : Prop :=
  ∀ cT ∈ Set.Ioc (0 : ℝ) 1,
  ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
    AnomalousScaling.Prelim.IsRegularityTriple d cstar ε₀ δcnt CX →
  -- (Q2)
  ∀ (J0 Nstar aStar : ℕ) (sf s₀ : ℝ), 32 ≤ aStar → 0 < sf → sf ≤ (128 * (Nstar : ℝ))⁻¹ → 0 < s₀ →
    s₀ < min (1 / 32) (sf / 8) →
  -- (Q3), (Q4)
  ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    2 ^ 12 * N ≤ D →
  -- (Q5)
  ∃ Ct₀ : ℝ, 1 ≤ Ct₀ ∧ ∀ Ct : ℝ, Ct₀ ≤ Ct →
  twoLevelInRange a κ fun C γ p ↦
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    let h := (blockLength κ M.gamma).toNat
    let rs := rStar cT cstar M.gamma h
    let qs : ℝ := 16 * ((D : ℝ) + 3)
    claim ε₀ δcnt CX J0 Nstar aStar D s₀ Ct C γ p M h rs qs N

/-- The statement of `t.two.level`(a) (`09:63-67`): there are `Y₁`, `𝔇`
admissible for the configuration and `Y₀`, `Y_osc` admissible at `V`, with `𝔫_q(Y₀) ≤ C` and
`𝔫_q(Y₁), 𝔫_q(𝔇), 𝔫_q(Y_osc) ≤ C √(pγ)`, such that for all `ξ`: `𝒩_{W_z}(w[ξ]; g[ξ]) ≤ Y₁|ξ|`,
`δ_l(Q; g[ξ]) ≤ 𝔇|ξ| 3^{-(7/8-γ)(L-l)}` for every cube `Q ⊆ W_z` of scale `l ≤ L`,
`M(z' + □_l; u[ξ] - ℓ_ξ) ≤ h Y_osc |ξ|` for `c < l < m`, and
`σ̄_c^{-1/2} √ν ‖∇u[ξ]‖_{L̲²(U)} ≤ Y₀|ξ|` for `U = □_m` and `U = z' + □_l`, `c < l < m`. There is
`𝔇' ≥ 0`, admissible at the root `(W', L)` with `𝔫_q(𝔇') ≤ C √(qγ)`, such that if
`-∇·a_L∇f = ∇·g₀` in `W_z` and `δ_l(Q; g₀) ≤ 𝔡 3^{-(7/8-γ)(L-l)}` for every cube `Q ⊆ W_z` of
scale `l ≤ L`, then `δ_l(Q; 𝐟_{L,L'}(f - (f)_{W'})) ≤ 𝔇'(M(z' + □_{L'+1}; f) + 𝔡) 3^{-(7/8-γ)(L'-l)}`
for every cube `Q ⊆ W'` of scale `l ≤ L'`. 
Rate: `Y₁`, `𝔇` and `𝔇'` are admissible with rate bound 16, i.e. rate at most one (their 16th powers have rate ≤ 16):
AZ's construction gives rate one (the count factor, 09:458, 09:480) and the proof of (c) uses it (09:590), although
the printed (a) says only "admissible" (rate ≤ 2 at a_* = 32).
Constants: ε₀, δ_cnt,
C_X are the constants of Lemma l.pre.regularity (07:49), i.e. `IsRegularityTriple`. -/
@[expose] def TwoLevelAFrom (a : ℝ) : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
  -- (Q1); `C_hom` does not enter (a)
  ∀ Cδ : ℝ, 1 ≤ Cδ → twoLevelForConstants a d cstar κ fun ε₀ δcnt CX J0 Nstar aStar D s₀ Ct C γ p M h rs qs N ↦
    let Ms : ℝ := 2 ^ 14 * N * qs
    let inOrders := fun q : ℝ≥0∞ ↦ ENNReal.ofReal (qs * p) ≤ q ∧ q ≤ ENNReal.ofReal (Ms * p)
    let B := fun (b : ℝ) (q : ℝ≥0∞) ↦ if inOrders q then ENNReal.ofReal b else ⊤
  ∀ (n : ℤ) (h3 : ℕ) (L' L m : ℤ) (hs : IsTwoScales n h J0 Nstar h3 L' L m)
    (i : pairIndex d n L' L m) (v : Fin d → ℤ)
    (hv : v - i.1.2 ∈ subcubeIndex d n (L' - h3 - 2) (L' - 2)),
    let cr := L' - h3
    let Wz := cube (latticePt n i.1.1) L
    let W' := cube (latticePt n i.1.2) L'
    let Um := cube (latticePt n (0 : Fin d → ℤ)) m
    let avgL2 := fun (U : Set (Vec d)) (G : Vec d → Vec d) ↦
      ((volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (vecNorm (G x) ^ 2)) ^ (1 / 2 : ℝ)
    let decay := fun (top l : ℤ) ↦ ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - γ) * ((top - l : ℤ) : ℝ))))
    (∃ Y₁ 𝔇 Y₀ Yosc : (ℤ → ShellField d) → ℝ≥0∞,
      IsAdmissibleForConfig M CX δcnt ε₀ s₀ rs Ct p D 16 hs i v hv Y₁
        (B (C * Real.sqrt (p * γ))) ∧
      IsAdmissibleForConfig M CX δcnt ε₀ s₀ rs Ct p D 16 hs i v hv 𝔇
        (B (C * Real.sqrt (p * γ))) ∧
      IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D aStar hs i v hv Y₀ (B C) ∧
      IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D aStar hs i v hv Yosc
        (B (C * Real.sqrt (p * γ))) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
        let gradU := solutionGrad Um (cube_isDomain _ m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain _ m).2.1) ξ 0
        normalizedSize (sigmaBar M) Cδ L Wz (twoW M hs.order i ω ξ) (twoG M n L m i.1.1 ω ξ) ≤
            Y₁ ω * ENNReal.ofReal (vecNorm ξ) ∧
          (∀ (x : Vec d) (l : ℤ), l ≤ L → cube x l ⊆ Wz →
            sizeDelta (sigmaBar M) l (cube x l) (twoG M n L m i.1.1 ω ξ) ≤
              𝔇 ω * ENNReal.ofReal (vecNorm ξ) * decay L l) ∧
          (∀ l : ℤ, cr < l → l < m →
            ENNReal.ofReal (cubeOscillation (cube (latticePt n i.1.2) l) l
                fun x ↦ twoU M n m ω ξ x - vecDot ξ x) ≤
              (h : ℝ≥0∞) * Yosc ω * ENNReal.ofReal (vecNorm ξ)) ∧
          ENNReal.ofReal ((sigmaBar M cr) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu) * avgL2 Um gradU ≤
            Y₀ ω * ENNReal.ofReal (vecNorm ξ) ∧
          ∀ l : ℤ, cr < l → l < m →
            ENNReal.ofReal ((sigmaBar M cr) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu) *
                avgL2 (cube (latticePt n i.1.2) l) gradU ≤
              Y₀ ω * ENNReal.ofReal (vecNorm ξ)) ∧
    ∃ 𝔇' : (ℤ → ShellField d) → ℝ≥0∞,
      (∀ (Wr : Window d) (T : Finset ℤ), (Wr.rot : Mat d) = 1 → Wr.centre = latticePt n i.1.2 →
        Wr.scale = L' → IsRoot h Nstar Wr L T →
        IsAdmissibleAtRoot M CX δcnt ε₀ h T Wr L s₀ rs Ct p D 16 𝔇'
          fun q ↦ if inOrders q then ENNReal.ofReal (C * Real.sqrt (q.toReal * γ)) else ⊤) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (f : H1Function Wz) (g₀ : Vec d → Vec d) (𝔡 : ℝ≥0∞),
        MemVectorL2 Wz g₀ → IsDivFormWeakSolutionOn (coeffField M.nu L ω) Wz f g₀ →
        (∀ (x : Vec d) (l : ℤ), l ≤ L → cube x l ⊆ Wz →
          sizeDelta (sigmaBar M) l (cube x l) g₀ ≤ 𝔡 * decay L l) →
        ∀ (x : Vec d) (l : ℤ), l ≤ L' → cube x l ⊆ W' →
          sizeDelta (sigmaBar M) l (cube x l)
              (fun y ↦ (f y - volumeAverage W' f) • bandForcing ω L L' y) ≤
            𝔇' ω * (ENNReal.ofReal (cubeOscillation (cube (latticePt n i.1.2) (L' + 1)) (L' + 1)
              f) + 𝔡) * decay L' l

/-- The order-two case of `TwoLevelAFrom`. -/
@[expose] def TwoLevelAStmt : Prop := TwoLevelAFrom 2

/-- The statement of `t.two.level`(b) (`09:68-75`): `Σ = Σ^lin + Σ^rem`, where
`Σ^lin = ∑_{c<k≤m} Θ_k + ∑_{c<k≤L<k'≤m} B_{k,k'}` (almost surely), `Θ_k` is an integrable function of `j_k` with
`E Θ_k = 0`, `B_{k,k'}` an integrable function of `(j_k, j_{k'})` with `E[B_{k,k'} | j_{k'}] = 0`, and
`‖|Σ^lin|‖_{L^{q'}} ≤ C √(q'γ)` for `q' ≥ 1`, `q'γh⁴ ≤ 1`. Moreover `|Σ^rem ξ| ≤ |ξ|(∑_{(G,Y) ∈ 𝒜} G Y + Y₂)`, where
`𝒜` is a family of at most `C(1 + m - c)²` pairs of nonnegative variables, `G` is `𝓕_{(c,m]}`-measurable with
`‖G‖_{L^{q'}} ≤ C √(q'γ)` for every `q' ≥ 1`, `Y` is admissible at `V`,
`∑_{(G,Y) ∈ 𝒜} 𝔫_q(Y) ≤ C √(pγ) h^C γ^{-1/64}`, and `Y₂` is admissible at `V` with
`𝔫_q(Y₂) ≤ C √(pγ) [(1 + L - c) 3^{-c_H(L-c)} + h √γ] + C pγ`, `c_H = (2 C_hom log 3)⁻¹`. Constants: ε₀, δ_cnt,
C_X are the constants of Lemma l.pre.regularity (07:49), i.e. `IsRegularityTriple`. -/
@[expose] def TwoLevelBFrom (a : ℝ) : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
  -- (Q1)
  ∃ Chom₀ : ℝ, 8 ≤ Chom₀ ∧ ∀ Chom : ℝ, Chom₀ ≤ Chom →
  twoLevelForConstants a d cstar κ fun ε₀ δcnt CX J0 Nstar aStar D s₀ Ct C γ p M h rs qs N ↦
    let Ms : ℝ := 2 ^ 14 * N * qs
    let inOrders := fun q : ℝ≥0∞ ↦ ENNReal.ofReal (qs * p) ≤ q ∧ q ≤ ENNReal.ofReal (Ms * p)
    let B := fun (b : ℝ≥0∞) (q : ℝ≥0∞) ↦ if inOrders q then b else ⊤
    let cH := (2 * Chom * Real.log 3)⁻¹
  ∀ (n : ℤ) (h3 : ℕ) (L' L m : ℤ) (hs : IsTwoScales n h J0 Nstar h3 L' L m)
    (i : pairIndex d n L' L m) (v : Fin d → ℤ)
    (hv : v - i.1.2 ∈ subcubeIndex d n (L' - h3 - 2) (L' - 2)),
    let cr := L' - h3
    let Slin := fun ω ↦ twoLinearSlope M hs.order cr i ω
    (∃ (Θ : ℤ → ShellField d → Mat d) (Bm : ℤ → ℤ → ShellField d → ShellField d → Mat d),
      (∀ k, Integrable (fun ω : ℤ → ShellField d ↦ Θ k (ω k)) M.P.toMeasure ∧
        ∫ ω, Θ k (ω k) ∂M.P.toMeasure = 0) ∧
      (∀ k k', Integrable (fun ω : ℤ → ShellField d ↦ Bm k k' (ω k) (ω k')) M.P.toMeasure ∧
        AnomalousScaling.SubGaussian.CondCentred (mΩ := MeasurableSpace.pi)
          (fun ω : ℤ → ShellField d ↦ Bm k k' (ω k) (ω k'))
          (MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k') inferInstance)
          M.P.toMeasure) ∧
      ∀ᵐ ω ∂M.P.toMeasure, Slin ω =
        (∑ k ∈ Finset.Ioc cr m, Θ k (ω k)) +
          ∑ k ∈ Finset.Ioc cr L, ∑ k' ∈ Finset.Ioc L m, Bm k k' (ω k) (ω k')) ∧
    (∀ q' : ℝ, 1 ≤ q' → q' * γ * (h : ℝ) ^ 4 ≤ 1 →
      eLpNorm (fun ω ↦ matrixOperatorNorm (Slin ω)) (ENNReal.ofReal q') M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt (q' * γ))) ∧
    ∃ (K : ℕ) (G Y : Fin K → (ℤ → ShellField d) → ℝ≥0∞) (bnd : Fin K → ℝ≥0∞)
      (Y₂ : (ℤ → ShellField d) → ℝ≥0∞),
      (K : ℝ) ≤ C * (1 + ((m - cr : ℤ) : ℝ)) ^ 2 ∧
      (∀ a, Measurable[sigmaIoc M cr m] (G a) ∧
        ∀ q' : ℝ, 1 ≤ q' →
          eLpNorm (G a) (ENNReal.ofReal q') (completedLaw M) ≤
            ENNReal.ofReal (C * Real.sqrt (q' * γ))) ∧
      (∀ a, IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D aStar hs i v hv (Y a) (B (bnd a))) ∧
      ∑ a, bnd a ≤ ENNReal.ofReal (C * Real.sqrt (p * γ) * (h : ℝ) ^ C * γ ^ (-(1 / 64 : ℝ))) ∧
      IsAdmissibleAtV M CX δcnt ε₀ s₀ rs Ct p D aStar hs i v hv Y₂
        (B (ENNReal.ofReal (C * Real.sqrt (p * γ) *
            ((1 + ((L - cr : ℤ) : ℝ)) * (3 : ℝ) ^ (-(cH * ((L - cr : ℤ) : ℝ))) +
              h * Real.sqrt γ) + C * p * γ))) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
        ENNReal.ofReal (vecNorm (matVecMul (coarseSlope M hs.order i ω - Slin ω) ξ)) ≤
          ENNReal.ofReal (vecNorm ξ) * ((∑ a, G a ω * Y a ω) + Y₂ ω)

/-- The order-two case of `TwoLevelBFrom`. -/
@[expose] def TwoLevelBStmt : Prop := TwoLevelBFrom 2

/-- The statement of `t.two.level`(c) (`09:76-79`): `-∇·a_L∇w[ξ] = ∇·g[ξ]` in `W_z`, `-∇·a_{L'}∇w'[ξ] = ∇·g'[ξ]` in
`W'`, and there is `Y'`, admissible at the root `(W', L)` whatever its marked scales, with
`𝔫_{q_* p}(Y') + 𝔫_{2q_* p}(Y') ≤ C pγ` and `𝒩_{W'}(w'[ξ]; g'[ξ]) ≤ Y'|ξ|`; in particular
`𝔫_{q_* p}(XY') ≤ C pγ ‖X‖_{L^{2q_* p}}` for every `𝓕_{(L',∞)}`-measurable `X ≥ 0`.
Constants: ε₀, δ_cnt,
C_X are the constants of Lemma l.pre.regularity (07:49), i.e. `IsRegularityTriple`. -/
@[expose] def TwoLevelCFrom (a : ℝ) : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
  -- (Q1)
  ∀ Cδ : ℝ, 1 ≤ Cδ → twoLevelForConstants a d cstar κ fun ε₀ δcnt CX J0 Nstar aStar D s₀ Ct C γ p M h rs qs _ ↦
  ∀ (n : ℤ) (h3 : ℕ) (L' L m : ℤ) (hs : IsTwoScales n h J0 Nstar h3 L' L m)
    (i : pairIndex d n L' L m),
    let Wz := cube (latticePt n i.1.1) L
    let W' := cube (latticePt n i.1.2) L'
    (∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
      MemVectorL2 Wz (twoG M n L m i.1.1 ω ξ) ∧ MemVectorL2 W' (twoG' M hs.order i ω ξ) ∧
      (∃ F : H1Function Wz, F.toFun =ᵐ[volume.restrict Wz] twoW M hs.order i ω ξ ∧
        IsDivFormWeakSolutionOn (coeffField M.nu L ω) Wz F (twoG M n L m i.1.1 ω ξ)) ∧
      ∃ F : H1Function W', F.toFun =ᵐ[volume.restrict W'] twoW' M hs.order i ω ξ ∧
        IsDivFormWeakSolutionOn (coeffField M.nu L' ω) W' F (twoG' M hs.order i ω ξ)) ∧
    ∃ Y' : (ℤ → ShellField d) → ℝ≥0∞,
      (∀ (Wr : Window d) (T : Finset ℤ), (Wr.rot : Mat d) = 1 → Wr.centre = latticePt n i.1.2 →
        Wr.scale = L' → IsRoot h Nstar Wr L T →
        (∃ b₁ b₂ : ℝ≥0∞, b₁ + b₂ ≤ ENNReal.ofReal (C * p * γ) ∧
          IsAdmissibleAtRoot M CX δcnt ε₀ h T Wr L s₀ rs Ct p D aStar Y'
            fun q ↦ if q = ENNReal.ofReal (qs * p) then b₁
              else if q = ENNReal.ofReal (2 * qs * p) then b₂ else ⊤) ∧
        ∀ X : (ℤ → ShellField d) → ℝ≥0∞, Measurable[sigmaGT M L'] X →
          IsAdmissibleAtRoot M CX δcnt ε₀ h T Wr L s₀ rs Ct p D aStar (fun ω ↦ X ω * Y' ω)
            fun q ↦ if q = ENNReal.ofReal (qs * p) then
                ENNReal.ofReal (C * p * γ) *
                  eLpNorm X (ENNReal.ofReal (2 * qs * p)) (completedLaw M)
              else ⊤) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
        normalizedSize (sigmaBar M) Cδ L' W' (twoW' M hs.order i ω ξ) (twoG' M hs.order i ω ξ) ≤
          Y' ω * ENNReal.ofReal (vecNorm ξ)

/-- The order-two case of `TwoLevelCFrom`. -/
@[expose] def TwoLevelCStmt : Prop := TwoLevelCFrom 2

/-- The statement of `l.two.remainders` (`09:83-89`): with `v'[ξ] = v_z[ξ] - F(W'_i, P_i ξ, 0; a_{L'})` and
`w'[ξ] = w_z[ξ] - F(W'_i, Σ_i ξ, 0; a_{L'})` in `W'_i`, `R^v_{i,y} ξ = (∇v'[ξ])_{y+□_n}` and
`R^w_{i,y} ξ = (∇w'[ξ])_{y+□_n}` for every cell `y ∈ 3^nℤ^d ∩ I'_i`;
`-∇·a_L∇w_z[ξ] = ∇·(𝐟_{m,L}(u[ξ] - (u[ξ])_{W_z}))` in `W_z`; and in `W'_i`,
`-∇·a_{L'}∇v'[ξ] = ∇·(𝐟_{L,L'}(v_z[ξ] - (v_z[ξ])_{W'_i}))` and
`-∇·a_{L'}∇w'[ξ] = ∇·(𝐟_{m,L}(u[ξ] - (u[ξ])_{W_z}) + 𝐟_{L,L'}(w_z[ξ] - (w_z[ξ])_{W'_i}))`. Stated for every pair of
every `n + 2 ≤ L' ≤ L ≤ m`, of which the steps `b ≥ J₀` of a residue are the case used. -/
@[expose] def TwoLevelRemaindersStmt : Prop :=
  ∀ (d : ℕ) (M : ABKModel d) (n L' L m : ℤ) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d),
    haveI := neZero_of_model M
    let Um := cube (latticePt n (0 : Fin d → ℤ)) m
    let Wz := cube (latticePt n i.1.1) L
    let W' := cube (latticePt n i.1.2) L'
    let gradU := solutionGrad Um (cube_isDomain _ m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain _ m).2.1) ξ 0
    let gradV := solutionGrad Wz (cube_isDomain _ L) (coeffField M.nu L ω)
      (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1)
      (matVecMul (1 + blockFresh M hs i ω) ξ) 0
    let gradF := fun η : Vec d ↦ solutionGrad W' (cube_isDomain _ L') (coeffField M.nu L' ω)
      (coeffField_isUniformlyElliptic M.nu_pos L' ω (cube_isDomain _ L').2.1) η 0
    let funF := fun η : Vec d ↦ solutionFun W' (cube_isDomain _ L') (coeffField M.nu L' ω)
      (coeffField_isUniformlyElliptic M.nu_pos L' ω (cube_isDomain _ L').2.1) η 0
    let v' := fun x ↦ twoV M hs i ω ξ x - funF (matVecMul (laggedFactor M hs i ω) ξ) x
    let w' := fun x ↦ twoW M hs i ω ξ x - funF (matVecMul (coarseSlope M hs i ω) ξ) x
    (∀ y : pairCells d n L' i.1,
      matVecMul (remainderV M hs y ω) ξ =
          volumeAverageVec (cube (latticePt n y) n)
            (fun x ↦ gradV x - gradF (matVecMul (laggedFactor M hs i ω) ξ) x) ∧
        matVecMul (remainderW M hs y ω) ξ =
          volumeAverageVec (cube (latticePt n y) n)
            (fun x ↦ gradU x - gradV x - gradF (matVecMul (coarseSlope M hs i ω) ξ) x)) ∧
    (∃ F : H1Function Wz, F.toFun =ᵐ[volume.restrict Wz] twoW M hs i ω ξ ∧
      IsDivFormWeakSolutionOn (coeffField M.nu L ω) Wz F (twoG M n L m i.1.1 ω ξ)) ∧
    (∃ F : H1Function W', F.toFun =ᵐ[volume.restrict W'] v' ∧
      IsDivFormWeakSolutionOn (coeffField M.nu L' ω) W' F
        (fun x ↦ (twoV M hs i ω ξ x - volumeAverage W' (twoV M hs i ω ξ)) •
          bandForcing ω L L' x)) ∧
    ∃ F : H1Function W', F.toFun =ᵐ[volume.restrict W'] w' ∧
      IsDivFormWeakSolutionOn (coeffField M.nu L' ω) W' F
        (fun x ↦ twoG M n L m i.1.1 ω ξ x +
          (twoW M hs i ω ξ x - volumeAverage W' (twoW M hs i ω ξ)) • bandForcing ω L L' x)

end AnomalousScaling.Interfaces
