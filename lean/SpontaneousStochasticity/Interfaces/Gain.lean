module

public import SpontaneousStochasticity.Interfaces.Compare
public import SpontaneousStochasticity.Interfaces.Energy
public import SpontaneousStochasticity.Grad.StationaryFluxResponse
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Mean flux and viscosity derivative of the clipped comparison field -/

public section

namespace SpontaneousStochasticity.Interfaces.Gain

open Homogenization MeasureTheory
open scoped ENNReal InnerProductSpace

/-- Corrections associated to the comparison coefficient and its transpose,
as in sections/04-fixed-cutoff.tex:798. Only positive viscosities are used. -/
@[expose] def isComparisonGradientFamily {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    (σ : ℝ) (Btr : ShellSequence d → Vec d → Mat d) (e : Vec d) (adjoint : Bool)
    (F : ℝ → Lp (HilbertVec d) 2 P.toMeasure) : Prop :=
  ∀ s : ℝ, 0 < s →
    Grad.IsShellStationaryGradient P
      (fun ω => Compare.comparisonOrient adjoint (Compare.comparisonCoefficient s σ Btr ω 0))
      e (F s)

/-- The effective scalar of the comparison field, evaluated from its forward
stationary correction, sections/04-fixed-cutoff.tex:798. -/
@[expose] noncomputable def clippedEffectiveDiffusivity {d : ℕ}
    (P : ProbabilityMeasure (ShellSequence d)) (σ : ℝ)
    (Btr : ShellSequence d → Vec d → Mat d) (e : Vec d)
    (s : ℝ) (F : Lp (HilbertVec d) 2 P.toMeasure) : ℝ :=
  ⟪HilbertVec.ofVec e, Grad.shellStationaryMeanFlux P s (fun ω x => σ • Btr ω x) e F⟫_ℝ

/-- The statement of `p.comparison.gain` (flux energy) (`sections/04-fixed-cutoff.tex:798`). The two
mean fluxes and the normalized energy give the same comparison diffusivity. -/
@[expose] def comparisonGainFluxEnergyStmt : Prop :=
  ∀ (d : ℕ) (gamma cstar c1 : ℝ) (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
    Compare.IsComparisonBlock gamma c1 h0 →
    ∀ ψ, Compare.IsComparisonBump ψ →
    let h := Blocks.blockWidth c1 gamma
    let σ : ℝ := effectiveDiffusivity P hP m ν
    let Btr := Compare.clippedComparisonSkew (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension ψ
      (Blocks.normalizedUpperBlock P hP ν m h h0)
    ∀ (s : ℝ), 0 < s → ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F Fstar : Lp (HilbertVec d) 2 P.toMeasure,
      Grad.IsShellStationaryGradient P (fun ω => Compare.comparisonCoefficient s σ Btr ω 0) e F →
      Grad.IsShellStationaryGradient P (fun ω => (Compare.comparisonCoefficient s σ Btr ω 0).transpose)
        e Fstar →
      let value := clippedEffectiveDiffusivity P σ Btr e s F
      let eH := HilbertVec.ofVec e
      Grad.shellStationaryMeanFlux P s (fun ω x => σ • Btr ω x) e F = value • eH ∧
      Grad.shellStationaryMeanFlux P s (fun ω x => σ • (Btr ω x).transpose) e Fstar = value • eH ∧
      value = s * ∫ ω, ‖eH + F ω‖ ^ (2 : ℕ) ∂P.toMeasure

/-- The statement of `e.comparison.derivative` (`sections/04-fixed-cutoff.tex:798–802`). The
two-viscosity identity and its derivative on the positive half-line. -/
@[expose] def comparisonDerivativeStmt : Prop :=
  ∀ (d : ℕ) (gamma cstar c1 : ℝ) (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
    Compare.IsComparisonBlock gamma c1 h0 →
    ∀ ψ, Compare.IsComparisonBump ψ →
    let h := Blocks.blockWidth c1 gamma
    let σ : ℝ := effectiveDiffusivity P hP m ν
    let Btr := Compare.clippedComparisonSkew (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension ψ
      (Blocks.normalizedUpperBlock P hP ν m h h0)
    ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F Fstar,
      isComparisonGradientFamily P σ Btr e false F →
      isComparisonGradientFamily P σ Btr e true Fstar →
      let S := fun s => clippedEffectiveDiffusivity P σ Btr e s (F s)
      let eH := HilbertVec.ofVec e
      (∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ →
        S s₂ - S s₁ = (s₂ - s₁) *
          ∫ ω, ⟪eH + Fstar s₁ ω, eH + F s₂ ω⟫_ℝ ∂P.toMeasure) ∧
      (∀ s : ℝ, 0 < s →
        HasDerivAt S (∫ ω, ⟪eH + F s ω, eH + Fstar s ω⟫_ℝ ∂P.toMeasure) s)

/-- The statement of `p.comparison.gain` (active variance)
(`sections/04-fixed-cutoff.tex:803,829–833`). At active scales the variance is comparable to the
block width times gamma. -/
@[expose] def comparisonGainActiveVarianceStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ), 2 ≤ d → 0 < cstar →
    ∃ C : ℝ, 0 < C ∧ ∀ c1 : ℝ, 0 < c1 → c1 ≤ 1 →
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
    ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
      Energy.IsActiveEnergyBlock gamma cstar ν 1 m c1 h0 →
      let h := Blocks.blockWidth c1 gamma
      let σ : ℝ := effectiveDiffusivity P hP m ν
      let μ := Compare.comparisonVariance gamma cstar σ m h h0
      let ε := C * Real.sqrt gamma * |Real.log gamma|
      let W := c1 * Real.log 3 * Real.sqrt gamma
      let Z := cstar * gamma⁻¹ * (3 : ℝ) ^ (2 * gamma * (m : ℝ))
      (ν : ℝ) ^ (2 : ℕ) ≤ Z / 16 ∧
      (9 / 16) * c1 * (Real.sqrt gamma)⁻¹ ≤ ((h - h0 : ℤ) : ℝ) ∧
      ((h - h0 : ℤ) : ℝ) ≤ c1 * (Real.sqrt gamma)⁻¹ ∧
      ε < 1 ∧
      (1 + ε)⁻¹ ^ (2 : ℕ) ≤ σ ^ (2 : ℕ) / Z ∧
      σ ^ (2 : ℕ) / Z ≤ (17 / 16) * (1 - ε)⁻¹ ^ (2 : ℕ) ∧
      (9 / 17) * (1 - ε) ^ (2 : ℕ) ≤ μ / W ∧
      μ / W ≤ (3 : ℝ) ^ (2 * gamma * (h : ℝ)) * (1 + ε) ^ (2 : ℕ) ∧
      W / 2 ≤ μ ∧ μ ≤ 2 * W ∧ μ ≤ 1 / 50

/-- The statement of `e.comparison.contraction` (`sections/04-fixed-cutoff.tex:803–807`). The scalar
and logarithmic derivative intervals at the reference viscosity. -/
@[expose] def comparisonContractionStmt : Prop :=
  ∀ ψ, Compare.IsComparisonBump ψ →
  ∀ (d : ℕ) (hd : 2 ≤ d) (cstar c1 : ℝ), 0 < cstar → 0 < c1 → c1 ≤ 1 →
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
    ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
      Energy.IsActiveEnergyBlock gamma cstar ν 1 m c1 h0 →
      let h := Blocks.blockWidth c1 gamma
      let σ : ℝ := effectiveDiffusivity P hP m ν
      let μ := Compare.comparisonVariance gamma cstar σ m h h0
      let Btr := Compare.clippedComparisonSkew hd ψ
        (Blocks.normalizedUpperBlock P hP ν m h h0)
      ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
      ∀ F, isComparisonGradientFamily P σ Btr e false F →
        let S := fun s => clippedEffectiveDiffusivity P σ Btr e s (F s)
        S σ / σ ∈ Set.Icc (1 + (47 / 50) * μ) (1 + (21 / 20) * μ) ∧
        σ * deriv S σ / S σ ∈ Set.Icc (1 - (21 / 10) * μ) (1 - (21 / 16) * μ)

end SpontaneousStochasticity.Interfaces.Gain
