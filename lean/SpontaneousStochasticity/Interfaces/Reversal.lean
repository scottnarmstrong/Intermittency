module

public import SpontaneousStochasticity.Frozen.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Frozen.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Frozen.Defs.InviscidSpreadingLength
public import SpontaneousStochasticity.Shell.Actions
public import Homogenization.Ambient.Euclidean
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Interfaces for limit moments and environment reversal -/

public section

namespace SpontaneousStochasticity.Interfaces.Reversal

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.Elementwise

/-- Apply the selected sign on the common sign-invariant sample event
(`sections/09-fixed-time.tex:305–307`). -/
@[expose] noncomputable def reversalSignedSample {d : ℕ} {A : Set (ShellSequence d)}
    (hA : SignInvariant A) (negative : Bool) (j : A) : A :=
  if negative then ⟨ShellField.negateSequence j.1, (hA j.1).2 j.2⟩ else j

/-- The quenched mean displacement at the origin, with the time-zero and
off-event values specified in `sections/09-fixed-time.tex:307–309`. -/
@[expose] noncomputable def quenchedOriginMean {d : ℕ} {A : Set (ShellSequence d)}
    (hA : SignInvariant A) (L : A → Vec d → PathLaw d) (negative : Bool)
    (s : ℝ≥0) : ShellSequence d → Vec d :=
  if s = 0 then 0 else
    Function.extend (Subtype.val : A → ShellSequence d)
      (fun j => ∫ w, w s ∂(L (reversalSignedSample hA negative j) 0).toMeasure) 0

/-- The environment transition measure of `sections/09-fixed-time.tex:307–309`.
Integration against it is `𝖯ₛ`; at zero it is the identity transition. -/
@[expose] noncomputable def environmentTransition {d : ℕ} {A : Set (ShellSequence d)}
    (L : A → Vec d → PathLaw d) (s : ℝ≥0) (j : ShellSequence d) :
    Measure (ShellSequence d) :=
  if s = 0 then Measure.dirac j else
    Function.extend (Subtype.val : A → ShellSequence d)
      (fun k => (L k 0).toMeasure.map (fun w => ShellField.translateSequence (w s) k.1)) 0 j

/-- The displacement field in `sections/02-ideas.tex:262`, evaluated at start
`R₀(t) • x`. -/
@[expose] noncomputable def normalizedMeanDisplacement {d : ℕ} {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    {A : Set (ShellSequence d)} (L : A → Vec d → PathLaw d)
    (t : ℝ≥0) (j : A) (x : Vec d) : Vec d :=
  let R := inviscidSpreadingLength hg hcstar t
  R⁻¹ • (∫ w, w t - R • x ∂(L j (R • x)).toMeasure)

/-- The statement of `l.limit.moments` (`sections/09-fixed-time.tex:313–324`). Directional second moment, quenched
mean and annealed radial moment. -/
@[expose] def limitMomentsStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ) (hcstar : 0 < cstar),
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
          ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
          ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L)
            (_hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)),
            let μ := P.toMeasure.comap ((↑) : A → ShellSequence d)
            ∀ (negative : Bool) (t : ℝ≥0), 0 < t →
              ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (p : ℝ), 1 ≤ p →
                let Λ := 1 + |Real.log gamma|
                p ≤ c * gamma⁻¹ * Λ ^ (-6 : ℤ) →
                let R := inviscidSpreadingLength hg hcstar t
                let law := fun j : A => (L (reversalSignedSample hL.1 negative j) 0).toMeasure
                (∀ᵐ j ∂μ, Integrable (fun w => w t) (law j) ∧
                  Integrable (fun w => vecDot e (w t) ^ (2 : ℕ)) (law j)) ∧
                (∫⁻ j : A, ENNReal.ofReal
                  |(∫ w, vecDot e (w t) ^ (2 : ℕ) ∂(law j)) - 2 * R ^ (2 : ℕ)| ^ p ∂μ) ^ p⁻¹ ≤
                  ENNReal.ofReal (C * (Real.sqrt p + Real.sqrt Λ) * Real.sqrt gamma *
                    Λ ^ (4 : ℕ) * R ^ (2 : ℕ)) ∧
                (∫⁻ j : A, ENNReal.ofReal (euclideanNorm (∫ w, w t ∂(law j))) ^ (2 * p) ∂μ) ^
                    (2 * p)⁻¹ ≤
                  ENNReal.ofReal (C * Real.sqrt (p + Λ) * Real.sqrt gamma *
                    Λ ^ (7 / 2 : ℝ) * R) ∧
                (∫⁻ j : A, ∫⁻ w, ENNReal.ofReal (euclideanNorm (w t)) ^ (2 * p) ∂(law j) ∂μ) ^
                    (2 * p)⁻¹ ≤ ENNReal.ofReal (C * Real.sqrt p * R)

/-- The statement of `e.limit.moments.fixed` (`sections/09-fixed-time.tex:330–336`). The fixed-order mean and full
second-moment estimates. -/
@[expose] def limitMomentsFixedStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ) (hcstar : 0 < cstar),
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (C : ℝ), 0 < C ∧
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
          ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
          ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L)
            (_hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)),
            let μ := P.toMeasure.comap ((↑) : A → ShellSequence d)
            ∀ (negative : Bool) (s : ℝ≥0), 0 < s → ∀ p : ℝ, 1 ≤ p → p ≤ 4 →
              let Λ := 1 + |Real.log gamma|
              let R := inviscidSpreadingLength hg hcstar s
              let b := quenchedOriginMean hL.1 L negative s
              let law := fun j : A => (L (reversalSignedSample hL.1 negative j) 0).toMeasure
              let outer := fun (w : ContinuousPath (Vec d)) => Matrix.vecMulVec (w s) (w s)
              (∀ᵐ j ∂μ, Integrable (fun w => w s) (law j) ∧ Integrable outer (law j)) ∧
              (∫⁻ j, ENNReal.ofReal (euclideanNorm (b j)) ^ (2 * p) ∂P.toMeasure) ^
                  (2 * p)⁻¹ ≤ ENNReal.ofReal (C * Real.sqrt gamma * Λ ^ (4 : ℕ) * R) ∧
              (∫⁻ j : A, ENNReal.ofReal (Real.sqrt (∑ i : Fin d, ∑ k : Fin d,
                (((∫ w, outer w ∂(law j)) - (2 * R ^ (2 : ℕ)) •
                  (1 : Mat d)) i k) ^ (2 : ℕ))) ^ p ∂μ) ^ p⁻¹ ≤
                ENNReal.ofReal (C * Real.sqrt gamma * Λ ^ (9 / 2 : ℝ) * R ^ (2 : ℕ))

/-- The statement of `l.reversal` (environment) (`sections/09-fixed-time.tex:303–309`). Translation is jointly
measurable and preserves the law; the signed means are finite on the selected event. -/
@[expose] def reversalEnvironmentStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ), 0 < cstar →
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}),
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
          ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
          ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L)
            (_hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)),
            Measurable (fun p : ShellSequence d × Vec d => ShellField.translateSequence p.2 p.1) ∧
            (∀ x, MeasurePreserving (ShellField.translateSequence x) P.toMeasure P.toMeasure) ∧
            ∃ B : Set (ShellSequence d), ∃ hBA : B ⊆ A,
              SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
              ∀ (j : B) (s : ℝ≥0), 0 < s → ∀ negative : Bool,
                Integrable (fun w => w s)
                  (L (reversalSignedSample hL.1 negative ⟨j.1, hBA j.2⟩) 0).toMeasure

/-- The statement of `l.reversal`(i) (`sections/09-fixed-time.tex:338–347`). Reversal exchanges the endpoints of the
scaled annealed transition. -/
@[expose] def reversalIStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ), 0 < cstar →
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}),
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
          ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
          ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L)
            (_hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)),
            let μ := P.toMeasure.comap ((↑) : A → ShellSequence d)
            ∀ (s : ℝ≥0), 0 < s → ∀ R : ℝ, 0 < R →
              ∀ Φ : ShellSequence d × Vec d → ℝ≥0∞, Measurable Φ →
                (∫⁻ j : A, ∫⁻ w, Φ (j.1, R⁻¹ • w s) ∂(L j 0).toMeasure ∂μ) =
                  ∫⁻ j : A, ∫⁻ w,
                    Φ (ShellField.translateSequence (R • (R⁻¹ • w s : Vec d)) j.1,
                      -(R⁻¹ • w s))
                    ∂(L (reversalSignedSample hL.1 true j) 0).toMeasure ∂μ

/-- The statement of `l.reversal`(ii) (`sections/09-fixed-time.tex:348`). Stationarity, contraction and membership of
the shifted environment at fixed time. -/
@[expose] def reversalIiStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ), 0 < cstar →
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}),
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
          ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
          ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d) (_hL : IsInviscidLimitFamily P viscous A hAreg L)
            (_hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)),
            let μ := P.toMeasure.comap ((↑) : A → ShellSequence d)
            ∀ (s : ℝ≥0), 0 < s →
              (∀ f : ShellSequence d → ℝ≥0∞, Measurable f →
                (∫⁻ j, ∫⁻ k, f k ∂(environmentTransition L s j) ∂P.toMeasure) =
                  ∫⁻ j, f j ∂P.toMeasure) ∧
              (∀ p : ℝ, 1 ≤ p → ∀ f : ShellSequence d → ℝ,
                MemLp f (ENNReal.ofReal p) P.toMeasure →
                let Pf := fun j => ∫ k, f k ∂(environmentTransition L s j)
                MemLp Pf (ENNReal.ofReal p) P.toMeasure ∧
                eLpNorm Pf (ENNReal.ofReal p) P.toMeasure ≤
                  eLpNorm f (ENNReal.ofReal p) P.toMeasure) ∧
              ∀ᵐ j : A ∂μ, ∀ᵐ w ∂(L j 0).toMeasure,
                ShellField.translateSequence (w s) j.1 ∈ A

/-- The statement of `l.reversal`(iii) (`sections/09-fixed-time.tex:349`). The environment semigroup and the signed
mean cocycle at fixed deterministic times. -/
@[expose] def reversalIiiStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ), 0 < cstar →
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}),
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
          ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
          ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L)
            (_hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)),
            ∀ (s u : ℝ≥0), 0 < s → 0 < u →
              let b := fun t => quenchedOriginMean hL.1 L false t
              ∀ᵐ j ∂P.toMeasure,
                environmentTransition L (s + u) j =
                  (environmentTransition L s j).bind (environmentTransition L u) ∧
                Integrable (b u) (environmentTransition L s j) ∧
                b (s + u) j = b s j + ∫ k, b u k ∂(environmentTransition L s j)

/-- The statement of `p.bulk`(ii) (`sections/02-ideas.tex:268–271`). The normalized quenched mean has a root mean
square lower bound. -/
@[expose] def bulkIiStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ) (hcstar : 0 < cstar),
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (c : ℝ), 0 < c ∧
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
          ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
          ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d) (_hL : IsInviscidLimitFamily P viscous A hAreg L)
            (_hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)),
            let μ := P.toMeasure.comap ((↑) : A → ShellSequence d)
            ∀ (t : ℝ≥0), 0 < t →
              let M := fun j : A => normalizedMeanDisplacement hg hcstar L t j 0
              Integrable (fun j => euclideanNorm (M j) ^ (2 : ℕ)) μ ∧
              c * Real.sqrt gamma ≤ Real.sqrt (∫ j, euclideanNorm (M j) ^ (2 : ℕ) ∂μ)

/-- The statement of `p.bulk` (normalized mean) (`sections/02-ideas.tex:260–264`). One selected event serves
integrability at all positive times and rescaled starts.
The formula is jointly measurable as stated in `sections/09-fixed-time.tex:401`. -/
@[expose] def bulkNormalizedMeanStmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (cstar : ℝ) (hcstar : 0 < cstar),
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}),
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
          ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
          ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d) (_hL : IsInviscidLimitFamily P viscous A hAreg L)
            (_hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)),
            ∃ B : Set (ShellSequence d), ∃ hBA : B ⊆ A,
              SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
              ∀ (t : ℝ≥0), 0 < t →
                let R := inviscidSpreadingLength hg hcstar t
                (∀ (j : B) (x : Vec d),
                  Integrable (fun w => w t - R • x)
                    (L ⟨j.1, hBA j.2⟩ (R • x)).toMeasure) ∧
                Measurable (fun p : B × Vec d =>
                  normalizedMeanDisplacement hg hcstar L t ⟨p.1.1, hBA p.1.2⟩ p.2)

end SpontaneousStochasticity.Interfaces.Reversal
