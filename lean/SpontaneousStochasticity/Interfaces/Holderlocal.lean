module

public import SpontaneousStochasticity.Interfaces.Common
public import SpontaneousStochasticity.CutoffRegularity.LocalDepth
public import SpontaneousStochasticity.CoarseObservables.Annealed
public import SpontaneousStochasticity.CoarseObservables.LocalCutoffProperties
public import SpontaneousStochasticity.Cellprob.CompactDefect
public import SpontaneousStochasticity.Pairing.Basic
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Homogenization.Geometry.TriadicCubeTranslation

/-! # Cutoff-scale local Hölder estimate and its prefactors -/

public section

namespace SpontaneousStochasticity.Interfaces.Holderlocal

open Homogenization MeasureTheory
open Homogenization.Book.Ch02 (lambdaSq)
open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section4.Support
open CoarseObservables Cellprob
open scoped ENNReal Matrix.Norms.Elementwise

/-- The factor `maxₖ 3^{βNₖ}` in `sections/04-fixed-cutoff.tex:674–676`,
with the extended value when one of the tested depths is infinite. -/
@[expose] noncomputable def localHolderDepthFactor {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (Creg : ℝ) (m : ℤ)
    (z : Vec d) (ω : ShellSequence d) : ℝ≥0∞ :=
  let β := Creg * Real.sqrt γ
  ⨆ Q ∈ descendantsAtDepth (originCube d (m + 1)) 2,
    ⨆ k : ℕ, ⨆ _ : (k : ℕ∞) ≤
      CutoffRegularity.localCutoffDepth hP ν (1 - β) Creg m m (z + triadicCubeShift Q) ω,
      ENNReal.ofReal ((3 : ℝ) ^ (β * (k : ℝ)))

/-- The ellipticity factor (L_U) in `sections/04-fixed-cutoff.tex:674`,
at the center of the coordinate chart for (U). -/
@[expose] noncomputable def localHolderEllipticity {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d) (ω : ShellSequence d) (s : ℝ)
    (q : Homogenization.Book.Ch02.MultiscaleExponent) : ℝ :=
  let Q := originCube d (m + 2)
  letI : CompactSpace (closure (openCubeSet Q)) :=
    isCompact_iff_compactSpace.1 (cutoff_isCompact_closure_openCubeSet Q)
  letI : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  let ω' := ShellField.translateSequence z ω
  let a := cellCompactCoeffFamily Q ν
    ⟨localCutoff (openCubeSet Q) m ω', localCutoff_skew (openCubeSet Q) m ω'⟩
  (effectiveDiffusivity P hP m ν : ℝ) * (lambdaSq Q s q a)⁻¹

/-- The two prefactors in `sections/04-fixed-cutoff.tex:676`. -/
@[expose] noncomputable def localHolderPrefactors (C L : ℝ) (Z : ℝ≥0∞) : ℝ≥0∞ × ℝ≥0∞ :=
  (ENNReal.ofReal (C * Real.sqrt L) * Z, ENNReal.ofReal (C * (1 + L)) * Z)

/-- The statement of `l.local.holder.bound` (`sections/04-fixed-cutoff.tex:674–687`). Local
measurability, sixteenth moments, deterministic test bound, and the energy-form Hölder estimate. -/
@[expose] def localHolderBoundStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (cstar : ℝ), 0 < cstar →
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∃ γ₀ Cpref C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      Creg * Real.sqrt γ₀ ≤ 1 / 4 ∧ 0 < Cpref ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d),
        let s := (effectiveDiffusivity P hP m ν : ℝ)
        let β := Creg * Real.sqrt γ
        let U := openCube z ((3 : ℝ) ^ (m + 2))
        let V := openCube z ((3 : ℝ) ^ (m + 1))
        let Z := localHolderDepthFactor hP ν Creg m z
        let L := fun ω => localHolderEllipticity hP ν m z ω (1 / 4) (.finite 2)
        let R := fun ω => (localHolderPrefactors Cpref (L ω) (Z ω)).1
        let Rt := fun ω => (localHolderPrefactors Cpref (L ω) (Z ω)).2
        @Measurable _ _ (Shell.lowerSigma m U) _ R ∧
        @Measurable _ _ (Shell.lowerSigma m U) _ Rt ∧
        (∫⁻ ω, (R ω + Rt ω) ^ (16 : ℕ) ∂P.toMeasure) ≤ ENNReal.ofReal C ∧
        (∀ T : ℝ, 0 < T → ∀ ω : ShellSequence d,
          localHolderEllipticity hP ν m z ω (1 / 32) (.finite 1) ≤ T →
          Z ω ≤ 2 → R ω + Rt ω ≤ ENNReal.ofReal (C * (1 + T))) ∧
        ∀ᵐ ω ∂P.toMeasure,
          letI : CompactSpace (closure U) :=
            isCompact_iff_compactSpace.1 (CutoffRegularity.localDepth_isCompact_closure (m + 2) z)
          ∀ (sign : Bool) (F : Vec d → Vec d) (f : H1Function U),
            ContinuousOn F (closure U) →
            Pairing.pairingHolderSeminormOn (closure U) (1 - β) (HilbertVec.ofVec ∘ F) < ∞ →
            IsDivFormWeakSolutionOn
              (fun x => if sign then localCutoffCoeff U ω m ν x else
                (localCutoffCoeff U ω m ν x).transpose) U f F →
            ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict V] f.toFun ∧
              Pairing.holderPairNorm m β s V v F ≤
                R ω * ENNReal.ofReal ((Real.sqrt s)⁻¹ * Real.sqrt ν *
                  normalizedL2On U (fun x => Real.sqrt (vecNormSq (f.grad x)))) +
                Rt ω * ENNReal.ofReal (s⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
                  Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F)

end SpontaneousStochasticity.Interfaces.Holderlocal
