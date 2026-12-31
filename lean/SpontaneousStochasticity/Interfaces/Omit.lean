module

public import SpontaneousStochasticity.Interfaces.Compare
public import SpontaneousStochasticity.Interfaces.Contract
public import SpontaneousStochasticity.Blocks.SignedAgreement
public import SpontaneousStochasticity.Diffstat.Gradients
public import SpontaneousStochasticity.Grad.EffectiveConductivity
public import Algsuperdiff.Frozen.Section3.HomogenizationStep

/-! # Interfaces for the omission of the lowest new shells -/

public section

namespace SpontaneousStochasticity.Interfaces.Omit

open Homogenization Homogenization.Book.Ch02 MeasureTheory Filter
open Blocks Grad Diffstat Contract ABKHomogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Topology ENNReal EuclideanProjection

/-- The constant in the cutoff and smallness conditions of ABK Proposition
3.23, used in `sections/05-contraction.tex:154,218–221`. The bound and its
existence use `Algsuperdiff.Frozen.Section3.homogenization_step`. -/
@[expose] def isOmissionHomogenizationConstant (d : ℕ) (Chom : ℝ) : Prop :=
  1 ≤ Chom ∧
      ∀ (M : ABKModel d) (m : ℤ)
        (E : {E : ℝ // 1 ≤ E}),
        15 * (Disorder.cstar M)⁻¹ ≤ (E : ℝ) →
        M.gamma ≤ ((E : ℝ)⁻¹) ^ 10 →
        (∀ k : ℤ, k ≤ m - 1 →
          ∀ s : ℝ, ∀ hsWindow : s ∈ Set.Icc (8 * M.gamma) 1,
            Probability.IsTwoTermBigOWith
              (Cutoff.cutoffSampleLaw M).toMeasure
              (Homogenization.IndependentSums.gammaSigma 2)
              (Homogenization.IndependentSums.gammaSigma (1 / 2))
              (Observable.cutoffHomogenizationError M k
                ⟨s,
                  (mul_pos (by norm_num : (0 : ℝ) < 8)
                    M.shellPrefix.gamma_pos).trans_le hsWindow.1⟩)
              ((E : ℝ) * s⁻¹ * Real.sqrt M.gamma)
              ((s⁻¹) ^ 2 *
                Real.exp
                  (-(((E : ℝ)⁻¹) ^ 3 * M.gamma⁻¹)))) →
        ∀ epsilon : ℝ, epsilon ∈ Set.Ioc 0 (1 / 2) →
          M.gamma ≤ Chom⁻¹ * ((E : ℝ)⁻¹) ^ 2 * epsilon →
          Probability.IsCommonEventTwoTermBigOWith
            (Cutoff.cutoffSampleLaw M).toMeasure
            (Homogenization.IndependentSums.gammaSigma 1)
            (Homogenization.IndependentSums.gammaSigma (1 / 4))
            (fun i :
                {p : ℤ ×
                    {e : Vec d // Homogenization.Book.Ch02.vecNorm e = 1} //
                  (p.1 : ℝ) ≤ (m : ℝ) - Chom * |Real.log epsilon|} =>
              Observable.cutoffResponseJ M m i.1.1 i.1.2.1)
            (epsilon * (E : ℝ) ^ 2 * M.gamma)
            (epsilon *
              Real.exp
                (-(2 * ((E : ℝ)⁻¹) ^ 3 * M.gamma⁻¹)))

/-- The first block width, `sections/05-contraction.tex:158`. -/
@[expose] noncomputable def omissionFirstWidth (Chom eps : ℝ) : ℤ :=
  max ⌈2 * Chom * |Real.log (eps ^ 2)|⌉ ⌈4 * Real.log (eps ^ (-2 : ℤ)) / Real.log 3⌉ + 4

/-- The number of omitted shells, `sections/05-contraction.tex:159`. -/
@[expose] noncomputable def omissionLowerWidth (d : ℕ) (Chom eps gamma : ℝ) : ℤ :=
  ((d : ℤ) + 2) * (omissionFirstWidth Chom eps + ⌈Real.log gamma⁻¹ / Real.log 3⌉) + 2

/-- The statement of `e.block.widths` (`sections/05-contraction.tex:154–161`). The two widths are
the prescribed integers. -/
@[expose] def blockWidthsStmt : Prop :=
  ∀ (d : ℕ) (Chom eps gamma : ℝ), isOmissionHomogenizationConstant d Chom → 0 < eps → eps ≤ 1 / 2 → 0 < gamma → gamma < 1 →
    omissionFirstWidth Chom eps =
        max ⌈2 * Chom * |Real.log (eps ^ 2)|⌉ ⌈4 * Real.log (eps ^ (-2 : ℤ)) / Real.log 3⌉ + 4 ∧
    omissionLowerWidth d Chom eps gamma =
      ((d : ℤ) + 2) * (omissionFirstWidth Chom eps + ⌈Real.log gamma⁻¹ / Real.log 3⌉) + 2

/-- The statement of `e.block.widths` (admissible) (`sections/05-contraction.tex:162`). The lower
width grows slowly enough for both admissibility bounds. -/
@[expose] def blockWidthsAdmissibleStmt : Prop :=
  ∀ (d : ℕ) (Chom c1 eps : ℝ), isOmissionHomogenizationConstant d Chom → 0 < c1 → 0 < eps → eps ≤ 1 / 2 →
    Tendsto (fun gamma : ℝ => Real.sqrt gamma * (omissionLowerWidth d Chom eps gamma : ℝ))
      (𝓝[>] 0) (𝓝 0) ∧
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 < 1 ∧
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
        let h := blockWidth c1 gamma
        let h0 := omissionLowerWidth d Chom eps gamma
        4 ≤ h ∧ (h0 : ℝ) ≤ (h : ℝ) / 4 ∧ gamma * (h0 : ℝ) ≤ eps * Real.sqrt gamma

/-- The dimensional skew in the comparison coefficient of
`sections/04-fixed-cutoff.tex:762–764`. Its dimensionless clipping and
radius are the ones used by the comparison-field interfaces. -/
@[expose] def isOmissionComparisonSkew {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (psi : ℝ → ℝ) (hd : 2 ≤ d) (nu : Set.Ioi (0 : ℝ)) (m h h0 : ℤ)
    (ktr : ShellSequence d → Vec d → Mat d) : Prop :=
  let B := normalizedUpperBlock P hP nu m h h0
  ∀ j x,
    ktr j x = (effectiveDiffusivity P hP m nu : ℝ) • Compare.clippedComparisonSkew hd psi B j x

/-- The printed truncation formula in `sections/04-fixed-cutoff.tex:762–763`
determines a unique comparison skew field for the fixed cutoff. -/
@[expose] def omissionComparisonSkewExistsUniqueStmt : Prop :=
  ∀ (d : ℕ) (gamma cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (psi : ℝ → ℝ), Compare.IsComparisonBump psi →
    ∀ (hd : 2 ≤ d) (nu : Set.Ioi (0 : ℝ)) (m h h0 : ℤ),
      ∃! ktr, isOmissionComparisonSkew P hP psi hd nu m h h0 ktr

/-- Mean viscous pairing of the full stationary gradients for the neutral
field and its transpose, `sections/05-contraction.tex:180–182`. -/
@[expose] noncomputable def omittedStationaryPairing {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {k : ShellSequence d → Vec d → Mat d} {rho : ℝ} (hk : IsStationarySkewField P k rho)
    (nu : Set.Ioi (0 : ℝ)) (e : Vec d) : ℝ :=
  (nu : ℝ) * inner ℝ
    (stationaryFullGradient P e (stationaryCorrection hP hk nu e))
    (stationaryFullGradient P e (stationaryCorrection hP (stationarySkewField_neg hk) nu e))

/-- The two inequalities from `sections/05-contraction.tex:179–182`,
evaluated with their common block data. -/
@[expose] noncomputable def omissionBounds {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (Creg C5 eps : ℝ) (nu : Set.Ioi (0 : ℝ)) (m : ℤ) (e : Vec d)
    {k ktr : ShellSequence d → Vec d → Mat d} {rho rhoTr : ℝ}
    (hk : IsStationarySkewField P k rho) (hktr : IsStationarySkewField P ktr rhoTr) :
    Prop × Prop :=
  let s := (effectiveDiffusivity P hP m nu : ℝ)
  let S := fun t => shellEffectiveConductivity (shellSkewCoeffLaw P t hktr)
  (|shellEffectiveConductivity (shellSkewCoeffLaw P nu hk) - S s| ≤
      C5 * eps * Real.sqrt gamma * s,
    let rhoM := Pairing.localPairingFourthMoment hP Creg m nu
    ENNReal.ofReal |omittedStationaryPairing hP hk nu e| ≤
      ENNReal.ofReal (s * (deriv S s + C5 * eps ^ 2 * gamma ^ 3) * cutoffSensitivity P hP m nu) +
        ENNReal.ofReal (s * C5 * eps * Real.sqrt gamma) * rhoM)

/-- Common eligible-block quantifiers in `sections/05-contraction.tex:175–184`. -/
@[expose] def omissionBlockEstimate (combine : Prop × Prop → Prop) : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (hd : 2 ≤ d),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ Creg K1 cH Chom : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    Common.isOmissionBlockEnergyConstants d cstar cH K1 → isOmissionHomogenizationConstant d Chom →
    let K := max K1 (max Creg cH⁻¹)
    ∀ psi : ℝ → ℝ, Compare.IsComparisonBump psi →
    ∃ C5 : ℝ, 1 ≤ C5 ∧
      ∀ c1 eps : ℝ, 0 < c1 → c1 ≤ K⁻¹ → 0 < eps → eps ≤ 1 / 2 →
        ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
          Creg * Real.sqrt gamma0 + gamma0 ≤ 1 / 4 ∧ 8 * gamma0 ≤ 1 / 128 ∧
          ∀ (gamma : ℝ) (hg : 0 < gamma), gamma ≤ gamma0 →
            ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
              (nu : Set.Ioi (0 : ℝ)) (m : ℤ),
              activeScale ⟨Real.sqrt (cstar / gamma), Real.sqrt_pos.2 (div_pos hcstar hg)⟩
                ⟨gamma, hg⟩ nu ≤ m →
              let h := blockWidth c1 gamma
              let h0 := omissionLowerWidth d Chom eps gamma
              4 ≤ h → 1 ≤ h0 → (h0 : ℝ) ≤ (h : ℝ) / 4 →
              ∀ ktr, isOmissionComparisonSkew P hP psi hd nu m h h0 ktr →
              ∃ (rho rhoTr : ℝ)
                (hk : IsStationarySkewField P (fun j x =>
                  retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ j x) rho)
                (hktr : IsStationarySkewField P ktr rhoTr),
                combine (omissionBounds P hP Creg C5 eps nu m
                  (Pi.single ⟨0, lt_of_lt_of_le Nat.zero_lt_two hd⟩ 1) hk hktr)

/-- The statement of `e.omission.diffusivity` (`sections/05-contraction.tex:179–180`). The neutral
diffusivity is close to that of the comparison field. -/
@[expose] def omissionDiffusivityStmt : Prop := omissionBlockEstimate Prod.fst

/-- The statement of `e.omission.pairing` (`sections/05-contraction.tex:181–182`). The neutral
stationary pairing is bounded by the sensitivity and the local pairing. -/
@[expose] def omissionPairingStmt : Prop := omissionBlockEstimate Prod.snd

/-- The statement of `l.omission` (`sections/05-contraction.tex:175–184`). The two omission
estimates hold with the same constant. -/
@[expose] def omissionStmt : Prop := omissionBlockEstimate (fun p => p.1 ∧ p.2)

end SpontaneousStochasticity.Interfaces.Omit
