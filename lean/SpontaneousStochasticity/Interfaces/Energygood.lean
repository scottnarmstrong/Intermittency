module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Pairing.RandomScore
public import SpontaneousStochasticity.CoarseObservables.LocalCutoffProperties
public import Algsuperdiff.Section5.Support.FieldSolutionMap
public import Algsuperdiff.Section5.Support.SiteFamilyFive
public import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The common local good event for the omitted-shell energy estimate -/

public section

namespace SpontaneousStochasticity.Interfaces.Energygood

open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped ENNReal

/-- The locally observable cutoff on the enlarged origin cube, extended by
the existing closed-cube retraction for use with Chapter 2 coefficients. -/
noncomputable abbrev blockLocalSkew {d : ℕ} (m : ℤ) (ω : ShellSequence d) :
    {k : C(Vec d, Mat d) // ∀ x, (k x).transpose = -k x} :=
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))
  letI : CompactSpace (closure Q) := Pairing.compactSpace_pairingCubeClosure 0 (m + 3)
  let embed : C(closedCubeAt (0 : Vec d) (m + 3), closure Q) :=
    ⟨fun x => ⟨x.1, by
      let y : Vec d := x.1
      have hy : y ∈ closedCubeAt 0 (m + 3) := x.2
      rw [closedCubeAt_eq_closedBall] at hy
      change y ∈ closure (openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3)))
      rw [Classical.closure_openCube_eq_supClosedBall 0 (by positivity)]
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using hy⟩,
      continuous_subtype_val.subtype_mk _⟩
  let k₀ := (CoarseObservables.localCutoff Q m ω).comp embed
  ⟨⟨extendCoeff 0 (m + 3) k₀, continuous_extendCoeff 0 (m + 3) k₀⟩,
    fun x => CoarseObservables.localCutoff_skew Q m ω
      (embed ⟨clampTo 0 (m + 3) x, clampTo_mem 0 (m + 3) x⟩)⟩

/-- The literal signed defect of sections/06-rate.tex:104–107. -/
@[expose] noncomputable def blockLocalDefect {d : ℕ} [NeZero d] (ν : {v : ℝ // 0 < v})
    (σ : ℝ) (m k : ℤ) (adjoint : Bool) (ω : ShellSequence d) : ℝ :=
  let κ := blockLocalSkew m ω
  let a := Blocksetup.blockCenteredCoeffFamily ν 0 κ.1 κ.2 adjoint
  HomogenizationErrorOnCube (originCube d k) (1 / 32) .infinity (.finite 2) a (scalarMatrix σ)

/-- The literal good event of sections/06-rate.tex:108–111. -/
@[expose] noncomputable def blockGoodEvent {d : ℕ} [NeZero d] {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h0 : ℤ) (ρ η : ℝ) : Set (ShellSequence d) :=
  let σ : ℝ := effectiveDiffusivity P hP m ν
  {ω | max (blockLocalDefect ν σ m (m + 3) false ω)
        (blockLocalDefect ν σ m (m + 3) true ω) ≤ η ∧
       Blocks.upperBlockDerivativeSize P hP ν m h h0 ω ≤ η ∧
       matrixFrobeniusNorm (Blocks.normalizedUpperBlock P hP ν m h h0 ω 0) ≤ ρ / 2}

/-- The induced divergence load of sections/06-rate.tex:101, with the
adjoint sign implemented by transposing the skew field. -/
@[expose] noncomputable def blockLocalLoad {d : ℕ} (σ : ℝ) (k : ℤ) (adjoint : Bool)
    (B : Vec d → Mat d) (u : Vec d → ℝ) : Vec d → Vec d :=
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ k)
  fun x => (σ * (u x - volumeAverage Q u)) •
    Blocksetup.blockColumnDivergence (fun y => Compare.comparisonOrient adjoint (B y)) x

/-- The statement of `e.block.local` (`sections/06-rate.tex:98–102`). The common full-probability
equation for the omitted-shell field with its induced load. -/
@[expose] def blockLocalStmt : Prop :=
  ∀ (d : ℕ) (gamma cstar : ℝ), 0 < gamma → gamma ≤ 1 / 32 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
    Energy.IsActiveEnergyBlock gamma cstar ν 1 m c1 h0 →
    let h := Blocks.blockWidth c1 gamma
    let σ : ℝ := effectiveDiffusivity P hP m ν
    let B := Blocks.normalizedUpperBlock P hP ν m h h0
    let a := fun ω x => (ν : ℝ) • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω x
    let a0 := fun ω x => (ν : ℝ) • (1 : Mat d) +
      Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω x
    ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F : Bool → Lp (HilbertVec d) 2 P.toMeasure,
      (∀ adjoint, Grad.IsShellStationaryGradient P
        (fun ω => Compare.comparisonOrient adjoint (a0 ω 0)) e (F adjoint)) →
      ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d gamma ∧
        ∀ (adjoint : Bool) (k : ℤ), m ≤ k → k ≤ m + 3 →
          let Q := openCube (0 : Vec d) ((3 : ℝ) ^ k)
          ∀ u : H1Function Q, Energy.isBlockPotentialOn e (F adjoint) ω u →
            IsDivFormWeakSolutionOn (fun x => Compare.comparisonOrient adjoint (a ω x))
              Q u (blockLocalLoad σ k adjoint (B ω) u.toFun)

/-- The statement of `e.block.event` (`sections/06-rate.tex:104–113`). The three tests are
measurable using only shells through m+h on the enlarged cube. -/
@[expose] def blockEventStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (gamma cstar : ℝ), 0 < gamma → gamma ≤ 1 / 32 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
    Energy.IsActiveEnergyBlock gamma cstar ν 1 m c1 h0 →
    ∀ η : ℝ, 0 < η → η ≤ 1 →
      let h := Blocks.blockWidth c1 gamma
      let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))
      @MeasurableSet _ (Shell.lowerSigma (m + h) Q)
        (blockGoodEvent P hP ν m h h0 (Compare.comparisonRadius (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension) η) ∧
      (∀ ω ∈ OmegaReg d gamma, ∀ x ∈ Q,
        (blockLocalSkew m ω).1 x = Blocks.retainedShellSum m ∅ ∅ ω x)

/-- The statement of `l.block.good`(i) (`sections/06-rate.tex:117–122`). The small-defect and
ellipticity tests on all four cubes and both signs on one good event. -/
@[expose] def blockGoodIStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∃ η0 C : ℝ, 0 < η0 ∧ η0 ≤ 1 ∧ 0 < C ∧
    ∀ (gamma cstar : ℝ), 0 < gamma → gamma ≤ 1 / 32 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
    Energy.IsActiveEnergyBlock gamma cstar ν 1 m c1 h0 →
    ∀ η : ℝ, 0 < η → η ≤ η0 →
    let h := Blocks.blockWidth c1 gamma
    let σ : ℝ := effectiveDiffusivity P hP m ν
    ∀ᵐ ω ∂P.toMeasure,
      ω ∈ blockGoodEvent P hP ν m h h0 (Compare.comparisonRadius (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension) η →
      ∀ k : ℤ, m ≤ k → k ≤ m + 3 →
        max (blockLocalDefect ν σ m k false ω) (blockLocalDefect ν σ m k true ω) ≤ 2 * η ∧
        ∀ adjoint : Bool,
          let Q := originCube d k
          let κ := blockLocalSkew m ω
          let a := Blocksetup.blockCenteredCoeffFamily ν 0 κ.1 κ.2 adjoint
          σ⁻¹ * LambdaSq Q (1 / 32) (.finite 2) a +
            σ * (lambdaSq Q (1 / 32) (.finite 2) a)⁻¹ ≤ C

/-- The statement of `e.block.osc` (`sections/06-rate.tex:117,124–132`). The oscillation and
fractional load bounds on the common good event. -/
@[expose] def blockOscStmt : Prop :=
  ∀ (d : ℕ) [NeZero d], ∃ η0 C : ℝ, 0 < η0 ∧ η0 ≤ 1 ∧ 0 < C ∧
    ∀ (gamma cstar : ℝ), 0 < gamma → gamma ≤ 1 / 32 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
    Energy.IsActiveEnergyBlock gamma cstar ν 1 m c1 h0 →
    ∀ η : ℝ, 0 < η → η ≤ η0 →
    let h := Blocks.blockWidth c1 gamma
    let σ : ℝ := effectiveDiffusivity P hP m ν
    let B := Blocks.normalizedUpperBlock P hP ν m h h0
    let a0 := fun ω x => (ν : ℝ) • (1 : Mat d) +
      Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω x
    ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F : Bool → Lp (HilbertVec d) 2 P.toMeasure,
      (∀ adjoint, Grad.IsShellStationaryGradient P
        (fun ω => Compare.comparisonOrient adjoint (a0 ω 0)) e (F adjoint)) →
      ∀ᵐ ω ∂P.toMeasure,
        ω ∈ blockGoodEvent P hP ν m h h0 (Compare.comparisonRadius (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension) η →
        ∀ (adjoint : Bool) (k : ℤ), m ≤ k → k ≤ m + 3 →
          let Q := openCube (0 : Vec d) ((3 : ℝ) ^ k)
          let Qstar := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))
          let D := Energy.blockNormalizedEnergy ν σ Qstar
            (Energy.blockGradientRealization e (F adjoint) ω)
          ∀ u : H1Function Q, Energy.isBlockPotentialOn e (F adjoint) ω u →
          let u0 := u.toFun
          let g := blockLocalLoad σ k adjoint (B ω) u0
          ENNReal.ofReal ((3 : ℝ) ^ (-k) * normalizedL2On Q
              (fun x => u0 x - volumeAverage Q u0)) +
            ENNReal.ofReal ((3 : ℝ) ^ (-(5 / 8 : ℝ) * (k : ℝ))) *
              Blocksetup.blockFractionalSeminorm 0 k (fun x => u0 x • basisVec (⟨0, by
                have hd : d ≠ 0 := NeZero.ne d
                omega⟩ : Fin d)) ≤ ENNReal.ofReal (C * D) ∧
          ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (k : ℝ))) *
            Blocksetup.blockFractionalSeminorm 0 k g ≤ ENNReal.ofReal (C * η * D)

/-- The statement of `l.block.good`(tail) (`sections/06-rate.tex:132–136`). The failure probability
retains the two Gaussian tail contributions. -/
@[expose] def blockGoodTailStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (cstar : ℝ), 2 ≤ d → 0 < cstar →
    ∃ C c csg gamma0 : ℝ, 0 < C ∧ 0 < c ∧ 0 < csg ∧ 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
    ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
    Energy.IsActiveEnergyBlock gamma cstar ν 1 m c1 h0 →
    ∀ η : ℝ, 0 < η → η ≤ 1 →
      let h := Blocks.blockWidth c1 gamma
      let ρ := Compare.comparisonRadius (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension
      P.toMeasure (blockGoodEvent P hP ν m h h0 ρ η)ᶜ ≤
        ENNReal.ofReal (C * Real.exp (-c * η ^ (2 : ℕ) / gamma) +
          Real.exp 1 * Real.exp (-csg * ρ ^ (2 : ℕ) / (c1 * Real.sqrt gamma)))

end SpontaneousStochasticity.Interfaces.Energygood
