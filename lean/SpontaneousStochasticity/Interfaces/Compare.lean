module

public import SpontaneousStochasticity.EuclideanProjection.Extension
public import SpontaneousStochasticity.CoarseObservables.Model
public import SpontaneousStochasticity.Blocks.Fields
public import SpontaneousStochasticity.Blocks.FieldClass
public import SpontaneousStochasticity.EuclideanProjection.Exhaustion
public import SpontaneousStochasticity.Grad.PotentialSpace
public import SpontaneousStochasticity.Frozen.Defs.TriadicCube
public import SpontaneousStochasticity.Shell.Restrictions

/-! # Clipped comparison fields and their stationary inverse -/

public section

namespace SpontaneousStochasticity.Interfaces.Compare

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.Elementwise

/-- Block width and omission range from sections/04-fixed-cutoff.tex:131. -/
@[expose] def IsComparisonBlock (gamma c1 : ℝ) (h0 : ℤ) : Prop :=
  0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 ∧
    0 < c1 ∧ c1 ≤ 1 ∧ 4 ≤ Blocks.blockWidth c1 gamma ∧
    1 ≤ h0 ∧ 4 * h0 ≤ Blocks.blockWidth c1 gamma

/-- Admissible Calderón–Zygmund bounds from sections/04-fixed-cutoff.tex:733–735
and :752. The order-64 constant is the Euclidean operator norm, which
bounds the admissible constants at lower orders. -/
@[expose] def IsComparisonCZ (d : ℕ) (hd : 2 ≤ d) (C : ℝ → ℝ) : Prop :=
  C 64 = ‖EuclideanProjection.euclideanGradientProjection64 hd‖ ∧
  ∀ p : ℝ, 2 ≤ p → p ≤ 64 →
    0 < C p ∧ C p ≤ C 64 ∧
    ∀ f : EuclideanProjection.SpatialVectorL2 d,
      MemLp (f : Vec d → HilbertVec d) (ENNReal.ofReal p) volume →
      MemLp (EuclideanProjection.euclideanGradientProjection d f : Vec d → HilbertVec d)
        (ENNReal.ofReal p) volume ∧
      eLpNorm (EuclideanProjection.euclideanGradientProjection d f : Vec d → HilbertVec d)
        (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C p) * eLpNorm (f : Vec d → HilbertVec d) (ENNReal.ofReal p) volume

/-- The smooth clipping bump of sections/04-fixed-cutoff.tex:759. -/
@[expose] def IsComparisonBump (ψ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) ψ (Set.Ici 0) ∧
  (∀ t ≥ 0, ψ t ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ψ t = 1) ∧
  (∀ t ≥ 1, ψ t = 0)

/-- Clipping radius, sections/04-fixed-cutoff.tex:763. -/
@[expose] noncomputable def comparisonRadius {d : ℕ} (hd : 2 ≤ d) : ℝ :=
  min (1 / 10) (1 / (4 * ‖EuclideanProjection.euclideanGradientProjection64 hd‖))

/-- Radial clipping, sections/04-fixed-cutoff.tex:763. -/
@[expose] noncomputable def clippedComparisonSkew {d : ℕ} (hd : 2 ≤ d) (ψ : ℝ → ℝ)
    (B : ShellSequence d → Vec d → Mat d) (ω : ShellSequence d) (x : Vec d) : Mat d :=
  ψ (matrixFrobeniusNorm (B ω x) / comparisonRadius hd) • B ω x

/-- The comparison coefficient at viscosity s, sections/04-fixed-cutoff.tex:764. -/
@[expose] noncomputable def comparisonCoefficient {d : ℕ} (s σ : ℝ)
    (Btr : ShellSequence d → Vec d → Mat d) (ω : ShellSequence d) (x : Vec d) : Mat d :=
  s • (1 : Mat d) + σ • Btr ω x

/-- Upper-block variance, sections/04-fixed-cutoff.tex:764. -/
@[expose] noncomputable def comparisonVariance (gamma cstar σ : ℝ) (m h h0 : ℤ) : ℝ :=
  cstar * Real.log 3 * σ⁻¹ ^ (2 : ℕ) *
    ∑ k ∈ Finset.Ioc (m + h0) (m + h), (3 : ℝ) ^ (2 * gamma * (k : ℝ))

/-- The statement of `e.comparison.field.def` (`sections/04-fixed-cutoff.tex:759–766`). The literal comparison
formulas. -/
@[expose] def comparisonFieldDefStmt : Prop :=
  ∀ (d : ℕ) (gamma cstar c1 : ℝ) (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
    IsComparisonBlock gamma c1 h0 →
    ∀ ψ, IsComparisonBump ψ →
    ∀ s : ℝ, 0 < s →
    let h := Blocks.blockWidth c1 gamma
    let σ : ℝ := effectiveDiffusivity P hP m ν
    let B := Blocks.normalizedUpperBlock P hP ν m h h0
    let ρ := comparisonRadius (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension
    let Btr := clippedComparisonSkew (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension ψ B
    (∀ ω x, B ω x = σ⁻¹ • Algsuperdiff.Section3.Cutoff.finiteShellIncrement
      ω (m + h0) (m + h) x) ∧
    ρ = min (1 / 10) (1 / (4 * ‖EuclideanProjection.euclideanGradientProjection64
      (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension‖)) ∧
    (∀ ω x, Btr ω x = ψ (matrixFrobeniusNorm (B ω x) / ρ) • B ω x) ∧
    (∀ ω x, comparisonCoefficient s σ Btr ω x = s • (1 : Mat d) + σ • Btr ω x) ∧
    comparisonVariance gamma cstar σ m h h0 = cstar * Real.log 3 * σ⁻¹ ^ (2 : ℕ) *
      (∑ k ∈ Finset.Ioc (m + h0) (m + h), (3 : ℝ) ^ (2 * gamma * (k : ℝ))) ∧
    ∃ Bψ : ℝ, 0 ≤ Bψ ∧ ∀ t ≥ 0,
      |derivWithin ψ (Set.Ici 0) t| ≤ Bψ ∧
      |derivWithin (derivWithin ψ (Set.Ici 0)) (Set.Ici 0) t| ≤ Bψ

/-- Sigma algebra of the upper shells, sections/04-fixed-cutoff.tex:767. -/
noncomputable abbrev comparisonUpperSigma (d : ℕ) (m h h0 : ℤ) :
    MeasurableSpace (ShellSequence d) :=
  Shell.restrictionSigma (Set.Ioc (m + h0) (m + h)) Set.univ

/-- The statement of `p.comparison.field` (properties) (`sections/04-fixed-cutoff.tex:767`). Clipping
preserves skewness, regularity, locality, stationarity and symmetries. -/
@[expose] def comparisonFieldPropertiesStmt : Prop :=
  ∀ (d : ℕ) (gamma cstar c1 : ℝ) (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
    IsComparisonBlock gamma c1 h0 →
    ∀ ψ, IsComparisonBump ψ →
    let h := Blocks.blockWidth c1 gamma
    let B := Blocks.normalizedUpperBlock P hP ν m h h0
    let ρ := comparisonRadius (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension
    let Btr := clippedComparisonSkew (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension ψ B
    (∀ ω, Continuous (Btr ω)) ∧
    (∀ ω x, (Btr ω x).transpose = -Btr ω x ∧ matrixFrobeniusNorm (Btr ω x) ≤ ρ) ∧
    P.toMeasure (OmegaReg d gamma) = 1 ∧
    (∀ ω ∈ OmegaReg d gamma, ContDiff ℝ 2 (B ω) ∧ ContDiff ℝ 2 (Btr ω)) ∧
    (@Measurable _ _ (comparisonUpperSigma d m h h0) MeasurableSpace.pi Btr) ∧
    (∀ y ω x, Btr (ShellField.translateSequence y ω) x = Btr ω (x + y)) ∧
    Blocks.skewFieldLaw P (fun ω x => -Btr ω x) = Blocks.skewFieldLaw P Btr ∧
    (∀ R : Mat d, IsSignedPermutationMatrix R →
      Blocks.skewFieldLaw P (fun ω x => R.transpose * Btr ω (matVecMul R x) * R) =
        Blocks.skewFieldLaw P Btr)

/-- The statement of `p.comparison.field` (variance) (`sections/04-fixed-cutoff.tex:767`). Projected
upper-shell variance. -/
@[expose] def comparisonFieldVarianceStmt : Prop :=
  ∀ (d : ℕ) (gamma cstar c1 : ℝ) (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
    IsComparisonBlock gamma c1 h0 →
    ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
    let h := Blocks.blockWidth c1 gamma
    let B := Blocks.normalizedUpperBlock P hP ν m h h0
    let f := fun ω => HilbertVec.ofVec (matVecMul (B ω 0) e)
    ∃ hf : MemLp f 2 P.toMeasure,
      let R := (Grad.shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).orthogonalProjectionOnto
      comparisonVariance gamma cstar (effectiveDiffusivity P hP m ν) m h h0 =
        ‖R (hf.toLp f)‖ ^ (2 : ℕ)

/-- Two orientations of the skew term (false for forward, true for adjoint). -/
@[expose] def comparisonOrient {d : ℕ} (adjoint : Bool) (B : Mat d) : Mat d :=
  if adjoint then B.transpose else B

/-- The stationary weak equation from sections/04-fixed-cutoff.tex:769 and its
normalized form at general viscosity in :727. -/
@[expose] def isComparisonStationarySolution {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    (Btr : ShellSequence d → Vec d → Mat d) (t : ℝ) (adjoint : Bool)
    (H V : Lp (HilbertVec d) 2 P.toMeasure) : Prop :=
  let pot := Grad.shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩
  V ∈ pot ∧ ∀ W ∈ pot,
    (∫ ω, ⟪HilbertVec.ofVec (matVecMul (t • (1 : Mat d) + comparisonOrient adjoint (Btr ω 0))
      (V ω).toVec) + H ω, W ω⟫_ℝ ∂P.toMeasure) = 0

/-- The statement of `p.comparison.field` (stationary equation) (`sections/04-fixed-cutoff.tex:769`). The
slope-e equation at the reference viscosity. -/
@[expose] def comparisonFieldStationaryEquationStmt : Prop :=
  ∀ (d : ℕ) (gamma cstar c1 : ℝ) (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
    IsComparisonBlock gamma c1 h0 →
    ∀ ψ, IsComparisonBump ψ →
    ∀ adjoint (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    let h := Blocks.blockWidth c1 gamma
    let Btr := clippedComparisonSkew (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension ψ
      (Blocks.normalizedUpperBlock P hP ν m h h0)
    let σ : ℝ := effectiveDiffusivity P hP m ν
    let a := fun ω => σ • (1 : Mat d) + σ • comparisonOrient adjoint (Btr ω 0)
    let H := fun ω => HilbertVec.ofVec (matVecMul (comparisonOrient adjoint (Btr ω 0)) e)
    (∃! F, Grad.IsShellStationaryGradient P a e F) ∧
    ∃ hH : MemLp H 2 P.toMeasure, ∀ F : Lp (HilbertVec d) 2 P.toMeasure,
      Grad.IsShellStationaryGradient P a e F ↔
        isComparisonStationarySolution P Btr 1 adjoint (hH.toLp H) F

/-- The inverse and its locality for a specified block and bump. -/
@[expose] def comparisonInverse {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    (C : ℝ → ℝ) (m h h0 : ℤ) (Btr : ShellSequence d → Vec d → Mat d) : Prop :=
  ∀ (adjoint : Bool) (p : ℝ), 2 ≤ p → p ≤ 64 →
    ∀ H : Lp (HilbertVec d) 2 P.toMeasure,
      MemLp (H : ShellSequence d → HilbertVec d) (ENNReal.ofReal p) P.toMeasure →
      (∃! V, isComparisonStationarySolution P Btr 1 adjoint H V) ∧
      ∀ V, isComparisonStationarySolution P Btr 1 adjoint H V →
        MemLp (V : ShellSequence d → HilbertVec d) (ENNReal.ofReal p) P.toMeasure ∧
        eLpNorm V (ENNReal.ofReal p) P.toMeasure ≤
          ENNReal.ofReal ((4 / 3) * C p) * eLpNorm H (ENNReal.ofReal p) P.toMeasure ∧
        let Hfun : ShellSequence d → HilbertVec d := H
        let Vfun : ShellSequence d → HilbertVec d := V
        let μ := P.toMeasure
        ∀ G : MeasurableSpace (ShellSequence d), G ≤ MeasurableSpace.pi →
          comparisonUpperSigma d m h h0 ≤ G →
          (∀ y : Vec d, @Measurable _ _ G G (ShellField.translateSequence y)) →
          @AEStronglyMeasurable _ _ _ G MeasurableSpace.pi Hfun μ →
          @AEStronglyMeasurable _ _ _ G MeasurableSpace.pi Vfun μ

/-- The statement of `p.comparison.field`(i) (`sections/04-fixed-cutoff.tex:773–775`). The stationary inverse. -/
@[expose] def comparisonFieldIStmt : Prop :=
  ∀ (d : ℕ) (gamma cstar c1 : ℝ) (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
    IsComparisonBlock gamma c1 h0 →
    ∀ (C : ℝ → ℝ), IsComparisonCZ d (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension C → ∀ ψ, IsComparisonBump ψ →
    let h := Blocks.blockWidth c1 gamma
    comparisonInverse P C m h h0
      (clippedComparisonSkew (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension ψ
        (Blocks.normalizedUpperBlock P hP ν m h h0))

/-- A stationary weak spatial Jacobian, with rows given by the weak gradients
of the components of the realization (sections/04-fixed-cutoff.tex:787–791). -/
@[expose] def isComparisonJacobian {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    (F : Lp (HilbertVec d) 2 P.toMeasure) (J : ShellSequence d → Mat d) : Prop :=
  ∀ᵐ ω ∂P.toMeasure, ∀ (M : ℕ+) (i : Fin d),
    HasWeakGradientOn (triadicCube d M : Set (Vec d))
      (fun x => (Grad.shellRealization F ω x).toVec i)
      (fun x => Grad.shellRealization J ω x i)

/-- The comparison gradient bounds for a specified block and bump. -/
@[expose] def comparisonGradientBounds {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    (gamma σ C : ℝ) (m h h0 : ℤ) (Btr : ShellSequence d → Vec d → Mat d) : Prop :=
  ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
    ∀ (adjoint : Bool) (F : Lp (HilbertVec d) 2 P.toMeasure),
      Grad.IsShellStationaryGradient P (fun ω =>
        σ • (1 : Mat d) + σ • comparisonOrient adjoint (Btr ω 0)) e F →
      MemLp (F : ShellSequence d → HilbertVec d) 64 P.toMeasure ∧
      eLpNorm F 64 P.toMeasure ≤ ENNReal.ofReal (1 / 3) ∧
      (∃ J, AEStronglyMeasurable J P.toMeasure ∧ isComparisonJacobian P F J ∧
        MemLp (fun ω => matrixFrobeniusNorm (J ω)) 32 P.toMeasure ∧
        eLpNorm (fun ω => matrixFrobeniusNorm (J ω)) 32 P.toMeasure ≤
          ENNReal.ofReal (C * Real.sqrt gamma * (3 : ℝ) ^ (-(m + h0)))) ∧
      (∃ f : ShellSequence d → HilbertVec d,
        @Measurable _ _ (comparisonUpperSigma d m h h0) _ f ∧
        f =ᵐ[P.toMeasure] (fun ω => HilbertVec.ofVec e + F ω) ∧
        Indep ((inferInstance : MeasurableSpace (HilbertVec d)).comap f)
          (Shell.lowerSigma m Set.univ) P.toMeasure)

/-- The clipping bounds for a specified block and bump. -/
@[expose] def comparisonTailBounds {d : ℕ} (P : ProbabilityMeasure (ShellSequence d))
    (gamma c1 ρ C csg : ℝ) (B Btr : ShellSequence d → Vec d → Mat d) : Prop :=
  ∀ p : ℝ, 1 ≤ p → p ≤ 64 →
    P.toMeasure {ω | ρ / 2 < matrixFrobeniusNorm (B ω 0)} ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (-csg * ρ ^ (2 : ℕ) / (c1 * Real.sqrt gamma))) ∧
    MemLp (fun ω => matrixFrobeniusNorm (Btr ω 0 - B ω 0)) (ENNReal.ofReal p) P.toMeasure ∧
    eLpNorm (fun ω => matrixFrobeniusNorm (Btr ω 0 - B ω 0)) (ENNReal.ofReal p) P.toMeasure ≤
      ENNReal.ofReal (C * Real.exp (-csg * ρ ^ (2 : ℕ) / (2 * p * c1 * Real.sqrt gamma)))

/-- The statement of `p.comparison.field`(ii) (`sections/04-fixed-cutoff.tex:776`). Moment and locality
bounds. -/
@[expose] def comparisonFieldIIStmt : Prop :=
  ∀ ψ, IsComparisonBump ψ →
  ∀ (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d), 0 < cstar →
    ∃ C gamma0 : ℝ, 0 < C ∧ 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
    ∀ (gamma c1 : ℝ), 0 < gamma → gamma ≤ gamma0 →
    ∀ (P : ProbabilityMeasure (ShellSequence d))
      (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
      IsComparisonBlock gamma c1 h0 →
      let h := Blocks.blockWidth c1 gamma
      comparisonGradientBounds P gamma (effectiveDiffusivity P hP m ν) C m h h0
        (clippedComparisonSkew hd ψ
          (Blocks.normalizedUpperBlock P hP ν m h h0))

/-- The statement of `e.comparison.tail` (`sections/04-fixed-cutoff.tex:777–781`). The two clipping tails. -/
@[expose] def comparisonTailStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d), 0 < cstar →
    ∃ C csg gamma0 : ℝ, 0 < C ∧ 0 < csg ∧ 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
    ∀ (gamma c1 : ℝ), 0 < gamma → gamma ≤ gamma0 →
    ∀ (P : ProbabilityMeasure (ShellSequence d))
      (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
      IsComparisonBlock gamma c1 h0 →
      ∀ ψ, IsComparisonBump ψ →
      let h := Blocks.blockWidth c1 gamma
      let B := Blocks.normalizedUpperBlock P hP ν m h h0
      let ρ := comparisonRadius hd
      comparisonTailBounds P gamma c1 ρ C csg B (clippedComparisonSkew hd ψ B)

/-- The statement of `p.comparison.field` (`sections/04-fixed-cutoff.tex:771–783`). The three clauses share
the constant C. -/
@[expose] def comparisonFieldStmt : Prop :=
  ∀ ψ, IsComparisonBump ψ →
  ∀ (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d), 0 < cstar →
    ∃ C csg gamma0 : ℝ, 0 < C ∧ 0 < csg ∧ 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
    ∀ (gamma c1 : ℝ), 0 < gamma → gamma ≤ gamma0 →
    ∀ (P : ProbabilityMeasure (ShellSequence d))
      (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
      IsComparisonBlock gamma c1 h0 →
      ∀ (CZ : ℝ → ℝ), IsComparisonCZ d hd CZ →
      let h := Blocks.blockWidth c1 gamma
      let B := Blocks.normalizedUpperBlock P hP ν m h h0
      let ρ := comparisonRadius hd
      let Btr := clippedComparisonSkew hd ψ B
      comparisonInverse P CZ m h h0 Btr ∧
      comparisonGradientBounds P gamma (effectiveDiffusivity P hP m ν) C m h h0 Btr ∧
      comparisonTailBounds P gamma c1 ρ C csg B Btr

end SpontaneousStochasticity.Interfaces.Compare
