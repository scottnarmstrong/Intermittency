module

public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Affine.Setup
public import SpontaneousStochasticity.Diffstat.Viscosity
public import SpontaneousStochasticity.Grad.AdjointField
public import SpontaneousStochasticity.Pairing.RandomScore

/-! # Mean pairing and uniform local norms for affine-trace Dirichlet potentials -/

public section

namespace SpontaneousStochasticity.Interfaces.Dirmean

open Algsuperdiff.Section4.Support Homogenization MeasureTheory
open scoped ENNReal InnerProductSpace

/-- Admissible cell sizes in sections/05-contraction.tex:399. -/
noncomputable abbrev dirichletCellMinScale (d : ℕ) : ℤ :=
  ⌈Real.log (Real.sqrt (d : ℝ)) / Real.log 3⌉ + 2

/-- The nonnegative smooth partition bump of sections/05-contraction.tex:399.
The lattice translates use the spacing of the cell partition. -/
@[expose] def isDirichletCellBump {d : ℕ} (j : ℤ) (C : ℝ) (ψ : Vec d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧
  HasCompactSupport ψ ∧
  tsupport ψ ⊆ openCube 0 ((2 / 3) * (3 : ℝ) ^ j) ∧
  (∀ x, 0 ≤ ψ x) ∧
  (∀ x : Vec d, (∑' l : Fin d → ℤ,
    ψ (x - ((3 : ℝ) ^ (j - 1)) • (fun i => (l i : ℝ)))) = 1) ∧
  (⨆ x : Vec d, ENNReal.ofReal |ψ x|) +
    ENNReal.ofReal ((3 : ℝ) ^ j) * (⨆ x : Vec d, ENNReal.ofReal
      ‖HilbertVec.ofVec (fun i => fderiv ℝ ψ x (basisVec i))‖) ≤ ENNReal.ofReal C

/-- The affine-trace harmonic potential of sections/05-contraction.tex:399,
written on H¹ representatives. Its underlying class is
`Affine.affineDirichletValue` by `Affine.affine_dirichlet_value_has_lift`
and uniqueness of the weak Dirichlet problem. -/
@[expose] def isDirichletCellPotential {d : ℕ} (Q : Set (Vec d))
    (A : CoeffField d) (e : Vec d) (w : H1Function Q) : Prop :=
  (∃ h : H1Function Q, (∀ x, h.toFun x = vecDot e x) ∧ (∀ x, h.grad x = e) ∧
    HasZeroTraceDifferenceOn Q w h) ∧ IsDivFormWeakSolutionOn A Q w 0

/-- The unique affine-trace Dirichlet potential as an equivalence class,
sections/05-contraction.tex:399. -/
@[expose] def dirichletCellPotentialExistsUniqueStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (n : ℤ) (ν upper : ℝ), 0 < ν →
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
    ∀ A : CoeffField d, IsEllipticFieldOn ν upper Q A →
    ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
    ∃! v : ScalarL2 Q, ∃ w : H1Function Q,
      w.toScalarL2 = v ∧ isDirichletCellPotential Q A e w

/-- The statement of `l.dirichlet.matrix.mean` (potentials) (`sections/05-contraction.tex:399`). The
cell bump has the specified average, and the affine-trace potential is unique as an H¹ class. -/
@[expose] def dirichletMatrixMeanPotentialsStmt : Prop :=
  (∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ m k : ℤ, dirichletCellMinScale d ≤ k →
      (∃ ψ : Vec d → ℝ, isDirichletCellBump (m + k) C ψ) ∧
      ∀ ψ : Vec d → ℝ, isDirichletCellBump (m + k) C ψ →
        volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ (m + k))) ψ = (3 : ℝ) ^ (-(d : ℤ))) ∧
  dirichletCellPotentialExistsUniqueStmt

/-- The least fixed-cutoff depth, including infinity, is unique
(sections/04-fixed-cutoff.tex:509–513). -/
@[expose] def dirichletFixedCutoffDepthExistsUniqueStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (m : ℤ) (αFC δFC : ℝ) (σ : Set.Ioi (0 : ℝ)),
    0 < αFC → 0 < δFC →
    ∀ (a : ShellSequence d → Homogenization.Book.Ch02.TriadicCoeffFamily d)
      (z : Vec d) (ω : ShellSequence d),
      ∃! X, Fixed.isFixedCutoffDepth a σ m αFC δFC z ω X

/-- The statement of `l.dirichlet.matrix.mean` (global energy)
(`sections/05-contraction.tex:424,428`). Full-cube energy and its restriction in the large-depth
case. -/
@[expose] def dirichletMatrixMeanGlobalEnergyStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (gamma cstar : ℝ), 0 < gamma → gamma ≤ 1 / 32 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m k : ℤ), dirichletCellMinScale d ≤ k →
    let n := m + k + 2
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
    let σ : ℝ := effectiveDiffusivity P hP m ν
    ∀ (ω : ShellSequence d) (adjoint : Bool) (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    let κ := Blocks.retainedShellSum m ∅ ∅ ω
    let A := fun x => Compare.comparisonOrient adjoint ((ν : ℝ) • (1 : Mat d) + κ x)
    ∀ w : H1Function Q, isDirichletCellPotential Q A e w →
    let family := Blocksetup.blockCenteredCoeffFamily ν 0 κ (Blocks.retainedShellSum_skew m ∅ ∅ ω) adjoint
    let Λ := Homogenization.Book.Ch02.LambdaSq (originCube d n) (1 / 32) (.finite 1) family
    let D := Energy.blockNormalizedEnergy ν σ Q w.grad
    σ * D ^ (2 : ℕ) = vecDot e (volumeAverageVec Q (fun x => matVecMul (A x) (w.grad x))) ∧
    D ^ (2 : ℕ) ≤ σ⁻¹ * Λ ∧
    ∀ z : Vec d, openCube z ((3 : ℝ) ^ (m + 2)) ⊆ Q →
      ∀ (αFC δFC : ℝ), 0 < αFC → 0 < δFC →
      ∀ (b0 : ℕ) (X0 : ℕ∞),
        let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
        Fixed.isFixedCutoffDepth (SpontaneousStochasticity.Defect.finiteRangeCoeffFamily hκ ν)
          (effectiveDiffusivity P hP m ν) m αFC δFC z ω X0 →
        let X := X0 + b0
        ((Int.toNat (n - m) : ℕ∞) ≤ max X 4) →
        ENNReal.ofReal (Energy.blockNormalizedEnergy ν σ
          (openCube z ((3 : ℝ) ^ (m + 2))) w.grad) ≤
          (⨆ q : ℕ, ⨆ _ : (q : ℕ∞) ≤ X, (3 : ℝ≥0∞) ^ ((d : ℝ) * (q : ℝ) / 2)) *
            ENNReal.ofReal (Real.sqrt (σ⁻¹ * Λ))

/-- The mean estimate with the source constants supplied explicitly.
The stationary pairing in `Diffstat.effectiveDiffusivity_hasDerivAt_energy`
is the viscosity derivative of the effective diffusivity. -/
@[expose] def dirichletMatrixMeanBound (d : ℕ) (cstar Creg αFC Cψ C4 gamma0 : ℝ) : Prop :=
  ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m k : ℤ), dirichletCellMinScale d ≤ k →
    let n := m + k + 2
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
    let U := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k))
    let σ : ℝ := effectiveDiffusivity P hP m ν
    let κ := fun ω => Blocks.retainedShellSum m ∅ ∅ ω
    let A := fun ω x => (ν : ℝ) • (1 : Mat d) + κ ω x
    ∀ ψ : Vec d → ℝ, isDirichletCellBump (m + k) Cψ ψ →
    ∀ i j : Fin d,
    let e := basisVec i
    let e' := basisVec j
    ∀ w wstar : ShellSequence d → H1Function Q,
      (∀ᵐ ω ∂P.toMeasure, isDirichletCellPotential Q (A ω) e (w ω) ∧
        isDirichletCellPotential Q (fun x => (A ω x).transpose) e' (wstar ω)) →
      let f := fun ω => (ν : ℝ) * volumeAverage U
        (fun x => ψ x * vecDot ((w ω).grad x) ((wstar ω).grad x))
      let hk := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
      let F := Diffstat.stationaryCorrection hP hk ν e
      let H := Diffstat.stationaryCorrection hP (Grad.stationarySkewField_neg hk) ν e
      let σderiv := ∫ ω, ⟪HilbertVec.ofVec e + F ω, HilbertVec.ofVec e + H ω⟫_ℝ ∂P.toMeasure
      Integrable f P.toMeasure ∧
      ENNReal.ofReal |(∫ ω, f ω ∂P.toMeasure) -
        (3 : ℝ) ^ (-(d : ℤ)) * vecDot e e' * (ν : ℝ) * σderiv| ≤
        ENNReal.ofReal (C4 * (3 : ℝ) ^ (-αFC * (k : ℝ)) * σ) *
          Pairing.localPairingFourthMoment hP Creg m ν

/-- The norm estimate using the same constant surface as the mean estimate. -/
@[expose] def dirichletHolderUniformBound (d : ℕ) (cstar Creg C4 gamma0 : ℝ) : Prop :=
  ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m k : ℤ), dirichletCellMinScale d ≤ k →
    let n := m + k + 2
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
    let σ : ℝ := effectiveDiffusivity P hP m ν
    let β := Creg * Real.sqrt gamma
    let κ := fun ω => Blocks.retainedShellSum m ∅ ∅ ω
    let A := fun ω x => (ν : ℝ) • (1 : Mat d) + κ ω x
    ∀ (i : Fin d) (adjoint : Bool),
    ∀ w : ShellSequence d → H1Function Q,
      (∀ᵐ ω ∂P.toMeasure, isDirichletCellPotential Q
        (fun x => Compare.comparisonOrient adjoint (A ω x)) (basisVec i) (w ω)) →
    ∀ l : Fin d → ℤ,
      let z : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
      (openCube z ((3 : ℝ) ^ m) ∩ openCube 0 ((2 / 3) * (3 : ℝ) ^ (m + k))).Nonempty →
      let U := openCube z ((3 : ℝ) ^ (m + 1))
      ∃ v : ShellSequence d → Vec d → ℝ,
        (∀ᵐ ω ∂P.toMeasure, v ω =ᵐ[volume.restrict Q] (w ω).toFun) ∧
        let N := fun ω => Pairing.holderPairNorm m β σ U (v ω) 0
        AEMeasurable N P.toMeasure ∧
        (∫⁻ ω, (N ω) ^ (16 / 3 : ℝ) ∂P.toMeasure) ^ (3 / 16 : ℝ) ≤ ENNReal.ofReal C4

/-- The statement of `e.dirichlet.matrix.mean` (`sections/05-contraction.tex:404–410`). The mean
matrix pairing differs from the viscosity derivative by the cutoff-scale error. -/
@[expose] def dirichletMatrixMeanStmt : Prop :=
  ∀ (d : ℕ) (cstar Cψ : ℝ) (hd : 2 ≤ d), 0 < cstar → 0 < Cψ →
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∃ αFC C4 gamma0 : ℝ,
      0 < αFC ∧ αFC ≤ 1 / 4 ∧ 0 < C4 ∧ 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
      dirichletMatrixMeanBound d cstar Creg αFC Cψ C4 gamma0

/-- The statement of `e.dirichlet.holder.uniform` (`sections/05-contraction.tex:411–415`). The local
pair norm of either Dirichlet potential has a uniform order-16/3 moment. -/
@[expose] def dirichletHolderUniformStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d), 0 < cstar →
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∃ C4 gamma0 : ℝ,
      0 < C4 ∧ 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
      dirichletHolderUniformBound d cstar Creg C4 gamma0

/-- Joint constant form of sections/05-contraction.tex:406–415.
Both bounds use the same C4 and the same regularity exponent. -/
@[expose] def dirichletMatrixMeanAndHolderStmt : Prop :=
  ∀ (d : ℕ) (cstar Cψ : ℝ) (hd : 2 ≤ d), 0 < cstar → 0 < Cψ →
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∃ αFC C4 gamma0 : ℝ,
      0 < αFC ∧ αFC ≤ 1 / 4 ∧ 0 < C4 ∧ 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
      Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
      dirichletMatrixMeanBound d cstar Creg αFC Cψ C4 gamma0 ∧
      dirichletHolderUniformBound d cstar Creg C4 gamma0

end SpontaneousStochasticity.Interfaces.Dirmean
