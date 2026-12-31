module

public import SpontaneousStochasticity.LocalBlock.CoarseTests
public import SpontaneousStochasticity.LocalBlock.DepthTest

/-! # The raw defect, ellipticity and depth tests of a good cell -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization CoarseObservables
open Homogenization.Book.Ch02
open CutoffRegularity Cellprob
open scoped ENNReal

/-- The good defect test of sections/05-contraction.tex:474, using the
cutoff on the parent window. -/
noncomputable def localBlock_goodDefectSet {d : ℕ} [NeZero d]
    (W : Set (Vec d)) [CompactSpace (closure W)]
    (j : ℤ) (z : Vec d) (hW : openCube z ((3 : ℝ) ^ j) ⊆ W)
    (m : ℤ) (ν σ : {r : ℝ // 0 < r}) (δ : ℝ) : Set (ShellSequence d) := by
  let Q := originCube d j
  let : CompactSpace (closure (openCubeSet Q)) :=
    isCompact_iff_compactSpace.1 (cutoff_isCompact_closure_openCubeSet Q)
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  exact {ω | HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
    (cellCompactCoeffFamily Q ν (localBlock_parentSkew W j z hW m false ω))
    (scalarMatrix σ.1) ≤ δ}

/-- The two normalized good ellipticity tests in both orientations at
sections/05-contraction.tex:475, using the cutoff on the parent window. -/
noncomputable def localBlock_goodEllipticitySet {d : ℕ} [NeZero d]
    (W : Set (Vec d)) [CompactSpace (closure W)]
    (j : ℤ) (z : Vec d) (hW : openCube z ((3 : ℝ) ^ j) ⊆ W)
    (m : ℤ) (ν σ : {r : ℝ // 0 < r}) (T : ℝ) : Set (ShellSequence d) := by
  let Q := originCube d j
  let : CompactSpace (closure (openCubeSet Q)) :=
    isCompact_iff_compactSpace.1 (cutoff_isCompact_closure_openCubeSet Q)
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  let a := fun adjoint ω => cellCompactCoeffFamily Q ν (localBlock_parentSkew W j z hW m adjoint ω)
  exact {ω | ∀ adjoint : Bool, σ.1 * (lambdaSq Q (1 / 32) (.finite 1) (a adjoint ω))⁻¹ ≤ T ∧
    σ.1⁻¹ * LambdaSq Q (1 / 32) (.finite 1) (a adjoint ω) ≤ T}

/-- The defect and ellipticity events are measurable on the same parent
sigma algebra, even when the tested cube is strictly smaller. -/
theorem localBlock_goodCoarseSets_measurable {d : ℕ} [NeZero d]
    (W : Set (Vec d)) [CompactSpace (closure W)] (hne : W.Nonempty)
    (j : ℤ) (z : Vec d) (hW : openCube z ((3 : ℝ) ^ j) ⊆ W)
    (m : ℤ) (ν σ : {r : ℝ // 0 < r}) (δ T : ℝ) :
    @MeasurableSet _ (Shell.lowerSigma m W) (localBlock_goodDefectSet W j z hW m ν σ δ) ∧
    @MeasurableSet _ (Shell.lowerSigma m W) (localBlock_goodEllipticitySet W j z hW m ν σ T) := by
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m W
  refine ⟨measurableSet_le (localBlock_parentCoarseTests_measurable W hne j z hW m false ν σ).1
    measurable_const, ?_⟩
  let Q := originCube d j
  let : CompactSpace (closure (openCubeSet Q)) :=
    isCompact_iff_compactSpace.1 (cutoff_isCompact_closure_openCubeSet Q)
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  let a := fun adjoint ω => cellCompactCoeffFamily Q ν (localBlock_parentSkew W j z hW m adjoint ω)
  have he : localBlock_goodEllipticitySet W j z hW m ν σ T = ⋂ adjoint : Bool,
    {ω | σ.1 * (lambdaSq Q (1 / 32) (.finite 1) (a adjoint ω))⁻¹ ≤ T} ∩
    {ω | σ.1⁻¹ * LambdaSq Q (1 / 32) (.finite 1) (a adjoint ω) ≤ T} := by
    ext ω
    simp [localBlock_goodEllipticitySet, Q, a]
  rw [he]
  refine MeasurableSet.iInter fun adjoint => ?_
  have h := (localBlock_parentCoarseTests_measurable W hne j z hW m adjoint ν σ).2
  exact (measurableSet_le h.1 measurable_const).inter
    (measurableSet_le h.2 measurable_const)

/-- The cutoff-scale depth test on a finite family of tile centers is
measurable on the common parent window. This uses exactly the local
depth from sections/05-contraction.tex:476. -/
theorem localBlock_goodDepthSet_measurable {d : ℕ} [NeZero d] {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (Creg : ℝ) (hC : 0 ≤ Creg)
    (hβ : Creg * Real.sqrt gamma < 1) (m : ℤ)
    (S : Finset (Vec d)) (W : Set (Vec d))
    (hW : ∀ y ∈ S, openCube y ((3 : ℝ) ^ m) ⊆ W) :
    let β := Creg * Real.sqrt gamma
    @MeasurableSet _ (Shell.lowerSigma m W)
      {ω | ∀ y ∈ S, localCutoffDepth hP ν (1 - β) Creg m m y ω ≤
        (localBlock_depthCutoff β : ℕ∞)} := by
  intro β
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m W
  classical
  rw [show {ω | ∀ y ∈ S, localCutoffDepth hP ν (1 - β) Creg m m y ω ≤
      (localBlock_depthCutoff β : ℕ∞)} =
      ⋂ y ∈ S, {ω | localCutoffDepth hP ν (1 - β) Creg m m y ω ≤
        (localBlock_depthCutoff β : ℕ∞)} by ext ω; simp]
  exact S.measurableSet_biInter fun y hy =>
    localBlock_depthTest_measurable hP ν Creg hC hβ m y W (hW y hy)

end SpontaneousStochasticity.LocalBlock
