module

public import SpontaneousStochasticity.LocalBlock.ChildGood
public import SpontaneousStochasticity.LocalBlock.CoarseTail
import all SpontaneousStochasticity.LocalBlock.CellTests

/-! # Failure probabilities for the finite good-cell tests -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization CoarseObservables
open Homogenization.Book.Ch02
open Holderlocal Cellprob CutoffRegularity
open Interfaces.Common
open scoped ENNReal

/-- Each coarse test fails with the cutoff tail. For ellipticity the
union accounts for both orientations. -/
theorem localBlock_goodCoarseSets_tail (d : ℕ) [NeZero d] (cstar δ : ℝ)
    (hcs : 0 < cstar) (hδ : 0 < δ) :
    ∃ γ₀ cδ cΛ : ℝ, 0 < γ₀ ∧ 0 < cδ ∧ 0 < cΛ ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (ℓ : ℕ) (z : Vec d)
        (W : Set (Vec d)) [CompactSpace (closure W)]
        (hW : openCube z ((3 : ℝ) ^ (m + ℓ)) ⊆ W),
        let j := m + (ℓ : ℤ)
        let σ := effectiveDiffusivity P hP m ν
        P.toMeasure.real (localBlock_goodDefectSet W j z hW m ν σ δ)ᶜ ≤
          4 * Real.exp 1 * (3 : ℝ) ^ (d * ℓ) * Real.exp (-cδ / γ) ∧
        P.toMeasure.real (localBlock_goodEllipticitySet W j z hW m ν σ 40)ᶜ ≤
          8 * Real.exp 1 * (3 : ℝ) ^ (d * ℓ) * Real.exp (-cΛ / γ) := by
  obtain ⟨γ₀, cδ, cΛ, hg, hd, hΛ, htail⟩ :=
    localBlock_parentCoarseTests_tail d cstar δ hcs hδ
  refine ⟨γ₀, cδ, cΛ, hg, hd, hΛ, ?_⟩
  intro γ hγ hsmall P hP ν m ℓ z W inst hW j σ
  let Q := originCube d j
  let : CompactSpace (closure (openCubeSet Q)) := isCompact_iff_compactSpace.1
    (cutoff_isCompact_closure_openCubeSet Q)
  let : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
    (isBoundedDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  let a := fun b ω => cellCompactCoeffFamily Q ν (localBlock_parentSkew W j z hW m b ω)
  let E (b : Bool) : Set (ShellSequence d) := {ω |
    40 < σ.1 * (lambdaSq Q (1 / 32) (.finite 1) (a b ω))⁻¹ ∨
      40 < σ.1⁻¹ * LambdaSq Q (1 / 32) (.finite 1) (a b ω)}
  have he (b : Bool) : P.toMeasure.real (E b) ≤
      4 * Real.exp 1 * (3 : ℝ) ^ (d * ℓ) * Real.exp (-cΛ / γ) :=
    (htail hγ hsmall hP ν m ℓ z b W hW).2
  constructor
  · have hh : (localBlock_goodDefectSet W j z hW m ν σ δ)ᶜ =
        {ω | δ < HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
          (a false ω) (scalarMatrix σ.1)} := by
      ext ω
      simp only [Set.mem_compl_iff, localBlock_goodDefectSet, Set.mem_ofPred_eq,
        not_le, Q, a]
    rw [hh]
    exact (htail hγ hsmall hP ν m ℓ z false W hW).1
  · have hh : (localBlock_goodEllipticitySet W j z hW m ν σ 40)ᶜ = E false ∪ E true := by
      ext ω
      simp only [Set.mem_compl_iff, localBlock_goodEllipticitySet, Set.mem_ofPred_eq,
        Set.mem_union, Bool.forall_bool, not_and_or, not_le, Q, E, a]
    rw [hh]
    exact ((measureReal_union_le _ _).trans (add_le_add (he false) (he true))).trans_eq (by ring)

/-- The tile-depth maximum pays only the finite number of tiles in its
failure probability. The individual exponential factor uses the depth
threshold in sections/05-contraction.tex:482. -/
theorem localBlock_goodTileDepth_tail (d : ℕ) [NeZero d] (cstar Creg : ℝ)
    (hreg : isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d),
        P.toMeasure.real {ω | 2 < holderTileDepthFactor hP ν Creg m z ω} ≤
          (Fintype.card (HolderTiles d m) : ℝ) * (Creg * Real.exp (Creg ^ 2) *
            Real.exp (-(Real.log 2 / Real.log 3) / Real.sqrt γ)) := by
  obtain ⟨γ₀, hg, hgle, htail⟩ := localBlock_depthTest_tail d cstar Creg hreg
  refine ⟨γ₀, hg, hgle, ?_⟩
  intro γ hγ hsmall P hP ν m z
  have hC : 0 < Creg := by
    obtain ⟨_, _, _, _, _, hC, _⟩ := hreg
    exact zero_lt_one.trans_le hC
  let β := Creg * Real.sqrt γ
  have hβ : 0 < β := mul_pos hC (Real.sqrt_pos.mpr hγ)
  let E (l : HolderTiles d m) : Set (ShellSequence d) := {ω |
    (localBlock_depthCutoff β : ℕ∞) <
      localCutoffDepth hP ν (1 - β) Creg m m (holderTileCenter z l) ω}
  have heq : {ω | 2 < holderTileDepthFactor hP ν Creg m z ω} = ⋃ l, E l := by
    ext ω
    have h := localBlock_holderTileDepthFactor_le_two_iff hP ν Creg hβ m z ω
    dsimp only at h
    rw [Set.mem_ofPred_eq, ← not_le, h, not_forall, Set.mem_iUnion]
    exact exists_congr fun _ => not_le
  rw [heq]
  refine (measureReal_iUnion_fintype_le E).trans ?_
  calc
    _ ≤ ∑ _ : HolderTiles d m, Creg * Real.exp (Creg ^ 2) *
          Real.exp (-(Real.log 2 / Real.log 3) / Real.sqrt γ) := by
      apply Finset.sum_le_sum
      intro l _
      have h := htail hγ hsmall hP ν m (holderTileCenter z l)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end SpontaneousStochasticity.LocalBlock
