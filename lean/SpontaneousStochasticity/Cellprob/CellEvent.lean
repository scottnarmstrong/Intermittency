module

public import SpontaneousStochasticity.Cellprob.CellEventMoments
public import SpontaneousStochasticity.Cellprob.IntervalBounds
import SpontaneousStochasticity.Cellprob.CostExponent
import SpontaneousStochasticity.Cellprob.FactorMeasurable
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # A single measurable event for the cell factors -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 MeasureTheory Filter
open scoped ENNReal

private theorem measurable_goodDyadicFactors {X : Type*} [MeasurableSpace X]
    (K : ℕ → X → ℝ≥0∞) (C : ℚ → ℕ → X → ℝ≥0∞)
    (hK : ∀ i, Measurable (K i)) (hC : ∀ q i, Measurable (C q i)) :
    Measurable (fun j => (∀ i, K i j < ⊤) ∧ liminf (fun i => K i j) atTop < ⊤ ∧
      (⨆ i : ℕ, K i j / (1 + (i : ℝ≥0∞)) ^ (2 : ℕ)) < ⊤ ∧
      (∀ q : ℚ, 0 < q → liminf (fun i => C q i j) atTop < ⊤)) := by
  have hf : Measurable (fun j => ∀ i, K i j < ⊤) :=
    Measurable.forall fun i => measurableSet_setOfPred.1 (measurableSet_lt (hK i) measurable_const)
  have hl : Measurable (fun j => liminf (fun i => K i j) atTop < ⊤) :=
    measurableSet_setOfPred.1 (measurableSet_lt (Measurable.liminf hK) measurable_const)
  have hs : Measurable (fun j => (⨆ i : ℕ, K i j / (1 + (i : ℝ≥0∞)) ^ (2 : ℕ)) < ⊤) :=
    measurableSet_setOfPred.1 (measurableSet_lt
      (Measurable.iSup fun i => (hK i).div measurable_const) measurable_const)
  have hq : Measurable (fun j => ∀ q : ℚ, 0 < q → liminf (fun i => C q i j) atTop < ⊤) :=
    Measurable.forall fun q => measurable_const.imp
      (measurableSet_setOfPred.1 (measurableSet_lt (Measurable.liminf (hC q)) measurable_const))
  exact hf.and (hl.and (hs.and hq))

/-- The probability-one cell event, simultaneously over all nonnegative
top scales. Each exponent uses the same event, via rational increments. -/
theorem cellprob_cellEvent (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (gamma0 : ℝ) (_hgamma0 : 0 < gamma0) (hgamma0Small : gamma0 ≤ 1 / 32),
      ∀ (gamma : ℝ) (hg : 0 < gamma) (hsmall : gamma ≤ gamma0)
        (P : ProbabilityMeasure (ShellSequence d)) (_hP : ShellLaw d gamma cstar P),
        ∃ A : Set (OmegaReg d gamma), MeasurableSet A ∧
          Measure.comap Subtype.val P.toMeasure A = 1 ∧
          ∀ j ∈ A, ∀ M : ℕ,
            let hγ := ⟨hg, hsmall.trans hgamma0Small⟩
            let Q := originCube d (M : ℤ)
            (∀ i, cellDyadicFactor hγ j Q i < ⊤) ∧
              liminf (cellDyadicFactor hγ j Q) atTop < ⊤ ∧
              (⨆ i : ℕ, cellDyadicFactor hγ j Q i / (1 + (i : ℝ≥0∞)) ^ (2 : ℕ)) < ⊤ ∧
              (∀ eta : ℝ, 0 < eta →
                liminf (fun i => cellCostFactor hγ j Q (cellDyadicViscosity i) eta) atTop < ⊤) ∧
              ∀ (i : ℕ) (nu : {v : ℝ // 0 < v}),
                (cellDyadicViscosity i).1 / 2 ≤ nu.1 → nu.1 ≤ (cellDyadicViscosity i).1 →
                ∀ (D : CellIndex Q) (reverse : Bool),
                  let U := cubeDomain D.2.1
                  let r := cubeScaleFactor D.2.1
                  let a := Cellpair.anchoredCellCoeff hγ j U nu reverse
                  let K := (cellDyadicFactor hγ j Q i).toReal
                  (d : ℝ) ^ 2 * ‖HilbertBlockVec.applyBlockMat (Book.Ch02.coarseBlockMatrix U a)‖ ≤
                    K * r ^ (-1 / 2 : ℝ) ∧
                  max (matrixNorm (Book.Ch02.sigmaStarInvCoarse U
                    (Cellpair.anchoredCellCoeff hγ j U nu false)))
                    (matrixNorm (Book.Ch02.sigmaStarInvCoarse U
                      (Cellpair.anchoredCellCoeff hγ j U nu true))) ≤
                    K * r ^ (-(5 * gamma / 4)) := by
  obtain ⟨g₀, hg₀, hs, hroot⟩ := cellprob_ae_root_dyadic_bounds d hd cstar hcstar
  refine ⟨g₀, hg₀, hs, ?_⟩
  intro gamma hg hsmall P hP
  let hγ : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg, hsmall.trans hs⟩
  let mu := Measure.comap (Subtype.val : OmegaReg d gamma → ShellSequence d) P.toMeasure
  let : IsProbabilityMeasure mu := cellprob_isProbabilityMeasure_regular P hP
  let K (M i : ℕ) (j : OmegaReg d gamma) := cellDyadicFactor hγ j (originCube d (M : ℤ)) i
  let C (M i : ℕ) (q : ℚ) (j : OmegaReg d gamma) :=
    cellCostFactor hγ j (originCube d (M : ℤ)) (cellDyadicViscosity i) q
  let A : Set (OmegaReg d gamma) := { j | ∀ M : ℕ,
    (∀ i, K M i j < ⊤) ∧ liminf (fun i => K M i j) atTop < ⊤ ∧
      (⨆ i : ℕ, K M i j / (1 + (i : ℝ≥0∞)) ^ (2 : ℕ)) < ⊤ ∧
      (∀ q : ℚ, 0 < q → liminf (fun i => C M i q j) atTop < ⊤) }
  have hK (M i : ℕ) : Measurable (K M i) := measurable_cellDyadicFactor hγ _ _
  have hC (M i : ℕ) (q : ℚ) : Measurable (C M i q) := measurable_cellCostFactor hγ _ _ _
  have hA : MeasurableSet A :=
    (Measurable.forall (fun M => measurable_goodDyadicFactors (K M) (fun q i => C M i q)
      (hK M) (fun q i => hC M i q))).setOf
  have hae : A ∈ ae mu :=
    ae_all_iff.2 (fun (M : ℕ) => hroot gamma hg hsmall P hP M)
  refine ⟨A, hA, (mem_ae_iff_prob_eq_one hA).1 hae, ?_⟩
  intro j hj M
  change ∀ M : ℕ, _ at hj
  have H := hj M
  have hscale : 0 ≤ (originCube d (M : ℤ)).scale := by
    change 0 ≤ (M : ℤ)
    exact Int.natCast_nonneg _
  refine ⟨H.1, H.2.1, H.2.2.1, fun _ hη =>
    cellCostFactor_liminf_lt_top_of_rat hγ j _ hscale H.2.2.2 hη, ?_⟩
  intro i nu hlo hhi D reverse
  let hb := cellBounds_of_finite_dyadicFactor hγ j _ i (H.1 i).ne nu hlo hhi D
  exact ⟨(hb reverse).1, max_le (hb false).2 (hb true).2⟩

/-- A finite liminf gives one increasing sequence of indices on which the
whole factor is bounded. -/
theorem cellprob_bounded_dyadic_subsequence {K : ℕ → ℝ≥0∞}
    (hK : liminf K atTop < ⊤) :
    ∃ (B : ℝ≥0∞) (u : ℕ → ℕ), B < ⊤ ∧ StrictMono u ∧ ∀ n, K (u n) ≤ B := by
  obtain ⟨B, hB, hBtop⟩ := exists_between hK
  have hfreq : ∃ᶠ i in atTop, K i < B :=
    frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le (x := ⊤) _ (fun _ => le_top)) hB
  obtain ⟨u, hu, hb⟩ := extraction_of_frequently_atTop hfreq
  exact ⟨B, u, hBtop, hu, fun n => (hb n).le⟩

end SpontaneousStochasticity.Cellprob
