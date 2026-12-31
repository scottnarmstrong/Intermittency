module

public import SpontaneousStochasticity.LocalBlock.UpperGauge
import all SpontaneousStochasticity.Blocks.DerivativeMoments
import all SpontaneousStochasticity.Blocks.DerivativeTails
import SpontaneousStochasticity.Blocks.MomentTools
import Homogenization.Probability.IndependentSums.GammaSigma.Operations
import Mathlib.MeasureTheory.Order.Lattice

/-! # The finite maximum of the fine upper-shell gauges -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization IndependentSums
open scoped ENNReal

/-- At the fine scale the maximum has a uniform moment when the logarithm
of the number of tests is of order `γ^(-1/2)`. The tail retains the
individual Gaussian exponent and pays the exact cardinality factor.
These are the maximum estimates used at
`sections/05-contraction.tex:456,463–466`. -/
theorem localBlock_upperMaximum (d : ℕ) (cstar L p : ℝ)
    (hcs : 0 < cstar) (hL : 0 < L) (hp : 1 ≤ p) :
    ∃ γ₀ C K : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧ 0 < K ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m h : ℤ), 0 < h → (h : ℝ) ≤ γ⁻¹ →
      ∀ (S : Finset (Vec d)) (hS : 2 ≤ S.card),
        Real.log (S.card : ℝ) * Real.sqrt γ ≤ L →
        let G := fun z ω => Blocks.blockDerivativeSize (m + 1) z
          (Blocks.normalizedUpperBlock P hP ν m h 0 ω)
        let X := fun ω => S.sup' (Finset.card_pos.mp (by omega)) (fun z => G z ω)
        @Measurable _ ℝ (Shell.upperSigma m) _ X ∧
        eLpNorm X (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal C ∧
        ∀ t : ℝ, 0 < t →
          P.toMeasure.real {ω | t < X ω} ≤
            (S.card : ℝ) * Real.exp 1 * Real.exp (-(t ^ 2 / (K * γ))) := by
  obtain ⟨γ₀, A, hg₀, hg₃₂, hA, ht⟩ := Blocks.normalized_upperBlock_derivative_tail d cstar hcs
  let C := gammaMomentConst 2 * Real.sqrt p * (3 * A * Real.sqrt (3 * L))
  have hC : 0 < C := by
    dsimp [C]
    have h₁ := gammaMomentConst_pos (by norm_num : (0 : ℝ) < 2)
    positivity
  refine ⟨γ₀, C, (3 * A) ^ 2, hg₀, hg₃₂, hC, by positivity, ?_⟩
  intro γ hγ hsmall P hP ν m h hh hcap S hSc hcard G X
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hgMeas (z : Vec d) : @Measurable _ ℝ (Shell.upperSigma m) _ (G z) :=
    localBlock_upperGauge_measurable P hP ν m h (m + 1) z
  have hXm : @Measurable _ ℝ (Shell.upperSigma m) _ X := by
    let : MeasurableSpace (ShellSequence d) := Shell.upperSigma m
    have he : X = S.sup' hS G := by
      funext ω
      rw [Finset.sup'_apply]
    rw [he]
    exact Finset.measurable_sup' hS fun z _ => hgMeas z
  let a := 3 * A * Real.sqrt γ
  have ha : 0 < a := by dsimp [a]; positivity
  have htG (z : Vec d) : IsBigOWith P.toMeasure (gammaSigma 2) (G z) a := by
    have hh := ht γ hγ hsmall P hP ν m 0 h (m + 1) le_rfl hh hcap (by omega) z
    rwa [show m + 1 - m - 0 = 1 by omega, zpow_one,
      show A * Real.sqrt γ * 3 = a by dsimp [a]; ring] at hh
  have hcardR : (1 : ℝ) < S.card := by exact_mod_cast (show 1 < S.card by omega)
  let aX := (3 * Real.log (S.card : ℝ)) ^ ((2 : ℝ)⁻¹) * a
  have haX : 0 < aX := by
    dsimp [aX]
    have hlog := Real.log_pos hcardR
    positivity
  have hXtail : IsBigOWith P.toMeasure (gammaSigma 2) X aX :=
    isBigOWith_gammaSigma_finset_sup' S hS (by norm_num) hSc (fun z _ => htG z)
  have hXa : Measurable X := hXm.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hX₀ (ω : ShellSequence d) : 0 ≤ X ω := by
    obtain ⟨z, hz⟩ := hS
    exact (Blocks.blockDerivativeSize_nonneg (m + 1) z _).trans (Finset.le_sup' (fun y => G y ω) hz)
  have hscale : aX ≤ 3 * A * Real.sqrt (3 * L) := by
    have hg₁ : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr (hsmall.trans (hg₃₂.trans (by norm_num)))
    have hlog : 0 ≤ Real.log (S.card : ℝ) := (Real.log_pos hcardR).le
    have hs : Real.log (S.card : ℝ) * γ ≤ L := by
      calc
        _ = (Real.log (S.card : ℝ) * Real.sqrt γ) * Real.sqrt γ := by
          rw [mul_assoc, Real.mul_self_sqrt hγ.le]
        _ ≤ L * 1 := mul_le_mul hcard hg₁ (Real.sqrt_nonneg _) hL.le
        _ = _ := mul_one _
    dsimp [aX, a]
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    calc
      _ = 3 * A * (Real.sqrt (3 * Real.log (S.card : ℝ)) * Real.sqrt γ) := by ring
      _ = 3 * A * Real.sqrt (3 * (Real.log (S.card : ℝ) * γ)) := by
        rw [← Real.sqrt_mul (by positivity), show (3 * Real.log (S.card : ℝ)) * γ =
          3 * (Real.log (S.card : ℝ) * γ) from mul_assoc _ _ _]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hs])) (by positivity)
  refine ⟨hXm, (Blocks.eLpNorm_le_of_gammaTwo hXa hX₀ haX hp hXtail).trans ?_, ?_⟩
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hscale
      (mul_nonneg (gammaMomentConst_pos (by norm_num)).le (Real.sqrt_nonneg _)))
  intro t htpos
  have he : {ω | t < X ω} = ⋃ z ∈ S, {ω | t < G z ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact Finset.lt_sup'_iff hS (f := fun z : Vec d => G z ω) (a := t)
  have ha₂ : a ^ 2 = (3 * A) ^ 2 * γ := by
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt hγ.le]
  rw [he]
  refine (measureReal_biUnion_finset_le S (fun z => {ω | t < G z ω})).trans ?_
  calc
    _ ≤ ∑ _ ∈ S, Real.exp 1 * Real.exp (-(t ^ 2 / ((3 * A) ^ 2 * γ))) := by
      apply Finset.sum_le_sum
      intro z _
      rw [← ha₂]
      exact Blocks.real_upperTail_le_exp_of_gammaTwo ha (htG z) htpos
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end SpontaneousStochasticity.LocalBlock
