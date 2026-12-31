module

public import AnomalousScaling.Exports.LagrangianP2QTail
import Mathlib.Data.Int.Interval

/-! # The bad scales of a bounded-shell cell

The count in Lemma 10.7 uses the interior scales from `n + 2` to `m - 1`,
and includes the top scale separately. The probability bound follows from ABK26
Proposition 4.3 on the interior scales. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section3 Algsuperdiff.Frozen.Section4 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.GoodEvents Algsuperdiff.Section4.Provider.Regularity
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

private theorem measurable_badCount (M : ABKModel d) (δ : ℝ) (n m : ℤ)
    (z : Vec d) :
    Measurable fun ω ↦ (stepThreeBadSet M δ n m z ω).card := by
  classical
  simp only [stepThreeBadSet, Finset.card_filter]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have h := (measurableSet_goodEventAt M (cgEllipLowerConstant d) j z
    ⟨stepOneSEighth, stepOneSEighth_pos⟩ (stepOneEp δ)).compl
  exact measurable_const.piecewise h measurable_const

/-- Bad-scale witness on the cutoff carrier, with the largest scale counted separately.
The tolerance `δ` can be fixed later by the one-step contraction. -/
theorem exists_badScales_count (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar)
    (δ : ℝ) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    ∃ Cstar' cstar' γ₀ : ℝ, 0 < Cstar' ∧ 0 < cstar' ∧ 0 < γ₀ ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ γ₀ →
        ∀ (n m : ℤ), n + 4 ≤ m → ∀ z : Vec d,
          let B := fun ω ↦ (stepThreeBadSet M δ (n + 2) m z ω).card + 1
          Measurable B ∧
          (∀ ω, 1 ≤ B ω ∧ (B ω : ℤ) ≤ m - n - 1) ∧
          ∀ θ : ℝ, Cstar' * M.gamma ≤ θ → θ ≤ 1 →
            (Cutoff.cutoffSampleLaw M).toMeasure
                {ω | θ * ((m - n - 2 : ℤ) : ℝ) ≤ (B ω : ℝ) - 1} ≤
              ENNReal.ofReal
                (6 * Real.exp (-(cstar' * θ * ((m - n - 2 : ℤ) : ℝ) / (2 * M.gamma)))) := by
  classical
  obtain ⟨C, hC, hprop⟩ := proportion_of_good_scales d
  let s := stepOneSEighth
  let ep := stepOneEp δ
  have hs : 0 < s := stepOneSEighth_pos
  have hs' : s ≤ 1 / 2 := by norm_num [s, stepOneSEighth_eq]
  have hep : ep ∈ Set.Ioc (0 : ℝ) (1 / 2) := stepOneEp_mem_Ioc hδ
  have hep0 := hep.1
  let K := C * cstar⁻¹ ^ 2 * s⁻¹ ^ 6 * ep⁻¹ ^ 2
  let c := cstar ^ 2 * s ^ 7 * ep ^ 2 / C
  have hK : 0 < K := by dsimp [K]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨K, c, min (s / 8) (min ((2 * K)⁻¹)
    (C⁻¹ * min (cstar ^ 10) (cstar ^ 2 * s ^ 5 * ep ^ 2))),
    hK, hc, by positivity, ?_⟩
  intro M hM hγ n m hnm z B
  have hγpos := M.shellPrefix.gamma_pos
  obtain ⟨hwin, hhalf, hreg⟩ := le_min_iff.mp hγ |>.imp_right le_min_iff.mp
  have hhalf' : K * M.gamma ≤ 1 / 2 := by
    rw [← one_div, le_div_iff₀ (by positivity : 0 < 2 * K)] at hhalf
    linarith only [hhalf]
  refine ⟨(measurable_badCount M δ (n + 2) m z).add_const 1, ?_, ?_⟩
  · intro ω
    have hb := Finset.card_le_card (stepThreeBadSet_subset M δ (n + 2) m z ω)
    have hcard := Int.card_Icc_of_le (a := n + 2) (b := m - 1) (by omega)
    dsimp [B]
    omega
  intro θ hθ hθ1
  let t := min θ (1 / 2)
  have htlo : K * M.gamma ≤ t := le_min hθ hhalf'
  have ht : t ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨(mul_pos hK hγpos).trans_le htlo, min_le_right _ _⟩
  have htθ : θ / 2 ≤ t := le_min (by linarith only [hθ, mul_pos hK hγpos]) (by linarith)
  let N := (m - n - 3).toNat
  have hN : (N : ℝ) + 1 = ((m - n - 2 : ℤ) : ℝ) := by
    have hz : (N : ℤ) + 1 = m - n - 2 := by dsimp [N]; omega
    exact_mod_cast hz
  have hp := hprop M s ep t ⟨hs, hs'⟩ hep ht (hM ▸ hreg) (by linarith)
    (hM ▸ htlo) (n + 2) N hs
  rw [hM] at hp
  refine (measure_mono (t := (Cutoff.translateCutoffSample z) ⁻¹' _) ?_).trans
    ((Measure.le_map_apply (Cutoff.measurable_translateCutoffSample z).aemeasurable _).trans
      (((measurePreserving_translateCutoffSample M z).map_eq ▸ hp).trans ?_))
  · intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
    have hwinEq : (Finset.Icc (n + 2) (m - 1)).card = N + 1 := by
      rw [Int.card_Icc]
      dsimp [N]
      omega
    have hsum : (∑ k ∈ Finset.range (N + 1),
          (goodEventAt M (cgEllipLowerConstant d) (n + 2 + (k : ℤ)) 0 ⟨s, hs⟩ ep).indicator
            (fun _ ↦ (1 : ℝ)) (Cutoff.translateCutoffSample z ω)) =
        (N : ℝ) + 1 - ((stepThreeBadSet M δ (n + 2) m z ω).card : ℝ) := by
      have hlen : (m - 1 + 1 - (n + 2)).toNat = N + 1 := by dsimp [N]; omega
      have hcards := Finset.card_filter_add_card_filter_not
        (s := Finset.Icc (n + 2) (m - 1)) (p := fun j ↦ ω ∉ stepThreeGoodEvent M δ j z)
      rw [hwinEq] at hcards
      have hcardsR : ((stepThreeBadSet M δ (n + 2) m z ω).card : ℝ) +
          ((Finset.Icc (n + 2) (m - 1)).filter
            (fun j ↦ ¬ ω ∉ stepThreeGoodEvent M δ j z)).card = (N : ℝ) + 1 := by
        unfold stepThreeBadSet
        exact_mod_cast hcards
      rw [← eq_sub_of_add_eq' hcardsR, Finset.card_filter]
      push_cast
      conv_rhs => rw [Int.Icc_eq_finset_map, hlen, Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have he : Cutoff.translateCutoffSample z ω ∈
          goodEventAt M (cgEllipLowerConstant d) (n + 2 + (k : ℤ)) 0 ⟨s, hs⟩ ep ↔
          ω ∈ stepThreeGoodEvent M δ (n + 2 + (k : ℤ)) z := by
        rw [stepThreeGoodEvent_eq_goodEventAt, goodEventAt_zero, goodEventAt_eq_preimage]
        rfl
      dsimp [Function.Embedding.trans, Function.Embedding.coeFn_mk]
      simp only [Set.indicator_apply, he, not_not]
      rfl
    rw [hsum, one_div, inv_mul_le_iff₀ (by positivity : 0 < (N : ℝ) + 1)]
    have hb : (B ω : ℝ) = ((stepThreeBadSet M δ (n + 2) m z ω).card : ℝ) + 1 := by
      dsimp [B]
      push_cast
      rfl
    rw [hb, add_sub_cancel_right, ← hN] at hω
    have ht' := mul_le_mul_of_nonneg_right (min_le_left θ (1 / 2)) (by positivity :
      0 ≤ (N : ℝ) + 1)
    linarith only [hω, ht']
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [← hN]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htθ hc.le)
      (by positivity : 0 ≤ (N : ℝ) + 1)
    calc
      -(cstar ^ 2 * s ^ 7 * ep ^ 2 * t * ((N : ℝ) + 1)) / (C * M.gamma) =
          -(c * t * ((N : ℝ) + 1)) / M.gamma := by
            dsimp [c]
            ring
      _ ≤ -(c * (θ / 2) * ((N : ℝ) + 1)) / M.gamma :=
        div_le_div_of_nonneg_right (neg_le_neg h) hγpos.le
      _ = -(c * θ * ((N : ℝ) + 1) / (2 * M.gamma)) := by ring

end QuenchedIntermittency
