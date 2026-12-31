module

public import QuenchedIntermittency.Window.Lower.Main.Readout
public import Mathlib.Basic.ENNReal.BigOperators
import QuenchedIntermittency.Window.Lower.Main.Average

/-! # The empirical readout for one slope -/

public section

open scoped ENNReal

namespace QuenchedIntermittency.Window

/-- Average the single-window comparisons over the retained cells and apply
the pointwise bounds on the full average, discarded average and maximal sum. The bounds
`r`, `b` for the roots of order `p` are those of `qiwinlowB_finish_readout_of_jump`,
and `J ^ p` is the loss in the scale comparison. -/
theorem qiwinlowB_empirical_readout_of_jump {ι : Type*} [Fintype ι] [Nonempty ι]
    {d p ρ r b J lam C₄ E η a Y : ℝ} {S T : ℝ≥0∞}
    (hd : 1 ≤ d) (hp : 1 ≤ p) (hρ : 0 < ρ) (hr : 0 ≤ r) (hb : 0 ≤ b) (hJ : 0 < J) (hlam : 0 ≤ lam)
    (hC₄ : 1 ≤ C₄) (hE : 0 ≤ E) (hη : 0 < η) (hT : T ≠ ⊤)
    (hrρ : r ≤ ρ ^ (1 / p)) (hroot : 2 * b ≤ (lam / 4) ^ (1 / p))
    (hsmall : E * ((d / η) * C₄ ^ p) ^ (1 / p) ≤ b)
    (hscale : S ≤ ENNReal.ofReal (J ^ p) * T)
    (L : Set ι) (Z A : ι → ℝ) (F : ι → ℝ≥0∞) (hZ : ∀ j, 0 ≤ Z j) (hA : ∀ j, 0 ≤ A j)
    (hmean : lam * T.toReal ≤ a) (h₂ : a / 2 ≤ (∑ j, Z j) / Fintype.card ι)
    (h₃ : (∑ j, Lᶜ.indicator Z j) / Fintype.card ι ≤ a / 4)
    (h₄ : (∑ j, F j) / (Fintype.card ι : ℝ≥0∞) ≤
      ENNReal.ofReal (d * C₄ ^ p) * T / ENNReal.ofReal η)
    (hgeom : ρ * ((∑ j, A j) / Fintype.card ι) ≤ Y)
    (hlocal : ∀ j ∈ L, F j ≠ ⊤ → Z j ^ (1 / p) ≤ A j ^ (1 / p) + E * (F j).toReal ^ (1 / p)) :
    ENNReal.ofReal ((r * b * J⁻¹) ^ p) * S ≤ ENNReal.ofReal Y := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hC₄0 : 0 ≤ C₄ := zero_le_one.trans hC₄
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have htop : ENNReal.ofReal (d * C₄ ^ p) * T / ENNReal.ofReal η ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT)
    (ENNReal.ofReal_ne_zero_iff.mpr hη)
  have hFin : ∀ j, F j ≠ ⊤ := by
    have H := ne_top_of_le_ne_top htop h₄
    exact fun j ↦ ENNReal.sum_ne_top.1 (fun ht ↦ H
      (ENNReal.div_eq_top.2 (Or.inr ⟨ht, by simp⟩))) j (Finset.mem_univ _)
  have hF := ENNReal.toReal_mono htop h₄
  rw [ENNReal.toReal_div, ENNReal.toReal_sum (fun j _ ↦ hFin j), ENNReal.toReal_natCast,
    ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hη.le] at hF
  have hF' : (∑ j, (F j).toReal) / Fintype.card ι ≤ (d / η) * C₄ ^ p * T.toReal := by
    refine hF.trans_eq ?_
    ring
  let G := L.indicator Z
  have hG (j : ι) : 0 ≤ G j := by
    by_cases hj : j ∈ L
    · simpa only [G, Set.indicator_of_mem hj] using hZ j
    · simp only [G, Set.indicator_of_notMem hj, le_refl]
  have hcomp := qiwinlowB_average_rpow_le hp G A
    (fun j ↦ E ^ p * (F j).toReal) hG hA (fun j ↦ by positivity) (fun j ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg hE _) ENNReal.toReal_nonneg, ← Real.rpow_mul hE,
        mul_one_div_cancel hp0.ne', Real.rpow_one]
      by_cases hj : j ∈ L
      · simpa only [G, Set.indicator_of_mem hj] using hlocal j hj (hFin j)
      · simp only [G, Set.indicator_of_notMem hj, Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0)]
        exact add_nonneg (Real.rpow_nonneg (hA j) _) (mul_nonneg hE (Real.rpow_nonneg ENNReal.toReal_nonneg _)))
  have hF0 : 0 ≤ (∑ j, (F j).toReal) / (Fintype.card ι : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Nat.cast_nonneg _)
  rw [← Finset.mul_sum, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hE _) hF0,
    ← Real.rpow_mul hE, mul_one_div_cancel hp0.ne', Real.rpow_one] at hcomp
  have hGM : lam * T.toReal / 4 ≤ (∑ j, G j) / Fintype.card ι := by
    have heq : ∑ j, G j + ∑ j, Lᶜ.indicator Z j = ∑ j, Z j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ L
      · simp only [G, Set.indicator_of_mem hj, Set.indicator_of_notMem (show j ∉ Lᶜ from fun h ↦ h hj), add_zero]
      · simp only [G, Set.indicator_of_notMem hj, Set.indicator_of_mem (show j ∈ Lᶜ from hj), zero_add]
    have H := congrArg (· / (Fintype.card ι : ℝ)) heq
    rw [add_div] at H
    linarith only [hmean, h₂, h₃, H]
  have hS := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT) hscale
  have H := qiwinlowB_finish_readout_of_jump hp0 hρ.le hr hb hJ hlam (by positivity) hE
    (div_nonneg (Finset.sum_nonneg fun j _ ↦ hA j) (Nat.cast_nonneg _))
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Nat.cast_nonneg _))
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hrρ hroot hsmall hGM hF' hcomp hgeom
    (by simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hJ.le _)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT) hscale)
  rw [← ENNReal.ofReal_toReal hS, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  exact ENNReal.ofReal_le_ofReal H

/-- Average the single-window comparisons over the retained cells and apply
the pointwise bounds on the full average, discarded average and maximal sum. The bounds
`r`, `b` for the roots of order `p` are those of `qiwinlowB_finish_readout_of_roots`. -/
theorem qiwinlowB_empirical_readout_of_roots {ι : Type*} [Fintype ι] [Nonempty ι]
    {d p ρ r b lam C₄ E η a Y : ℝ} {S T : ℝ≥0∞}
    (hd : 1 ≤ d) (hp : 1 ≤ p) (hρ : 0 < ρ) (hr : 0 ≤ r) (hb : 0 ≤ b) (hlam : 0 ≤ lam)
    (hC₄ : 1 ≤ C₄) (hE : 0 ≤ E) (hη : 0 < η) (hT : T ≠ ⊤)
    (hrρ : r ≤ ρ ^ (1 / p)) (hroot : 2 * b ≤ (lam / 4) ^ (1 / p))
    (hsmall : E * ((d / η) * C₄ ^ p) ^ (1 / p) ≤ b)
    (hscale : S ≤ ENNReal.ofReal (Real.exp (p / 2)) * T)
    (L : Set ι) (Z A : ι → ℝ) (F : ι → ℝ≥0∞) (hZ : ∀ j, 0 ≤ Z j) (hA : ∀ j, 0 ≤ A j)
    (hmean : lam * T.toReal ≤ a) (h₂ : a / 2 ≤ (∑ j, Z j) / Fintype.card ι)
    (h₃ : (∑ j, Lᶜ.indicator Z j) / Fintype.card ι ≤ a / 4)
    (h₄ : (∑ j, F j) / (Fintype.card ι : ℝ≥0∞) ≤
      ENNReal.ofReal (d * C₄ ^ p) * T / ENNReal.ofReal η)
    (hgeom : ρ * ((∑ j, A j) / Fintype.card ι) ≤ Y)
    (hlocal : ∀ j ∈ L, F j ≠ ⊤ → Z j ^ (1 / p) ≤ A j ^ (1 / p) + E * (F j).toReal ^ (1 / p)) :
    ENNReal.ofReal ((r * b * Real.exp (-(1 / 2))) ^ p) * S ≤ ENNReal.ofReal Y := by
  rw [Real.exp_neg]
  refine qiwinlowB_empirical_readout_of_jump hd hp hρ hr hb (Real.exp_pos _) hlam hC₄ hE hη hT hrρ hroot
    hsmall ?_ L Z A F hZ hA hmean h₂ h₃ h₄ hgeom hlocal
  rwa [← Real.exp_mul, one_div_mul_eq_div]

/-- Average the single-window comparisons over the retained cells and apply
the pointwise bounds on the full average, discarded average and maximal sum. -/
theorem qiwinlowB_empirical_readout {ι : Type*} [Fintype ι] [Nonempty ι]
    {d p ρ C₄ E η a Y : ℝ} {S T : ℝ≥0∞}
    (hd : 1 ≤ d) (hp : 2 ≤ p) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hC₄ : 1 ≤ C₄) (hE : 0 ≤ E)
    (hη : 0 < η) (hη1 : η ≤ 1) (hT : T ≠ ⊤)
    (hscale : S ≤ ENNReal.ofReal (Real.exp (p / 2)) * T)
    (L : Set ι) (Z A : ι → ℝ) (F : ι → ℝ≥0∞) (hZ : ∀ j, 0 ≤ Z j) (hA : ∀ j, 0 ≤ A j)
    (hmean : d ^ (-p / 2) * T.toReal ≤ a) (h₂ : a / 2 ≤ (∑ j, Z j) / Fintype.card ι)
    (h₃ : (∑ j, Lᶜ.indicator Z j) / Fintype.card ι ≤ a / 4)
    (h₄ : (∑ j, F j) / (Fintype.card ι : ℝ≥0∞) ≤
      ENNReal.ofReal (d * C₄ ^ p) * T / ENNReal.ofReal η)
    (hsmall : E * Real.sqrt (d / η) * C₄ ≤ (4 * Real.sqrt d)⁻¹)
    (hgeom : ρ * ((∑ j, A j) / Fintype.card ι) ≤ Y)
    (hlocal : ∀ j ∈ L, F j ≠ ⊤ → Z j ^ (1 / p) ≤ A j ^ (1 / p) + E * (F j).toReal ^ (1 / p)) :
    ENNReal.ofReal ((2 * (Real.sqrt ρ / (8 * Real.sqrt d * Real.exp (1 / 2)))) ^ p) * S ≤
      ENNReal.ofReal Y := by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := qiwinlowB_quadratic_roots hd hp hρ hρ1 hC₄ hE hη hη1 hsmall
  rw [k₄]
  exact qiwinlowB_empirical_readout_of_roots hd (one_le_two.trans hp) hρ (by positivity) (by positivity)
    (by positivity) hC₄ hE hη hT k₁ k₂ k₃ hscale L Z A F hZ hA hmean h₂ h₃ h₄ hgeom hlocal

end QuenchedIntermittency.Window
