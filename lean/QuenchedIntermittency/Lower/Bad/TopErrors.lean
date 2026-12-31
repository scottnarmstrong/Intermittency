module

public import QuenchedIntermittency.Lower.Cells.Good
public import IntermittentField.Frozen.Defs.cellOf
import AnomalousScaling.Prelim.Count.Count
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The failure tail for the top error test

Step 3 of Theorem 3.1 applies AZ Lemma 5.4(a) to the disjoint bands
`[l_t + 2, l_t + 2 + b]`, with marks `l_t - 1` (`05-lower.tex:28`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Classical ENNReal

namespace QuenchedIntermittency

private theorem qilowB_top_exp_le {T : ℕ} (hT : 0 < T) {c : ℝ} (hc : 0 < c)
    (hc' : c ≤ 1 / 200) :
    ENNReal.ofReal (2 * Real.exp (-(T / 20) / c)) ≤ (1 / 9) ^ T := by
  have hTc : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hquot : (10 : ℝ) * T ≤ T / 20 / c := by
    rw [le_div_iff₀ hc]
    nlinarith only [mul_le_mul_of_nonneg_left hc' (show (0 : ℝ) ≤ 10 * T by positivity)]
  have he : Real.exp (-10) ≤ 1 / 18 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff_of_pos_left zero_lt_one (Real.exp_pos _) (by norm_num)]
    have h₁ := Real.add_one_le_exp (5 : ℝ)
    rw [show (10 : ℝ) = 5 + 5 by norm_num, Real.exp_add]
    nlinarith only [sq_nonneg (Real.exp 5 - 6), h₁]
  have hpow : (2 : ℝ) ≤ 2 ^ T := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hT)
  have hreal : 2 * Real.exp (-(T / 20) / c) ≤ (1 / 9 : ℝ) ^ T := by
    calc
      _ ≤ 2 * Real.exp ((T : ℝ) * (-10)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by rw [neg_div]; linarith only [hquot])) (by norm_num)
      _ ≤ 2 ^ T * (1 / 18 : ℝ) ^ T := by
        rw [Real.exp_nat_mul]
        exact mul_le_mul hpow (pow_le_pow_left₀ (Real.exp_nonneg _) he _) (by positivity) (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  simpa only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 9),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 9), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    using ENNReal.ofReal_le_ofReal hreal

/-- The probability that (T1) fails on more than `T/20` scales of a base-cell path
is at most `3⁻²ᵀ`. Here `t : Fin T` represents the paper's scale number `t+1`,
and `cellOf` rounds the base centre to the corresponding lattice. -/
theorem qilowB_top_errors {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar ε₂ : ℝ}
    (hcstar : 0 < cstar) (hε₂ : ε₂ ∈ Set.Ioc 0 (1 / 2)) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (b Δ T : ℕ), b + 10 ≤ Δ → C * γ ≤ 1 / (20 * Δ) →
      ∀ (L : ℤ) (x₀ : Vec d),
        let l (t : Fin T) := L + ((t : ℤ) + 1) * (Δ : ℤ)
        M.P.toMeasure {ω | T < 20 * (Finset.univ.filter fun t : Fin T ↦
          ¬ LowTopErrors M ω ε₂ b (l t) (cellOf (l t) x₀)).card} ≤ (1 / 9) ^ T := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := pre_count d hd cstar ε₂ hcstar hε₂
  refine ⟨C, γ₀, hC, hγ₀, ?_⟩
  intro γ M hM hR hγ b Δ T hb hsmall L x₀ l
  classical
  by_cases hT : T = 0
  · subst T
    simp
  have hTnat : 0 < T := Nat.pos_of_ne_zero hT
  have hΔ : (0 : ℤ) < Δ := by omega
  have hγpos : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  let marks := Finset.univ.image fun t : Fin T ↦ l t - 1
  let a := L + Δ + 2
  let e := L + (T : ℤ) * Δ + 2 + b
  let len : ℝ := (e : ℝ) - a + 1
  have hstep {s t : Fin T} (hst : s < t) : l s + Δ ≤ l t := by
    have hc : (s : ℤ) + 1 ≤ (t : ℤ) := by exact_mod_cast (show (s : ℕ) + 1 ≤ (t : ℕ) from hst)
    dsimp [l]
    calc
      L + ((s : ℤ) + 1) * Δ + Δ = L + ((s : ℤ) + 1 + 1) * Δ := by ring
      _ ≤ _ := add_le_add (le_refl L) (mul_le_mul_of_nonneg_right
        (show (s : ℤ) + 1 + 1 ≤ (t : ℤ) + 1 by omega) hΔ.le)
  have hI {t : Fin T} {r : ℤ} (hr : r ∈ Finset.Icc (l t + 2) (l t + 2 + b)) :
      r ∈ Finset.Icc a e := by
    have ht : (t : ℤ) + 1 ≤ T := by exact_mod_cast (show (t : ℕ) + 1 ≤ T from t.isLt)
    have htl : (0 : ℤ) ≤ t := Int.natCast_nonneg _
    have hlo := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ (t : ℤ) + 1 by omega) hΔ.le
    have hhi := mul_le_mul_of_nonneg_right ht hΔ.le
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_Icc.1 hr
    apply Finset.mem_Icc.2
    dsimp [l] at hr₁ hr₂
    dsimp [a, e]
    rw [one_mul] at hlo
    omega
  have hpath {t : Fin T} {r : ℤ} (hr : r ∈ Finset.Icc (l t + 2) (l t + 2 + b)) :
      pathCentre marks r x₀ = latticePt (l t) (cellOf (l t) x₀) := by
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_Icc.1 hr
    let S := marks.filter fun j ↦ j + 2 ≤ r
    have hm : l t - 1 ∈ S := Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩, by omega⟩
    have hne : S.Nonempty := ⟨_, hm⟩
    have hmax : S.max' hne = l t - 1 := by
      refine le_antisymm (Finset.max'_le S hne (l t - 1) (fun j hj ↦ ?_)) (Finset.le_max' _ _ hm)
      obtain ⟨hj, hjr⟩ := Finset.mem_filter.1 hj
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hj
      by_cases hts : t < s
      · have := hstep hts
        omega
      · rcases (le_of_not_gt hts).lt_or_eq with hst | rfl
        · have := hstep hst
          omega
        · exact le_rfl
    unfold pathCentre
    rw [dite_eq_left hne, hmax, sub_add_cancel]
    ext i
    simp only [latticePt, cellOf, Pi.smul_apply, smul_eq_mul, round_eq]
  have ha : a ≤ e := by
    have hh := mul_le_mul_of_nonneg_right
      (show (1 : ℤ) ≤ T by exact_mod_cast hTnat) hΔ.le
    dsimp [a, e]
    omega
  have hlen : (1 : ℝ) ≤ len := by
    have : (a : ℝ) ≤ e := by exact_mod_cast ha
    dsimp [len]
    linarith
  have hlenT : (T : ℝ) ≤ len := by
    have h : (0 : ℤ) ≤ (T - 1) * ((Δ : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    have hb' : (0 : ℤ) ≤ b := Int.natCast_nonneg _
    have hh : (T : ℤ) ≤ e - a + 1 := by
      dsimp [a, e]
      linarith only [show (T - 1) * ((Δ : ℤ) - 1) =
        (T : ℤ) * Δ - T - Δ + 1 by ring, h, hb']
    have hh' : (T : ℝ) ≤ ((e - a + 1 : ℤ) : ℝ) := by exact_mod_cast hh
    simpa only [len, Int.cast_add, Int.cast_sub, Int.cast_one] using hh'
  have hlenΔ : len ≤ (T : ℝ) * Δ := by
    have hh : e - a + 1 ≤ (T : ℤ) * Δ := by dsimp [e, a]; omega
    have hh' : ((e - a + 1 : ℤ) : ℝ) ≤ (T : ℝ) * Δ := by exact_mod_cast hh
    simpa only [len, Int.cast_add, Int.cast_sub, Int.cast_one] using hh'
  let θ := (T : ℝ) / 20 / len
  have hθ : θ * len = (T : ℝ) / 20 := div_mul_cancel₀ _ (by positivity)
  have hΔR : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hbound : θ ∈ Set.Icc (C * γ) 1 := by
    refine ⟨hsmall.trans ?_, ?_⟩
    · dsimp [θ]
      rw [le_div_iff₀ (by positivity : 0 < len), div_mul_eq_mul_div,
        div_le_iff₀ (by positivity : 0 < 20 * (Δ : ℝ))]
      nlinarith only [hlenΔ]
    · dsimp [θ]
      rw [div_le_iff₀ (by positivity : 0 < len), one_mul]
      linarith only [hlenT, show (0 : ℝ) ≤ T by positivity]
  have htail := (H γ M hM hR hγ marks 1 (one_mem (Matrix.orthogonalGroup (Fin d) ℝ))).1 x₀ a e ha θ hbound
  change M.P.toMeasure {ω | θ * len <
    ((Finset.Icc a e).filter fun r ↦ ∃ m ≥ r,
      ε₂ < pathError M.nu (sigmaBar M) marks 1 ω x₀ r m).card} ≤ _ at htail
  rw [hθ] at htail
  refine (measure_mono ?_).trans (htail.trans ?_)
  · intro ω hω
    let bad := Finset.univ.filter fun t ↦ ¬ LowTopErrors M ω ε₂ b (l t) (cellOf (l t) x₀)
    let target := (Finset.Icc a e).filter fun r ↦ ∃ m ≥ r, ε₂ < pathError M.nu (sigmaBar M) marks 1 ω x₀ r m
    have hw (t : Fin T) (ht : t ∈ bad) :
        ∃ r ∈ Finset.Icc (l t + 2) (l t + 2 + b), ∃ m ≥ r,
          ε₂ < pathError M.nu (sigmaBar M) ∅ 1 ω (latticePt (l t) (cellOf (l t) x₀)) r m := by
      simpa only [LowTopErrors, not_forall, not_le, exists_prop] using (Finset.mem_filter.1 ht).2
    let f (t : Fin T) : ℤ := if ht : t ∈ bad then (hw t ht).choose else 0
    have hf {t} (ht : t ∈ bad) : f t ∈ Finset.Icc (l t + 2) (l t + 2 + b) := by
      simpa only [f, dite_eq_left ht] using (hw t ht).choose_spec.1
    have hcard : bad.card ≤ target.card := by
      refine Finset.card_le_card_of_injOn f (fun t ht ↦ ?_) (fun s hs t ht heq ↦ ?_)
      · have ht' : t ∈ bad := ht
        obtain ⟨m, hm, herr⟩ := (hw t ht').choose_spec.2
        refine Finset.mem_filter.2 ⟨hI (hf ht'), m, ?_, ?_⟩
        · simpa only [f, dite_eq_left ht'] using hm
        · unfold pathError at herr ⊢
          rw [hpath (hf ht')]
          rw [pathCentre_empty] at herr
          rw [show f t = (hw t ht').choose from dite_eq_left ht']
          exact herr
      · rcases lt_trichotomy s t with hst | rfl | hts
        · have := hstep hst
          have hr := (Finset.mem_Icc.1 (hf hs)).2
          have hr' := (Finset.mem_Icc.1 (hf ht)).1
          omega
        · rfl
        · have := hstep hts
          have hr := (Finset.mem_Icc.1 (hf hs)).1
          have hr' := (Finset.mem_Icc.1 (hf ht)).2
          omega
    change T < 20 * bad.card at hω
    change (T : ℝ) / 20 < (target.card : ℝ)
    rw [div_lt_iff₀ (by norm_num), mul_comm]
    exact_mod_cast hω.trans_le (Nat.mul_le_mul_left 20 hcard)
  · apply qilowB_top_exp_le hTnat (mul_pos (by linarith) hγpos)
    refine hsmall.trans ?_
    have : (10 : ℝ) ≤ Δ := by exact_mod_cast (show 10 ≤ Δ by omega)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)

end QuenchedIntermittency
