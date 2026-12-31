module

public import SpontaneousStochasticity.Interfaces.Common
public import SpontaneousStochasticity.CutoffRegularity.Regularity

/-!
# Large regularity constants (SS Propositions 2.2 and 2.5)

`isCutoffPairingRegularityConstant d c* C` is the property of the Hölder constant `C_reg` of
SS that the rate estimate (2.10) is stated for.  The property is monotone in `C`, so it holds for
every constant above the one produced by `cutoff_regularity`. *The intermittent field* (`07-inviscid.tex:64`)
takes `C_reg` as large as needed, so that Lemma 7.1 and (2.10) apply with the same `α = 1 - C_reg √γ`.
-/

public section

open MeasureTheory Homogenization Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support SpontaneousStochasticity SpontaneousStochasticity.CutoffRegularity

namespace IntermittentField

variable {d : ℕ}

/-- If `a ≥ 0` is bounded by `b`, and `b ≤ b'` with `b > 0`, then `a ≤ b'`: used to enlarge the
constant in a Hölder bound whose left side is nonnegative. -/
private theorem ivcell_scale_le {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ c * b) (hc : 0 < c) {c' : ℝ}
    (hcc : c ≤ c') : a ≤ c' * b := by
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_right (ha.trans hab) hc
  exact hab.trans (mul_le_mul_of_nonneg_right hcc hb)

/-- The tail bound of SS Proposition 2.2 is monotone in the constant. -/
private theorem ivcell_tail_mono {C C' γ α : ℝ} (hC : 0 < C) (hCC : C ≤ C') (hγ : 0 < γ)
    (N : ℕ) : C * Real.exp (-((1 - α) ^ 2 * ((N : ℝ) - C)) / (C * γ)) ≤
      C' * Real.exp (-((1 - α) ^ 2 * ((N : ℝ) - C')) / (C' * γ)) := by
  have hC' : 0 < C' := hC.trans_le hCC
  have he : ∀ K : ℝ, 0 < K → -((1 - α) ^ 2 * ((N : ℝ) - K)) / (K * γ) =
      -((1 - α) ^ 2 * (N : ℝ)) / (K * γ) + (1 - α) ^ 2 / γ := by
    intro K hK
    field_simp
    ring
  rw [he C hC, he C' hC']
  refine mul_le_mul hCC (Real.exp_le_exp.2 (add_le_add_left ?_ _)) (Real.exp_pos _).le hC'.le
  have hn : 0 ≤ (1 - α) ^ 2 * (N : ℝ) := by positivity
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hn (by positivity) (mul_le_mul_of_nonneg_right hCC hγ.le)

/-- The property `isCutoffPairingRegularityConstant` is monotone in the constant. -/
theorem ivcell_regConst_mono [NeZero d] {cstar C C' : ℝ}
    (h : Interfaces.Common.isCutoffPairingRegularityConstant d cstar C) (hle : C ≤ C') :
    Interfaces.Common.isCutoffPairingRegularityConstant d cstar C' := by
  obtain ⟨kC, C1, γ0, hk, hC1, hC, hγ0, hγ0', hcap, H⟩ := h
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hC'0 : 0 < C' := hC0.trans_le hle
  have ha : 0 < (4 * C')⁻¹ := by positivity
  refine ⟨kC, C1, min γ0 ((4 * C')⁻¹ ^ 2), hk, hC1, hC.trans hle,
    lt_min hγ0 (by positivity), (min_le_left _ _).trans hγ0', ?_, ?_⟩
  · have := Real.sqrt_le_sqrt (min_le_right γ0 ((4 * C')⁻¹ ^ 2))
    rw [Real.sqrt_sq ha.le] at this
    calc C' * Real.sqrt (min γ0 ((4 * C')⁻¹ ^ 2)) ≤ C' * (4 * C')⁻¹ :=
          mul_le_mul_of_nonneg_left this hC'0.le
      _ = 1 / 4 := by field_simp
  · intro γ P hP hγ m y ν α hα hα'
    have hγpos : 0 < γ := by obtain ⟨hp, _, _, _, _, _⟩ := hP; exact hp.gamma_pos
    have hsq : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
    have hα'' : α ≤ 1 - C * Real.sqrt γ :=
      hα'.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hle hsq) _)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H hP (hγ.trans (min_le_left _ _)) m y ν α hα hα''
    refine ⟨h1, h2, h3, h4, fun N ↦ (h5 N).trans ?_, ?_⟩
    · exact ENNReal.ofReal_le_ofReal (ivcell_tail_mono hC0 hle hγpos N)
    · filter_upwards [h6] with j hj
      obtain ⟨hjE, hjreg, hj⟩ := hj
      refine ⟨hjE, hjreg, fun sign L hL g hg u hu V hV ↦ ?_⟩
      obtain ⟨hA, hB⟩ := hj sign L hL g hg u hu V hV
      refine ⟨?_, fun x hx n hn ↦ ?_⟩
      · obtain ⟨v, hv, hc, hz, hH⟩ := hA
        refine ⟨v, hv, hc, hz, fun x hx z hz ↦ ?_⟩
        have := hH x hx z hz
        refine ivcell_scale_le (by positivity) (by simpa only [mul_assoc] using this) hC0 hle
          |>.trans_eq (by ring)
      · have := hB x hx n hn
        exact ivcell_scale_le (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _))
          (by simpa only [mul_assoc] using this) hC0 hle |>.trans_eq (by ring)

/-- Arbitrarily large constants with the regularity property exist. -/
theorem ivcell_exists_regConst (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) (C0 : ℝ) :
    ∃ C : ℝ, C0 ≤ C ∧ Interfaces.Common.isCutoffPairingRegularityConstant d cstar C := by
  obtain ⟨kC, C1, Creg, γ0, hregular⟩ := cutoff_regularity d cstar hc
  exact ⟨max Creg C0, le_max_right _ _,
    ivcell_regConst_mono ⟨kC, C1, γ0, hregular⟩ (le_max_left _ _)⟩

end IntermittentField
