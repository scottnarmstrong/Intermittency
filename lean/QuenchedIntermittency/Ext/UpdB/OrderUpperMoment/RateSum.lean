module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Product
public import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.BlockWeight
public import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.GoodRate
import QuenchedIntermittency.Separation.Background.Errors.Meas

/-! # The exponent of the upper block bound, as a sum over the scales

Step 5f of Section 11 (`sections/12-order.tex:226–262`). The exponent of the product over the blocks
is at most the sum of the defects, of the inner oscillations and of the outer columns of the blocks,
of the clipped rows and of the terms `√Π_r` and `Π_r` over the scales, of the number of failures of
the third condition, and of a deterministic term.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open QuenchedIntermittency.Separation QuenchedIntermittency.OrderBlock
open scoped ENNReal

namespace QuenchedIntermittency.OrderMoment

variable {d : ℕ} [NeZero d]

open scoped Classical in
/-- The number of the blocks `1 ≤ j ≤ S` on which the third condition of the good event fails. -/
noncomputable def thirdFailureCount (M : ABKModel d) (L P : ℕ) (x : Vec d) (l₀ : ℤ) (S : ℕ)
    (ω : ℤ → ShellField d) : ℕ :=
  ((Finset.Icc 1 S).filter fun j : ℕ ↦
    ¬(matrixOperatorNorm (activeMatrix M L x (l₀ + j * P) ω) ≤ 1 / 2 ∧
      blockDefect M L x (l₀ + j * P) ω ≤ 1 / 2)).card

theorem thirdFailureCount_eq (M : ABKModel d) (L P : ℕ) (x : Vec d) (l₀ : ℤ) (S : ℕ)
    (ω : ℤ → ShellField d) [DecidablePred fun j : ℕ ↦
      ¬(matrixOperatorNorm (activeMatrix M L x (l₀ + j * P) ω) ≤ 1 / 2 ∧
        blockDefect M L x (l₀ + j * P) ω ≤ 1 / 2)] :
    thirdFailureCount M L P x l₀ S ω = ((Finset.Icc 1 S).filter fun j : ℕ ↦
      ¬(matrixOperatorNorm (activeMatrix M L x (l₀ + j * P) ω) ≤ 1 / 2 ∧
        blockDefect M L x (l₀ + j * P) ω ≤ 1 / 2)).card := by
  unfold thirdFailureCount
  congr

/-- The random part of the exponent, split into nine sums, with the constants `a = C₇`, `b = C₇ K`,
`c` of the linear terms and `e` of the failures. -/
@[expose] noncomputable def rateMajorant (M : ABKModel d) (a b c e : ℝ) (L g Lh : ℕ) (x : Vec d)
    (l₀ : ℤ) (S : ℕ) (ω : ℤ → ShellField d) : ℝ :=
  let P := L + g + 7
  let I := Finset.Ioc l₀ (l₀ + S * (P : ℤ))
  let I' := Finset.Ioc (l₀ - P) (l₀ + (S + 1) * (P : ℤ))
  let w := blockWeight P l₀ (g + 3 + Lh : ℕ)
  a * ∑ j ∈ Finset.Icc 1 S, (blockDefect M L x (l₀ + j * P) ω + blockInner M L x (l₀ + j * P) ω) +
  a * ∑ j ∈ Finset.Icc 1 S, (outerColumn M.gamma ω x (l₀ + (j : ℕ) * (P : ℤ))).toReal +
  b * ∑ r ∈ I, 1 * homRootRow M Lh x r ω +
  b * ∑ r ∈ I, w r * mainRootRow M Lh x r ω +
  b * ∑ r ∈ I, w r * Real.sqrt (blockPi M.gamma x ω r).toReal +
  c * ∑ r ∈ I', 1 * mainRow M Lh x r ω +
  c * ∑ r ∈ I', 1 * homRow M Lh x r ω +
  c * ∑ r ∈ I', (blockPi M.gamma x ω r).toReal +
  e * thirdFailureCount M L P x l₀ S ω

private theorem sum_scale_eq (M : ABKModel d) (L g Lh : ℕ) (x : Vec d) (l₀ : ℤ) (S : ℕ)
    (ω : ℤ → ShellField d) :
    ∑ j ∈ Finset.Icc 1 S, ∑ r ∈ Finset.Ioc (l₀ + (j : ℕ) * ((L + g + 7 : ℕ) : ℤ) - (L + g + 7 : ℕ))
        (l₀ + (j : ℕ) * ((L + g + 7 : ℕ) : ℤ)), (homRootRow M Lh x r ω +
          (3 : ℝ) ^ (-10 * (1 / 1024 : ℝ) * max 0
            (((r - (l₀ + (j : ℕ) * ((L + g + 7 : ℕ) : ℤ)) + L + 4 - Lh : ℤ) : ℝ))) *
              (rootTerm M Lh x r ω + logTerm M.gamma)) =
      ∑ r ∈ Finset.Ioc l₀ (l₀ + S * ((L + g + 7 : ℕ) : ℤ)), 1 * homRootRow M Lh x r ω +
      ∑ r ∈ Finset.Ioc l₀ (l₀ + S * ((L + g + 7 : ℕ) : ℤ)),
        blockWeight (L + g + 7) l₀ (g + 3 + Lh : ℕ) r * mainRootRow M Lh x r ω +
      ∑ r ∈ Finset.Ioc l₀ (l₀ + S * ((L + g + 7 : ℕ) : ℤ)),
        blockWeight (L + g + 7) l₀ (g + 3 + Lh : ℕ) r * Real.sqrt (blockPi M.gamma x ω r).toReal +
      logTerm M.gamma * ∑ r ∈ Finset.Ioc l₀ (l₀ + S * ((L + g + 7 : ℕ) : ℤ)),
        blockWeight (L + g + 7) l₀ (g + 3 + Lh : ℕ) r := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← sum_blocks_eq _ l₀ (L + g + 7) S]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
  rw [blockWeight_eq (L + g + 7) l₀ _ j hr, rootTerm]
  have e : r - (l₀ + (j : ℕ) * ((L + g + 7 : ℕ) : ℤ)) + ((L + g + 7 : ℕ) : ℤ) - ((g + 3 + Lh : ℕ) : ℤ) =
      r - (l₀ + (j : ℕ) * ((L + g + 7 : ℕ) : ℤ)) + L + 4 - Lh := by
    push_cast
    ring
  rw [e]
  ring

/-- **The exponent of the upper block bound.** The constant `K` depends on the dimension and on
`c_*`; the block length, `L_h`, `ε` and the constants of the block bound are arbitrary. -/
theorem exists_exponent_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ K C Chom γ₀ : ℝ, 1 ≤ K ∧ 1 ≤ C ∧ 8 ≤ Chom ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), γ ≤ ε / C → ∀ Lh : ℕ, 2 ≤ Lh → Chom * |Real.log ε| ≤ Lh →
        ∀ x : Vec d, ∀ᵐ ω ∂M.P.toMeasure, ∀ (L g : ℕ) (t C₅ C₇ c₈ : ℝ), 0 < t → t ≤ 1 → 1 ≤ C₅ →
          0 ≤ C₇ → 0 ≤ c₈ → ∀ (l₀ m : ℤ) (S : ℕ), l₀ + S * ((L + g + 7 : ℕ) : ℤ) ≤ m →
          C₇ * goodBlockRate M (qibCd d) m Lh L g t C₅ x l₀ S ω +
              c₈ * badBlockCount M (qibCd d) Lh L g t x l₀ S ω ≤
            rateMajorant M C₇ (C₇ * K) (C₇ * K * C₅ + 3 * (c₈ / t)) c₈ L g Lh x l₀ S ω +
              (C₇ * K * (logTerm M.gamma * ∑ r ∈ Finset.Ioc l₀ (l₀ + S * ((L + g + 7 : ℕ) : ℤ)),
                blockWeight (L + g + 7) l₀ (g + 3 + Lh : ℕ) r) +
                C₇ * K * C₅ * (S * logTerm M.gamma ^ 2)) := by
  classical
  obtain ⟨K, C, Chom, γ₀, hK, hC, hChom, hγ₀, h⟩ := exists_blockRate_le d hd cstar hcstar
  refine ⟨K, C, Chom, γ₀, hK, hC, hChom, hγ₀, fun γ M hM hR hγ ε hε hγε Lh hLh hLhε x ↦ ?_⟩
  filter_upwards [h γ M hM hR hγ ε hε hγε Lh (by exact_mod_cast hLh) (by exact_mod_cast hLhε) x]
    with ω hω L g t C₅ C₇ c₈ ht ht₁ hC₅ hC₇ hc₈ l₀ m S hm
  have hK0 := zero_le_one.trans hK
  have hC₅0 := zero_le_one.trans hC₅
  let P := L + g + 7
  let l (j : ℕ) : ℤ := l₀ + (j : ℕ) * (P : ℤ)
  let F (r : ℤ) : ℝ := linearTerm M Lh x r ω
  have hF (r : ℤ) : 0 ≤ F r := linearTerm_nonneg _ _ _ _ _
  let X (j : ℕ) : ℝ := blockDefect M L x (l j) ω + blockInner M L x (l j) ω
  let Y (j : ℕ) : ℝ := (outerColumn M.gamma ω x (l j)).toReal
  let Q (j : ℕ) : ℝ := ∑ r ∈ Finset.Ioc (l j - P) (l j), (homRootRow M Lh x r ω +
    (3 : ℝ) ^ (-10 * (1 / 1024 : ℝ) * max 0 (((r - l j + L + 4 - Lh : ℤ) : ℝ))) *
      (rootTerm M Lh x r ω + logTerm M.gamma))
  let B (j : ℕ) : Prop := ¬(matrixOperatorNorm (activeMatrix M L x (l j) ω) ≤ 1 / 2 ∧
    blockDefect M L x (l j) ω ≤ 1 / 2)
  have hG : 0 ≤ logTerm M.gamma :=
    mul_nonneg M.shellPrefix.gamma_pos.le (by positivity)
  have hX0 (j : ℕ) : 0 ≤ X j := add_nonneg (blockDefect_nonneg _ _ _ _ _) (blockInner_nonneg _ _ _ _ _)
  have hY0 (j : ℕ) : 0 ≤ Y j := ENNReal.toReal_nonneg
  have hQ0 (j : ℕ) : 0 ≤ Q j := Finset.sum_nonneg fun r _ ↦
    add_nonneg (homRootRow_nonneg _ _ _ _ _) (mul_nonneg (by positivity)
      (add_nonneg (rootTerm_nonneg _ _ _ _ _) hG))
  have hblock (j : ℕ) (hj : j ∈ Finset.Icc 1 S) :
      (if BlockGood M (qibCd d) Lh L g t x (l j) ω then C₇ * blockRate M m L g C₅ x (l j) ω else 0) +
        c₈ * (if ¬BlockGood M (qibCd d) Lh L g t x (l j) ω then 1 else 0) ≤
      C₇ * X j + C₇ * Y j + C₇ * K * Q j + C₇ * K * C₅ * F (l j) +
        C₇ * K * C₅ * logTerm M.gamma ^ 2 +
        c₈ / t * ∑ r ∈ Finset.Icc (l j - P) (l j + 2), F r + c₈ * (if B j then 1 else 0) := by
    have hlm : l j ≤ m := by
      refine le_trans ?_ hm
      have : (j : ℤ) * (P : ℤ) ≤ S * (P : ℤ) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.mem_Icc.1 hj).2) (Int.natCast_nonneg P)
      exact add_le_add_right this l₀
    have hsum : 0 ≤ ∑ r ∈ Finset.Icc (l j - P) (l j + 2), F r := Finset.sum_nonneg fun r _ ↦ hF r
    have p₁ : 0 ≤ C₇ * X j := mul_nonneg hC₇ (hX0 j)
    have p₂ : 0 ≤ C₇ * Y j := mul_nonneg hC₇ (hY0 j)
    have p₃ : 0 ≤ C₇ * K * Q j := mul_nonneg (by positivity) (hQ0 j)
    have p₄ : 0 ≤ C₇ * K * C₅ * F (l j) := mul_nonneg (by positivity) (hF _)
    have p₅ : 0 ≤ C₇ * K * C₅ * logTerm M.gamma ^ 2 := by positivity
    have p₆ : 0 ≤ c₈ / t * ∑ r ∈ Finset.Icc (l j - P) (l j + 2), F r := by positivity
    have p₇ : 0 ≤ c₈ * (if B j then (1 : ℝ) else 0) := by positivity
    obtain ⟨h₁, h₂⟩ := hω L g t ht ht₁ (l j)
    by_cases hg : BlockGood M (qibCd d) Lh L g t x (l j) ω
    · rw [ite_eq_left hg, ite_eq_right (not_not.2 hg), mul_zero, add_zero]
      have h₃ := mul_le_mul_of_nonneg_left (h₁ hg C₅ hC₅ m hlm) hC₇
      have h₄ : C₇ * blockRate M m L g C₅ x (l j) ω ≤ C₇ * (X j + Y j + K * Q j +
        K * C₅ * (F (l j) + logTerm M.gamma ^ 2)) := h₃
      linarith only [h₄, p₆, p₇]
    · rw [ite_eq_right hg, ite_eq_left hg, zero_add, mul_one]
      by_cases hB : B j
      · rw [ite_eq_left hB, mul_one]
        linarith only [p₁, p₂, p₃, p₄, p₅, p₆]
      · have h₃ : t ≤ ∑ r ∈ Finset.Icc (l j - P) (l j + 2), F r := h₂ hg (not_not.1 hB)
        have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ c₈ / t by positivity)
        rw [div_mul_cancel₀ _ ht.ne'] at h₄
        linarith only [p₁, p₂, p₃, p₄, p₅, p₇, h₄]
  have hall := Finset.sum_le_sum hblock
  have eL : C₇ * goodBlockRate M (qibCd d) m Lh L g t C₅ x l₀ S ω +
      c₈ * badBlockCount M (qibCd d) Lh L g t x l₀ S ω = ∑ j ∈ Finset.Icc 1 S,
      ((if BlockGood M (qibCd d) Lh L g t x (l j) ω then C₇ * blockRate M m L g C₅ x (l j) ω else 0) +
        c₈ * (if ¬BlockGood M (qibCd d) Lh L g t x (l j) ω then 1 else 0)) := by
    rw [goodBlockRate_eq, badBlockCount_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_filter, Finset.mul_sum, Finset.card_filter]
    push_cast
    simp only [mul_ite, mul_zero]
    rfl
  have e₃ : ∑ j ∈ Finset.Icc 1 S, (if B j then (1 : ℝ) else 0) = thirdFailureCount M L P x l₀ S ω := by
    rw [thirdFailureCount_eq, Finset.card_filter]
    push_cast
    rfl
  have eQ := sum_scale_eq M L g Lh x l₀ S ω
  have hP0 : (0 : ℤ) ≤ P := Int.natCast_nonneg P
  have h₅ : ∑ j ∈ Finset.Icc 1 S, F (l j) ≤
      ∑ r ∈ Finset.Ioc (l₀ - P) (l₀ + (S + 1) * (P : ℤ)), F r := by
    calc _ ≤ ∑ j ∈ Finset.Icc 1 S, ∑ r ∈ Finset.Ioc (l₀ + (j : ℕ) * (P : ℤ) - P)
          (l₀ + (j : ℕ) * (P : ℤ)), F r := Finset.sum_le_sum fun j _ ↦
            Finset.single_le_sum (f := F) (fun r _ ↦ hF r)
              (Finset.mem_Ioc.2 ⟨by dsimp only [l, P]; push_cast; lia, le_rfl⟩)
      _ = _ := sum_blocks_eq F l₀ P S
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc
          (by linarith only [hP0]) (by linarith only [hP0])) fun r _ _ ↦ hF r
  have h₆ := sum_blocks_enlarged_le hF l₀ (show 2 ≤ P by dsimp only [P]; lia) S
  have eF : ∑ r ∈ Finset.Ioc (l₀ - P) (l₀ + (S + 1) * (P : ℤ)), F r =
      ∑ r ∈ Finset.Ioc (l₀ - P) (l₀ + (S + 1) * (P : ℤ)), 1 * mainRow M Lh x r ω +
      ∑ r ∈ Finset.Ioc (l₀ - P) (l₀ + (S + 1) * (P : ℤ)), 1 * homRow M Lh x r ω +
      ∑ r ∈ Finset.Ioc (l₀ - P) (l₀ + (S + 1) * (P : ℤ)), (blockPi M.gamma x ω r).toReal := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [F, linearTerm, one_mul]
  have h₇ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ C₇ * K * C₅ by positivity)
  have h₈ := mul_le_mul_of_nonneg_left h₆ (show 0 ≤ c₈ / t by positivity)
  rw [eL]
  have eR : ∑ j ∈ Finset.Icc 1 S, (C₇ * X j + C₇ * Y j + C₇ * K * Q j + C₇ * K * C₅ * F (l j) +
      C₇ * K * C₅ * logTerm M.gamma ^ 2 +
        c₈ / t * ∑ r ∈ Finset.Icc (l j - P) (l j + 2), F r + c₈ * (if B j then 1 else 0)) =
      C₇ * ∑ j ∈ Finset.Icc 1 S, X j + C₇ * ∑ j ∈ Finset.Icc 1 S, Y j +
        C₇ * K * ∑ j ∈ Finset.Icc 1 S, Q j + C₇ * K * C₅ * ∑ j ∈ Finset.Icc 1 S, F (l j) +
        S * (C₇ * K * C₅ * logTerm M.gamma ^ 2) +
        c₈ / t * ∑ j ∈ Finset.Icc 1 S, ∑ r ∈ Finset.Icc (l j - P) (l j + 2), F r +
        c₈ * thirdFailureCount M L P x l₀ S ω := by
    rw [← e₃]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    rw [mul_left_comm (S : ℝ)]
  have eQ' : ∑ j ∈ Finset.Icc 1 S, Q j = _ := eQ
  refine hall.trans ?_
  rw [eR, eQ']
  rw [eF] at h₇ h₈
  dsimp only [rateMajorant]
  refine (add_le_add (add_le_add (add_le_add (add_le_add le_rfl h₇) le_rfl) h₈) le_rfl).trans
    (le_of_eq ?_)
  ring

end QuenchedIntermittency.OrderMoment
