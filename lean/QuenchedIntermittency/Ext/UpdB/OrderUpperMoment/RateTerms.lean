module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.RateSum
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockSum
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.OuterTail
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.PiTail
import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.PiLinear

/-! # The exponential moments of the terms of the exponent

Steps 5f–5g of Section 11 (`sections/12-order.tex:226–262`). Every term of the exponent has, at the
charges at most `u γ^{-1/2}`, an exponential moment at most `exp(δ P (S + 2) + C)`, where `P` is the
length of a block and `S` the number of the blocks. The smallness of `δ` comes from the length `L`
for the terms with a bounded number of scales per block, from the parameter `ε` of the homogenized
column for its square root, and from `γ` for the other terms.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open QuenchedIntermittency.Separation QuenchedIntermittency.OrderBlock
open scoped ENNReal

namespace QuenchedIntermittency.OrderMoment

private theorem charge_bounds {γ u ν : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hu : 0 ≤ u) (hν : 0 ≤ ν)
    (h : ν ≤ u * γ ^ (-(1 / 2) : ℝ)) :
    ν * √γ ≤ u ∧ ν ^ 2 * γ ≤ u ^ 2 ∧ ν * γ ≤ u * √γ ∧ ν ≤ (u + 1) * γ ^ (-(3 / 4) : ℝ) ∧
      ν * γ ^ 2 + γ ^ 10 ≤ (u + 1) * √γ := by
  have hs : 0 < √γ := Real.sqrt_pos.2 hγ
  have hs₂ : √γ * √γ = γ := Real.mul_self_sqrt hγ.le
  have e : γ ^ (-(1 / 2) : ℝ) = (√γ)⁻¹ := by rw [Real.rpow_neg hγ.le, Real.sqrt_eq_rpow]
  have h₁ : ν * √γ ≤ u := by
    rw [e, ← div_eq_mul_inv, le_div_iff₀ hs] at h
    exact h
  have h₀ : 0 ≤ ν * √γ := by positivity
  have hs₁ : √γ ≤ 1 := Real.sqrt_le_one.2 hγ₁
  have h₃ : ν * γ ≤ u * √γ := by
    calc ν * γ = ν * √γ * √γ := by rw [mul_assoc, hs₂]
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ hs.le
  refine ⟨h₁, ?_, h₃, ?_, ?_⟩
  · calc _ = (ν * √γ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hγ.le]
      _ ≤ _ := pow_le_pow_left₀ h₀ h₁ 2
  · refine h.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_ (by positivity)
      (by positivity))
    exact Real.rpow_le_rpow_of_exponent_ge hγ hγ₁ (by norm_num)
  · have h₄ : γ ^ 10 ≤ √γ := by
      refine (pow_le_pow_of_le_one hγ.le hγ₁ (show 1 ≤ 10 by norm_num)).trans ?_
      rw [pow_one]
      exact hs₂.symm.trans_le (mul_le_of_le_one_left hs.le hs₁)
    have h₅ : ν * γ ^ 2 ≤ u * √γ := by
      rw [sq, ← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) hγ₁).trans h₃
    linarith only [h₄, h₅]

/-- The remainder over the scales of `S` blocks, for small `γ`. -/
private theorem remainder_le {C u δ γ ν : ℝ} {l₀ : ℤ} {P S : ℕ} (hC : 0 ≤ C) (hP : 1 ≤ P)
    (h : ν * γ ^ 2 + γ ^ 10 ≤ (u + 1) * √γ) (hu : 0 ≤ u) (hs : C * (u + 1) * √γ ≤ δ / 2) :
    C * ((ν * γ ^ 2 + γ ^ 10) * ((l₀ : ℝ) + S * P - l₀ + 1)) ≤ δ / 2 * (P * (S + 2)) := by
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have h₅ : (l₀ : ℝ) + S * P - l₀ + 1 ≤ P * (S + 2) := by linarith only [hP1]
  have h₆ : 0 ≤ (l₀ : ℝ) + S * P - l₀ + 1 := by
    have : 0 ≤ (S : ℝ) * P := by positivity
    linarith only [this]
  calc _ ≤ C * (((u + 1) * √γ) * (P * (S + 2))) := by gcongr
    _ = C * (u + 1) * √γ * (P * (S + 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)

/-- Smallness conditions on `γ`. -/
private theorem exists_small {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → C * √γ ≤ δ := by
  refine ⟨min 1 ((δ / (C + 1)) ^ 2), lt_min one_pos (by positivity), min_le_left _ _,
    fun γ _ h ↦ ?_⟩
  have h₁ : √γ ≤ δ / (C + 1) :=
    (Real.sqrt_le_sqrt (h.trans (min_le_right _ _))).trans_eq (Real.sqrt_sq (by positivity))
  calc C * √γ ≤ (C + 1) * (δ / (C + 1)) :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) h₁ (Real.sqrt_nonneg _) (by positivity)
    _ = δ := mul_div_cancel₀ _ (by positivity)

private theorem ofReal_exp_mono {a b : ℝ} (h : a ≤ b) :
    ENNReal.ofReal (Real.exp a) ≤ ENNReal.ofReal (Real.exp b) :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)

/-- The defects, the inner oscillations and the outer columns: one term per block. -/
theorem exists_blockTerms_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar)
    (u δ : ℝ) (hu : 0 ≤ u) (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ (P : ℕ), L + 4 ≤ P → ∀ (x : Vec d) (l₀ : ℤ) (S : ℕ) (ν : ℝ), 0 ≤ ν →
          ν ≤ u * γ ^ (-(1 / 2) : ℝ) →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (ν * ∑ j ∈ Finset.Icc 1 S,
            (blockDefect M L x (l₀ + j * P) ω + blockInner M L x (l₀ + j * P) ω))) ∂M.P.toMeasure ≤
              ENNReal.ofReal (Real.exp (δ * (P * (S + 2)))) ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp (ν * ∑ j ∈ Finset.Icc 1 S,
            (outerColumn M.gamma ω x (l₀ + (j : ℕ) * (P : ℤ))).toReal)) ∂M.P.toMeasure ≤
              ENNReal.ofReal (Real.exp (δ * (P * (S + 2)))) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_blockSum_exp_moment_le d hd hcstar
  obtain ⟨C₂, hC₂, h₂⟩ := exists_outerSum_exp_moment_le
  refine ⟨⌈(C₁ + C₂) * (u + u ^ 2) / δ⌉₊, fun L hL ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, h₁⟩ := h₁ L
  refine ⟨min γ₀ 1, lt_min hγ₀ one_pos, fun γ M hM hR hγ P hP x l₀ S ν hν hνu ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain ⟨b₁, b₂, -, -, -⟩ := charge_bounds hγ0 (hγ.trans (min_le_right _ _)) hu hν hνu
  have hLP : (L : ℝ) ≤ P := by exact_mod_cast (by lia : L ≤ P)
  have hP₁ : (C₁ + C₂) * (u + u ^ 2) ≤ δ * P := by
    rw [mul_comm δ, ← div_le_iff₀ hδ]
    exact (Nat.le_ceil _).trans ((Nat.cast_le.2 hL).trans hLP)
  have hS : ((Finset.Icc 1 S).card : ℝ) = S := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have final {C : ℝ} (hC : 0 ≤ C) (hCC : C ≤ C₁ + C₂) :
      C * (ν * √γ + ν ^ 2 * γ) * (Finset.Icc 1 S).card ≤ δ * (P * (S + 2)) := by
    rw [hS]
    calc _ ≤ (C₁ + C₂) * (u + u ^ 2) * S := by gcongr
      _ ≤ δ * P * S := mul_le_mul_of_nonneg_right hP₁ (Nat.cast_nonneg S)
      _ ≤ _ := by
        have : 0 ≤ δ * P := by positivity
        linarith only [this]
  constructor
  · exact (h₁ M γ hM hR (hγ.trans (min_le_left _ _)) x l₀ P hP _ ν hν).trans
      (ofReal_exp_mono (final hC₁.le (le_add_of_nonneg_right hC₂.le)))
  · have hinj : Function.Injective fun j : ℕ ↦ l₀ + (j : ℕ) * (P : ℤ) := fun i j hij ↦ by
      have h₃ : (i : ℤ) * P = j * P := add_left_cancel hij
      exact_mod_cast mul_right_cancel₀ (by exact_mod_cast (by lia : P ≠ 0)) h₃
    refine (h₂ d M x _ hinj (Finset.Icc 1 S) ν hν).trans (ofReal_exp_mono ?_)
    rw [show M.gamma = γ from hM.1]
    exact final hC₂.le (le_add_of_nonneg_left hC₁.le)

/-- The failures of the third condition. -/
theorem exists_thirdFailure_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar)
    (u δ : ℝ) (hu : 0 ≤ u) (hδ : 0 < δ) (L : ℕ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (P : ℕ), L + 4 ≤ P → ∀ (x : Vec d) (l₀ : ℤ) (S : ℕ) (ν : ℝ), 0 ≤ ν →
        ν ≤ u * γ ^ (-(1 / 2) : ℝ) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (ν * thirdFailureCount M L P x l₀ S ω)) ∂M.P.toMeasure ≤
          ENNReal.ofReal (Real.exp (δ * (P * (S + 2)))) := by
  classical
  obtain ⟨c, hc, h⟩ := exists_third_failure_count_moment_le d hd hcstar
  obtain ⟨γ₁, hγ₁, h⟩ := h L
  let c' := c / (L + 1)
  have hc' : 0 < c' := by positivity
  obtain ⟨γ₂, hγ₂, hγ₂₁, h₂⟩ := exists_small hu (half_pos hc')
  refine ⟨min (min γ₁ γ₂) (δ * c' / 8), lt_min (lt_min hγ₁ hγ₂) (by positivity),
    fun γ M hM hγ P hP x l₀ S ν hν hνu ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ₂' : γ ≤ γ₂ := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨-, -, b₃, -, -⟩ := charge_bounds hγ0 (hγ₂'.trans hγ₂₁) hu hν hνu
  simp only [thirdFailureCount_eq]
  refine (h M γ hM (hγ.trans ((min_le_left _ _).trans (min_le_left _ _))) x l₀ P hP
    (Finset.Icc 1 S) ν).trans (ofReal_exp_mono ?_)
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  have h₃ : ν + -c / (γ * (L + 1)) ≤ -(c' / 2 / γ) := by
    have h₄ : ν ≤ c' / 2 / γ := by
      rw [le_div_iff₀ hγ0]
      exact b₃.trans (h₂ γ hγ0 hγ₂')
    have h₅ : -c / (γ * (L + 1)) = -(c' / 2 / γ) - c' / 2 / γ := by
      dsimp only [c']
      field_simp
      ring
    linarith only [h₄, h₅]
  have h₆ : Real.exp ν * (4 * Real.exp (-c / (γ * (L + 1)))) ≤ δ := by
    calc _ = 4 * Real.exp (ν + -c / (γ * (L + 1))) := by rw [Real.exp_add]; ring
      _ ≤ 4 * Real.exp (-(c' / 2 / γ)) := by gcongr
      _ ≤ 4 * (c' / 2 / γ)⁻¹ := by
        rw [Real.exp_neg]
        have h₇ : 0 < c' / 2 / γ := by positivity
        have h₈ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (c' / 2 / γ))
        gcongr
      _ = 8 * γ / c' := by field_simp; norm_num
      _ ≤ δ := by
        rw [div_le_iff₀ hc']
        linarith only [hγ.trans (min_le_right _ _)]
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (by lia : 1 ≤ P)
  calc _ ≤ δ * S := mul_le_mul_of_nonneg_right h₆ (Nat.cast_nonneg S)
    _ ≤ δ * (P * (S + 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ hδ.le
      have : (S : ℝ) + 2 ≤ P * (S + 2) := le_mul_of_one_le_left (by positivity) hP1
      linarith only [this]

/-- The terms with the weights of the blocks: the length `L` compensates the number `g + L_h` of
the scales with weight one. -/
theorem exists_weightedTerms_moment (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (u δ : ℝ), 0 ≤ u → 0 < δ → ∀ A : ℕ, ∃ L₀ : ℕ, ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ (P : ℕ), L₀ ≤ P → 1 ≤ P → ∀ (Lh : ℤ) (x : Vec d) (l₀ : ℤ) (S : ℕ) (ν : ℝ), 0 ≤ ν →
          ν ≤ u * γ ^ (-(1 / 2) : ℝ) →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (ν * ∑ r ∈ Finset.Ioc l₀ (l₀ + S * (P : ℤ)),
            blockWeight P l₀ A r * mainRootRow M Lh x r ω)) ∂M.P.toMeasure ≤
              ENNReal.ofReal (Real.exp (δ * (P * (S + 2)) + C₀)) ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp (ν * ∑ r ∈ Finset.Ioc l₀ (l₀ + S * (P : ℤ)),
            blockWeight P l₀ A r * √(blockPi M.gamma x ω r).toReal)) ∂M.P.toMeasure ≤
              ENNReal.ofReal (Real.exp (δ * (P * (S + 2)) + C₀)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_mainRow_moment d cstar hcstar
  obtain ⟨C₂, hC₂, h₂⟩ := exists_piSum_exp_moment_le d (s := 1 / 1024) (by norm_num)
  obtain ⟨Cw, hCw, hw⟩ := exists_sum_blockWeight_le
  have hC₁0 := zero_le_one.trans hC₁
  refine ⟨C₁, hC₁0, fun u δ hu hδ A ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, h₁⟩ := h₁ (u + 1) (by positivity)
  obtain ⟨γ₂, hγ₂, hγ₂₁, hs⟩ := exists_small (C := C₁ * (u + 1)) (by positivity) (half_pos hδ)
  let Z := (C₁ + C₂) * (u + u ^ 2) * (A + Cw)
  refine ⟨⌈Z / (δ / 2)⌉₊, min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro γ M hM hR hγ P hP hP1 Lh x l₀ S ν hν hνu
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ₂' : γ ≤ γ₂ := hγ.trans (min_le_right _ _)
  obtain ⟨b₁, b₂, -, b₄, b₅⟩ := charge_bounds hγ0 (hγ₂'.trans hγ₂₁) hu hν hνu
  have hP1' : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hZ : Z ≤ δ / 2 * P := by
    rw [mul_comm (δ / 2), ← div_le_iff₀ (half_pos hδ)]
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 hP)
  let W := ∑ r ∈ Finset.Ioc l₀ (l₀ + S * (P : ℤ)), blockWeight P l₀ A r
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun r _ ↦ (blockWeight_mem P l₀ A r).1
  have hW : W ≤ (A + Cw) * S := hw P l₀ A S
  have hsum {C : ℝ} (hC : 0 ≤ C) (hCC : C ≤ C₁ + C₂) :
      C * ((ν * √γ + ν ^ 2 * γ) * W) ≤ δ / 2 * (P * (S + 2)) := by
    calc _ ≤ (C₁ + C₂) * ((u + u ^ 2) * ((A + Cw) * S)) := by gcongr
      _ = Z * S := by dsimp only [Z]; ring
      _ ≤ δ / 2 * P * S := mul_le_mul_of_nonneg_right hZ (Nat.cast_nonneg S)
      _ ≤ _ := by
        have : 0 ≤ δ * P := by positivity
        linarith only [this]
  have hN : 0 ≤ (P : ℝ) * (S + 2) := by positivity
  constructor
  · refine ((h₁ γ M hM hR (hγ.trans (min_le_left _ _)) Lh x).2 l₀ (l₀ + S * (P : ℤ)) _ _ ν
      (le_add_of_nonneg_right (by positivity)) Finset.Ioc_subset_Icc_self
      (fun r _ ↦ blockWeight_mem P l₀ A r) hν b₄).2.trans (ofReal_exp_mono ?_)
    rw [one_mul]
    push_cast
    have h₃ := hsum hC₁0 (le_add_of_nonneg_right hC₂.le)
    have h₄ := remainder_le (l₀ := l₀) (S := S) hC₁0 hP1 b₅ hu (hs γ hγ0 hγ₂')
    linarith only [h₃, h₄]
  · refine (h₂ M x (Finset.Ioc l₀ (l₀ + S * (P : ℤ))) (blockWeight P l₀ A)
      (fun r _ ↦ blockWeight_mem P l₀ A r) ν hν).trans (ofReal_exp_mono ?_)
    rw [show M.gamma = γ from hM.1, mul_assoc]
    have h₃ := hsum hC₂.le (le_add_of_nonneg_left hC₁0)
    have : 0 ≤ δ / 2 * (P * (S + 2)) := by positivity
    linarith only [h₃, this, hC₁0]

/-- The square roots of the homogenized columns: the parameter `ε` compensates the length. -/
theorem exists_homRoot_moment (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ C₀ Chom : ℝ, 0 ≤ C₀ ∧ ∀ (u δ : ℝ), 0 ≤ u → 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ε ≤ ε₀ → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ (P : ℕ), 1 ≤ P → ∀ (Lh : ℤ), 0 ≤ Lh → Chom * |Real.log ε| ≤ Lh →
          ∀ (x : Vec d) (l₀ : ℤ) (S : ℕ) (ν : ℝ), 0 ≤ ν → ν ≤ u * γ ^ (-(1 / 2) : ℝ) →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (ν * ∑ r ∈ Finset.Ioc l₀ (l₀ + S * (P : ℤ)),
            1 * homRootRow M Lh x r ω)) ∂M.P.toMeasure ≤
              ENNReal.ofReal (Real.exp (δ * (P * (S + 2)) + C₀)) := by
  obtain ⟨C₁, Chom, hC₁, -, h₁⟩ := exists_homRow_moment d cstar hcstar
  have hC₁0 := zero_lt_one.trans_le hC₁
  refine ⟨C₁, Chom, hC₁0.le, fun u δ hu hδ ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hε₀₁, hsε⟩ := exists_small (C := C₁ * (u + u ^ 2)) (by positivity) (half_pos hδ)
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, h₁⟩ := h₁ (u + 1) (by positivity)
  obtain ⟨γ₂, hγ₂, hγ₂₁, hs⟩ := exists_small (C := C₁ * (u + 1)) (by positivity) (half_pos hδ)
  refine ⟨min (min γ₁ γ₂) (ε / C₁), lt_min (lt_min hγ₁ hγ₂) (div_pos hε.1 hC₁0), ?_⟩
  intro γ M hM hR hγ P hP1 Lh hLh hLhε x l₀ S ν hν hνu
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ₂' : γ ≤ γ₂ := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨b₁, b₂, -, b₄, b₅⟩ := charge_bounds hγ0 (hγ₂'.trans hγ₂₁) hu hν hνu
  have hP1' : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hN : 0 ≤ (P : ℝ) * (S + 2) := by positivity
  refine ((h₁ γ M hM hR (hγ.trans ((min_le_left _ _).trans (min_le_left _ _))) ε hε
    (hγ.trans (min_le_right _ _)) Lh hLh hLhε x).2 l₀ (l₀ + S * (P : ℤ)) _ (fun _ ↦ 1) ν
      (le_add_of_nonneg_right (by positivity)) Finset.Ioc_subset_Icc_self
      (fun r _ ↦ ⟨zero_le_one, le_rfl⟩) hν b₄).2.trans (ofReal_exp_mono ?_)
  have hcard : ∑ r ∈ Finset.Ioc l₀ (l₀ + S * (P : ℤ)), (1 : ℝ) = P * S := by
    rw [Finset.sum_const, Int.card_Ioc, nsmul_eq_mul, mul_one, add_sub_cancel_left, mul_comm]
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) (Int.toNat_natCast (P * S))
  rw [hcard]
  push_cast
  have hε1 : ε ≤ 1 := hε.2.trans (by norm_num)
  have hεs : ε ≤ √ε := by
    have := Real.sqrt_le_one.2 hε1
    calc ε = √ε * √ε := (Real.mul_self_sqrt hε.1.le).symm
      _ ≤ _ := mul_le_of_le_one_left (Real.sqrt_nonneg _) this
  have h₃ : C₁ * ((ν * √(ε * γ) + ν ^ 2 * (ε * γ)) * (P * S)) ≤ δ / 2 * (P * (S + 2)) := by
    have h₅ : ν * √(ε * γ) + ν ^ 2 * (ε * γ) ≤ (u + u ^ 2) * √ε := by
      rw [Real.sqrt_mul hε.1.le]
      have h₆ := mul_le_mul_of_nonneg_right b₁ (Real.sqrt_nonneg ε)
      have h₇ := mul_le_mul b₂ hεs hε.1.le (sq_nonneg u)
      linarith only [h₆, h₇]
    calc _ ≤ C₁ * ((u + u ^ 2) * √ε * (P * (S + 2))) := by
          gcongr
          exact le_add_of_nonneg_right zero_le_two
      _ = C₁ * (u + u ^ 2) * √ε * (P * (S + 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hsε ε hε.1 hεε₀) hN
  have h₄ := remainder_le (l₀ := l₀) (S := S) hC₁0.le hP1 b₅ hu (hs γ hγ0 hγ₂')
  linarith only [h₃, h₄]

/-- The linear terms: the smallness of `γ` suffices. -/
theorem exists_linearTerms_moment (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ C₀ Chom : ℝ, 0 ≤ C₀ ∧ ∀ (u δ : ℝ), 0 ≤ u → 0 < δ → ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ (P : ℕ), 1 ≤ P → ∀ (Lh : ℤ), 0 ≤ Lh → Chom * |Real.log ε| ≤ Lh →
          ∀ (x : Vec d) (l₀ : ℤ) (S : ℕ) (ν : ℝ), 0 ≤ ν → ν ≤ u * γ ^ (-(1 / 2) : ℝ) →
          let I := Finset.Ioc (l₀ - P) (l₀ + (S + 1) * (P : ℤ))
          let B := ENNReal.ofReal (Real.exp (δ * (P * (S + 2)) + C₀))
          ∫⁻ ω, ENNReal.ofReal (Real.exp (ν * ∑ r ∈ I, 1 * mainRow M Lh x r ω)) ∂M.P.toMeasure ≤ B ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp (ν * ∑ r ∈ I, 1 * homRow M Lh x r ω)) ∂M.P.toMeasure ≤ B ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp (ν * ∑ r ∈ I, (blockPi M.gamma x ω r).toReal))
            ∂M.P.toMeasure ≤ B := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_mainRow_moment d cstar hcstar
  obtain ⟨C₂, Chom, hC₂, -, h₂⟩ := exists_homRow_moment d cstar hcstar
  obtain ⟨C₃, hC₃, h₃⟩ := exists_piLinear_exp_moment_le d (s := 1 / 1024) (by norm_num)
  let C := C₁ + C₂ + C₃
  have hC₁C : C₁ ≤ C := by dsimp only [C]; linarith only [hC₂, hC₃]
  have hC₂C : C₂ ≤ C := by dsimp only [C]; linarith only [hC₁, hC₃]
  have hC₃C : C₃ ≤ C := by dsimp only [C]; linarith only [hC₁, hC₂]
  have hC : 1 ≤ C := hC₁.trans hC₁C
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨C, Chom, hC0.le, fun u δ hu hδ ε hε ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, h₁⟩ := h₁ (u + 1) (by positivity)
  obtain ⟨γ₂, hγ₂, h₂⟩ := h₂ (u + 1) (by positivity)
  obtain ⟨γ₃, hγ₃, hγ₃₁, hs⟩ := exists_small (C := C * (u + 1)) (by positivity)
    (show 0 < min 1 (δ / 4) from lt_min one_pos (by positivity))
  refine ⟨min (min γ₁ γ₂) (min γ₃ (ε / C₂)), lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃
    (div_pos hε.1 (zero_lt_one.trans_le hC₂))), ?_⟩
  intro γ M hM hR hγ P hP1 Lh hLh hLhε x l₀ S ν hν hνu I B
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ₃' : γ ≤ γ₃ := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨-, -, b₃, b₄, b₅⟩ := charge_bounds hγ0 (hγ₃'.trans hγ₃₁) hu hν hνu
  have hP1' : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hN : 0 ≤ (P : ℝ) * (S + 2) := by positivity
  have hsm := hs γ hγ0 hγ₃'
  have hs₁ := hsm.trans (min_le_left _ _)
  have hs₂ := hsm.trans (min_le_right _ _)
  have b₃' : ν * γ ≤ (u + 1) * √γ := b₃.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _))
  have hνγ : 0 ≤ ν * γ := by positivity
  have hcond {D : ℝ} (hDC : D ≤ C) : D * ν * γ ≤ 1 := by
    rw [mul_assoc]
    refine (mul_le_mul hDC b₃' hνγ hC0.le).trans ?_
    rwa [← mul_assoc]
  have hcardN : I.card = P * (S + 2) := by
    dsimp only [I]
    rw [Int.card_Ioc, show l₀ + ((S : ℤ) + 1) * P - (l₀ - P) = ((P * (S + 2) : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  have hcard : (I.card : ℝ) = P * (S + 2) := by
    rw [hcardN]
    push_cast
    rfl
  have hsum : ∑ r ∈ I, (1 : ℝ) = P * (S + 2) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have hlen : ((l₀ + ((S : ℤ) + 1) * P : ℤ) : ℝ) - ((l₀ - P : ℤ) : ℝ) + 1 ≤ 2 * (P * (S + 2)) := by
    push_cast
    have : (1 : ℝ) ≤ P * (S + 2) := one_le_mul_of_one_le_of_one_le hP1' (by
      have : (0 : ℝ) ≤ S := Nat.cast_nonneg S
      linarith only [this])
    linarith only [this]
  have hlen0 : 0 ≤ ((l₀ + ((S : ℤ) + 1) * P : ℤ) : ℝ) - ((l₀ - P : ℤ) : ℝ) + 1 := by
    push_cast
    linarith only [hN]
  have hlo : l₀ - P ≤ l₀ + ((S : ℤ) + 1) * P := by
    have h₁ : (0 : ℤ) ≤ P := Int.natCast_nonneg P
    have h₂ : (0 : ℤ) ≤ ((S : ℤ) + 1) * P := by positivity
    linarith only [h₁, h₂]
  have hrow {D : ℝ} (hD : 0 ≤ D) (hDC : D ≤ C) : D * (ν * γ * ∑ r ∈ I, (1 : ℝ) +
      (ν * γ ^ 2 + γ ^ 10) * (((l₀ + ((S : ℤ) + 1) * P : ℤ) : ℝ) - ((l₀ - P : ℤ) : ℝ) + 1) + 1) ≤
        δ * (P * (S + 2)) + C := by
    rw [hsum]
    calc _ ≤ C * ((u + 1) * √γ * (P * (S + 2)) + (u + 1) * √γ * (2 * (P * (S + 2))) + 1) := by
          gcongr
      _ = 3 * (C * (u + 1) * √γ) * (P * (S + 2)) + C := by ring
      _ ≤ 3 * (δ / 4) * (P * (S + 2)) + C := by gcongr
      _ ≤ _ := by
          have := mul_nonneg hδ.le hN
          linarith only [this]
  refine ⟨?_, ?_, ?_⟩
  · exact (((h₁ γ M hM hR (hγ.trans ((min_le_left _ _).trans (min_le_left _ _))) Lh x).2 (l₀ - P)
      (l₀ + ((S : ℤ) + 1) * P) I (fun _ ↦ 1) ν hlo Finset.Ioc_subset_Icc_self
      (fun r _ ↦ ⟨zero_le_one, le_rfl⟩) hν b₄).1 (hcond hC₁C)).trans
        (ofReal_exp_mono (hrow (zero_le_one.trans hC₁) hC₁C))
  · exact (((h₂ γ M hM hR (hγ.trans ((min_le_left _ _).trans (min_le_right _ _))) ε hε
      (hγ.trans ((min_le_right _ _).trans (min_le_right _ _))) Lh hLh hLhε x).2 (l₀ - P)
      (l₀ + ((S : ℤ) + 1) * P) I (fun _ ↦ 1) ν hlo Finset.Ioc_subset_Icc_self
      (fun r _ ↦ ⟨zero_le_one, le_rfl⟩) hν b₄).1 (hcond hC₂C)).trans
        (ofReal_exp_mono (hrow (zero_le_one.trans hC₂) hC₂C))
  · refine (h₃ M x I ν hν ?_).trans (ofReal_exp_mono ?_)
    · rw [show M.gamma = γ from hM.1]
      exact hcond hC₃C
    · rw [show M.gamma = γ from hM.1, hcard]
      calc _ = C₃ * (ν * γ) * (P * (S + 2)) := by ring
        _ ≤ C * ((u + 1) * √γ) * (P * (S + 2)) := by gcongr
        _ = C * (u + 1) * √γ * (P * (S + 2)) := by ring
        _ ≤ δ / 4 * (P * (S + 2)) := mul_le_mul_of_nonneg_right hs₂ hN
        _ ≤ _ := by
          have := mul_nonneg hδ.le hN
          linarith only [this, hC0]

end QuenchedIntermittency.OrderMoment
