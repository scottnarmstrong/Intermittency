module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Conventions.Limit
import QuenchedIntermittency.Ext.UpdB.Extended.Root
import QuenchedIntermittency.Ext.UpdB.OrderWideScale.Window

/-! # The structure functions at a small viscosity, over a fixed range of scales

§11, Step 8.5. For fixed scales `n < m` and a sufficiently small viscosity, the structure functions between
the two scales are positive and finite, nondecreasing up to a factor two, and comparable with that of the
domain up to an exponential in the number of scales. The three facts pass from the inviscid structure
function, whose scale inequality holds at every order `2 ≤ p ≤ Λ γ ^ (-1/2)`. -/

public section

open Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- For small `γ` the orders up to `Λ γ ^ (-1/2)` lie strictly below `γ ^ (-3/4)`. -/
theorem order_wide_lt_extended {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      Λ * γ ^ (-(1 / 2 : ℝ)) < γ ^ (-1 + 1 / 4 : ℝ) := by
  refine ⟨(2 * Λ)⁻¹ ^ (4 : ℝ), by positivity, fun γ hγ hle ↦ ?_⟩
  have h₁ : γ ^ (1 / 4 : ℝ) ≤ (2 * Λ)⁻¹ := by
    have h := Real.rpow_le_rpow hγ.le hle (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
      Real.rpow_one] at h
  have h₂ : Λ * γ ^ (1 / 4 : ℝ) < 1 := by
    have h := mul_le_mul_of_nonneg_left h₁ hΛ.le
    have h' : Λ * (2 * Λ)⁻¹ = 1 / 2 := by field_simp
    linarith only [h, h']
  rw [show (-(1 / 2 : ℝ)) = 1 / 4 + (-1 + 1 / 4) by norm_num, Real.rpow_add hγ, ← mul_assoc]
  exact mul_lt_of_lt_one_left (Real.rpow_pos_of_pos hγ _) h₂

/-- The inviscid inputs: positivity, finiteness, monotonicity and the scale inequality with a constant which
depends on the disorder and on the order. -/
theorem order_inviscid_inputs (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p ∈ Set.Icc 2 (Λ * γ ^ (-(1 / 2 : ℝ))),
      ∃ b E : ℝ, 0 < b ∧ 0 ≤ E ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (N K : ℤ) (hN : 2 ≤ N) (hNK : N ≤ K),
        0 < inviscidStructureFn M e' p N hN ∧ inviscidStructureFn M e' p N hN < ⊤ ∧
        inviscidStructureFn M e' p N hN ≤ inviscidStructureFn M e' p K (hN.trans hNK) ∧
        ENNReal.ofReal (b * (3 : ℝ) ^ (-(E * ((K - N : ℤ) : ℝ)))) *
          inviscidStructureFn M e' p K (hN.trans hNK) ≤ inviscidStructureFn M e' p N hN := by
  obtain ⟨Creg, hCreg, H₁⟩ := orderWide_scale_floor d hd cstar hcstar
  obtain ⟨C, hC, γ₁, hγ₁, H₁⟩ := H₁ 1 one_pos Λ hΛ 10 le_rfl (by norm_num)
  obtain ⟨γ₂, hγ₂, H₂⟩ := orderRoot_bounds d hd cstar hcstar (δ := 1 / 4) (by norm_num)
  obtain ⟨γ₃, hγ₃, H₃⟩ := order_wide_lt_extended hΛ
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, fun γ hγ hle p hp ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hle₁, hle₂, hle₃⟩ := hle
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hp₀ : 0 ≤ p := zero_le_two.trans hp.1
  obtain ⟨_, -, H₂⟩ := H₂ γ hγ hle₂ p ⟨hp.1, hp.2.trans (H₃ γ hγ hle₃).le⟩
  let E := p * orderFloorRate Creg 1 γ (p / (1 - 2 / (10 : ℕ)))
  refine ⟨(C ^ p)⁻¹, |E|, by positivity, abs_nonneg _, fun M hM hrot e' he N K hN hNK ↦ ?_⟩
  obtain ⟨hseq, hmono, hroot, -⟩ := H₂ M hM hrot e' he
  have hval (L : ℤ) (hL : 2 ≤ L) :
      inviscidStructureFn M e' p L hL = ENNReal.ofReal (orderRoot M e' p L.toNat ^ p) := by
    rw [exexistSeq_eq M e' p hL (n := L.toNat) (by omega), hseq]
  have hscale := (H₁ γ hγ hle₁ M hM hrot e' he).2 p hp K (hN.trans hNK) (K - N) (by omega) (by omega)
  have hKN : inviscidStructureFn M e' p (K - (K - N)) (by omega) = inviscidStructureFn M e' p N hN := by
    congr 1
    omega
  rw [hKN] at hscale
  have h₀ (L : ℕ) : 0 < orderRoot M e' p L := (by norm_num : (0 : ℝ) < 3 / 4).trans_le (hroot L)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hval]
    exact ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (h₀ _) _)
  · rw [hval]
    exact ENNReal.ofReal_lt_top
  · rw [hval, hval]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (h₀ _).le (hmono (Int.toNat_le_toNat hNK)) hp₀)
  · refine (mul_le_mul_right hscale _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.2 ?_)
    have hs : (0 : ℝ) ≤ ((K - N : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ K - N)
    have h := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 3)
      (show -(|E| * ((K - N : ℤ) : ℝ)) + E * ((K - N : ℤ) : ℝ) ≤ 0 by
        nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self E) hs])
    rw [Real.rpow_add (by norm_num)] at h
    calc _ = (C ^ p)⁻¹ * C ^ p * ((3 : ℝ) ^ (-(|E| * ((K - N : ℤ) : ℝ))) *
          (3 : ℝ) ^ (E * ((K - N : ℤ) : ℝ))) := by ring
      _ ≤ 1 := by rwa [inv_mul_cancel₀ (by positivity), one_mul]

/-- For fixed scales and all sufficiently small viscosities, the structure functions at the scales
`n + 2 ≤ l ≤ m` are positive, finite, nondecreasing in `l` up to the factor two, and at least the
fraction `b 3 ^ (-E (m - l))` of the one at the scale `m`. The constants `b` and `E` depend only on
the disorder and on the order. -/
theorem order_viscous_structure (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p ∈ Set.Icc 2 (Λ * γ ^ (-(1 / 2 : ℝ))),
      ∃ b E : ℝ, 0 < b ∧ 0 ≤ E ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ n m : ℤ,
        ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
          let S (l : ℤ) (h : n + 2 ≤ l) := structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p l n h
          (∀ l (h : n + 2 ≤ l), l ≤ m → S l h ≠ 0 ∧ S l h ≠ ⊤) ∧
          (∀ l l' (h : n + 2 ≤ l) (h' : l ≤ l'), l' ≤ m → S l h ≤ 2 * S l' (h.trans h')) ∧
          ∀ l (h : n + 2 ≤ l) (hm : l ≤ m),
            ENNReal.ofReal (b * (3 : ℝ) ^ (-(E * ((m - l : ℤ) : ℝ)))) * S m (h.trans hm) ≤ S l h := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := order_inviscid_inputs d hd cstar hcstar hΛ
  obtain ⟨γ₂, hγ₂, H₂⟩ := exconv_limit d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle p hp ↦ ?_⟩
  obtain ⟨b, E, hb, hE, H₁⟩ := H₁ γ hγ (hle.trans (min_le_left ..)) p hp
  refine ⟨b / 2, E, by positivity, hE, fun M hM hrot e' he n m ↦ ?_⟩
  have hlim := H₂ γ hγ (hle.trans (min_le_right ..)) M hM hrot e' he p hp.1
  have H (l l' : ℤ) (h : n + 2 ≤ l) (h' : l ≤ l') := H₁ M hM hrot e' he (l - n) (l' - n)
    (by omega) (by omega)
  have hfin := Set.finite_Icc (n + 2) m
  have e₁ : ∀ l ∈ Set.Icc (n + 2) m, ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
      ∀ h : n + 2 ≤ l, structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p l n h ≠ 0 ∧
        structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p l n h ≠ ⊤ := fun l hl ↦ by
    obtain ⟨h₀, h₁, -⟩ := H l l hl.1 le_rfl
    filter_upwards [(hlim l n hl.1).eventually_ne h₀.ne', (hlim l n hl.1).eventually_ne h₁.ne]
      with ν h₂ h₃ _ using ⟨h₂, h₃⟩
  have e₂ : ∀ l ∈ Set.Icc (n + 2) m, ∀ l' ∈ Set.Icc (n + 2) m,
      ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0), ∀ (h : n + 2 ≤ l) (h' : l ≤ l'),
        structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p l n h ≤
          2 * structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p l' n (h.trans h') :=
    fun l hl l' hl' ↦ by
    by_cases h' : l ≤ l'
    swap
    · exact Eventually.of_forall fun _ _ h ↦ absurd h h'
    obtain ⟨h₀, h₁, h₂, -⟩ := H l l' hl.1 h'
    have h₃ : inviscidStructureFn M e' p (l - n) (by have := hl.1; omega) <
        2 * inviscidStructureFn M e' p (l' - n) (by have := hl'.1; omega) := by
      refine lt_of_lt_of_le ?_ (mul_le_mul_right h₂ 2)
      rw [two_mul]
      exact ENNReal.lt_add_right h₁.ne h₀.ne'
    filter_upwards [(hlim l n hl.1).eventually_lt
      (ENNReal.Tendsto.const_mul (hlim l' n hl'.1) (Or.inr (by norm_num))) h₃] with ν hν _ _ using hν.le
  have e₃ : ∀ l ∈ Set.Icc (n + 2) m, ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
      ∀ (h : n + 2 ≤ l) (hm : l ≤ m), ENNReal.ofReal (b / 2 * (3 : ℝ) ^ (-(E * ((m - l : ℤ) : ℝ)))) *
        structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p m n (h.trans hm) ≤
          structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p l n h := fun l hl ↦ by
    obtain ⟨h₀, h₁, -, h₂⟩ := H l m hl.1 hl.2
    have h₃ : ENNReal.ofReal (b / 2 * (3 : ℝ) ^ (-(E * ((m - l : ℤ) : ℝ)))) *
        inviscidStructureFn M e' p (m - n) (by have := hl.1; have := hl.2; omega) <
        inviscidStructureFn M e' p (l - n) (by have := hl.1; omega) := by
      rw [show m - n - (l - n) = m - l by omega] at h₂
      rw [show b / 2 * (3 : ℝ) ^ (-(E * ((m - l : ℤ) : ℝ))) =
          1 / 2 * (b * (3 : ℝ) ^ (-(E * ((m - l : ℤ) : ℝ)))) by ring,
        ENNReal.ofReal_mul (by norm_num), mul_assoc]
      refine (mul_le_mul_right h₂ _).trans_lt ?_
      rw [show ENNReal.ofReal (1 / 2) = 2⁻¹ by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat], ← ENNReal.div_eq_inv_mul]
      exact ENNReal.half_lt_self h₀.ne' h₁.ne
    filter_upwards [(ENNReal.Tendsto.const_mul (hlim m n (hl.1.trans hl.2))
      (Or.inr ENNReal.ofReal_ne_top)).eventually_lt (hlim l n hl.1) h₃] with ν hν _ _ using hν.le
  filter_upwards [(eventually_all_finite hfin).2 e₁,
    (eventually_all_finite hfin).2 fun l hl ↦ (eventually_all_finite hfin).2 (e₂ l hl),
    (eventually_all_finite hfin).2 e₃] with ν h₁ h₂ h₃
  exact ⟨fun l h hm ↦ h₁ l ⟨h, hm⟩ h,
    fun l l' h h' hm ↦ h₂ l ⟨h, h'.trans hm⟩ l' ⟨h.trans h', hm⟩ h h',
    fun l h hm ↦ h₃ l ⟨h, hm⟩ h hm⟩

end QuenchedIntermittency
