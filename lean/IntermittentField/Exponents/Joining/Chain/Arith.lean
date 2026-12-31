module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Ext.Scale.FaceGe
import IntermittentField.Ext.Scale.Mono

/-!
# Joining, Step 2: the final arithmetic (08:226–228)

The averaged window bound
`𝒮⁰_p(N) ≤ C₁ (N+3)^{30p} 3^{(d+γ) g p/2} 𝒮⁰_p(N₂) 𝒮⁰_p(N₁ - g) + C₁`, with `g = h + ⌈2 log₃(N+2)⌉`, gives
`𝒮⁰_p(N) ≤ C (N+3)^{p(40+d+γ)} 𝒮⁰_p(N₁) 𝒮⁰_p(N₂)` by `3^g ≤ 3^{h+1}(N+2)²`, the monotonicity
`𝒮⁰_p(N₁ - g) ≤ 𝒮⁰_p(N₁)` and `𝒮⁰_p ≥ (3/4)^p`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- `3^{(d+γ) g p / 2} (N+3)^{30 p} ≤ 3^{(h+1)(d+γ)p/2} (N+3)^{p(40+d+γ)}` for `g = h + ⌈2 log₃(N+2)⌉`. -/
theorem exjchain_pow_le {γ p N : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hN : 4 ≤ N) (d h : ℕ) :
    (3 : ℝ) ^ (((d : ℝ) + γ) * ((h : ℝ) + ⌈2 * Real.logb 3 (N + 2)⌉) * p / 2) * (N + 3) ^ (30 * p) ≤
      (3 : ℝ) ^ (((h : ℝ) + 1) * ((d : ℝ) + γ) * p / 2) * (N + 3) ^ (p * (40 + d + γ)) := by
  have hq : 0 ≤ ((d : ℝ) + γ) * p / 2 := by positivity
  have hN2 : (0 : ℝ) < N + 2 := by linarith
  have hlog : 0 ≤ Real.logb 3 (N + 2) := Real.logb_nonneg (by norm_num) (by linarith)
  have hceil := Int.ceil_lt_add_one (2 * Real.logb 3 (N + 2))
  have h1 : (3 : ℝ) ^ ((h : ℝ) + ⌈2 * Real.logb 3 (N + 2)⌉) ≤ 3 ^ ((h : ℝ) + 1) * (N + 2) ^ 2 := by
    calc (3 : ℝ) ^ ((h : ℝ) + ⌈2 * Real.logb 3 (N + 2)⌉)
        ≤ 3 ^ ((h : ℝ) + 1 + 2 * Real.logb 3 (N + 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by
          rw [Real.rpow_add (by norm_num), mul_comm 2, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hN2, Real.rpow_two]
  have h2 : (3 : ℝ) ^ (((d : ℝ) + γ) * ((h : ℝ) + ⌈2 * Real.logb 3 (N + 2)⌉) * p / 2) ≤
      (3 : ℝ) ^ (((h : ℝ) + 1) * ((d : ℝ) + γ) * p / 2) * (N + 2) ^ (((d : ℝ) + γ) * p) := by
    have e : ∀ x : ℝ, (3 : ℝ) ^ (((d : ℝ) + γ) * x * p / 2) = ((3 : ℝ) ^ x) ^ (((d : ℝ) + γ) * p / 2) := by
      intro x
      rw [← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [e]
    calc _ ≤ ((3 : ℝ) ^ ((h : ℝ) + 1) * (N + 2) ^ 2) ^ (((d : ℝ) + γ) * p / 2) :=
          Real.rpow_le_rpow (by positivity) h1 hq
      _ = ((3 : ℝ) ^ ((h : ℝ) + 1)) ^ (((d : ℝ) + γ) * p / 2) * (N + 2) ^ (((d : ℝ) + γ) * p) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (N + 2) 2,
            ← Real.rpow_mul hN2.le]
          congr 2
          push_cast
          ring
      _ = _ := by rw [← Real.rpow_mul (by norm_num)]; ring_nf
  have hN3 : (1 : ℝ) ≤ N + 3 := by linarith
  calc _ ≤ (3 : ℝ) ^ (((h : ℝ) + 1) * ((d : ℝ) + γ) * p / 2) * (N + 2) ^ (((d : ℝ) + γ) * p) *
        (N + 3) ^ (30 * p) := by gcongr
    _ ≤ (3 : ℝ) ^ (((h : ℝ) + 1) * ((d : ℝ) + γ) * p / 2) * (N + 3) ^ (((d : ℝ) + γ) * p) *
        (N + 3) ^ (30 * p) := by
          gcongr
          linarith
    _ = (3 : ℝ) ^ (((h : ℝ) + 1) * ((d : ℝ) + γ) * p / 2) * (N + 3) ^ (p * (30 + d + γ)) := by
          rw [mul_assoc, ← Real.rpow_add (by linarith)]
          congr 2
          ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN3 (by nlinarith only [hp, hγ]))
          (by positivity)

/-- Step 2, the final arithmetic: the averaged window bound (hypothesis, with `g = h + ⌈2 log₃(N+2)⌉`,
`h = (blockLength κ γ).toNat`) implies (e.B.joining) for `N₁ ≥ g + 2`. -/
theorem exjchain_arith_of_oscillation_loss (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ P : ℝ, 1 ≤ P → ∀ C₁ : ℝ, 0 < C₁ →
      ∃ C : ℝ, 0 < C ∧ ∀ p q : ℝ, 1 ≤ p → p ≤ P → 0 ≤ q → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (N₁ N₂ : ℤ) (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂)
        (h₃ : 2 ≤ N₁ - (((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉)),
        inviscidStructureFn M e' p (N₁ + N₂) (by omega) ≤
          ENNReal.ofReal (C₁ * ((N₁ + N₂ : ℝ) + 3) ^ (30 * p + q) *
            (3 : ℝ) ^ (((d : ℝ) + γ) * (((blockLength κ γ).toNat : ℝ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉) *
              p / 2)) * inviscidStructureFn M e' p N₂ h₂ * inviscidStructureFn M e' p
              (N₁ - (((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉)) h₃ +
            ENNReal.ofReal C₁ →
        inviscidStructureFn M e' p (N₁ + N₂) (by omega) ≤
          ENNReal.ofReal (C * ((N₁ + N₂ : ℝ) + 3) ^ (p * (40 + d + γ) + q)) *
            inviscidStructureFn M e' p N₁ h₁ * inviscidStructureFn M e' p N₂ h₂ := by
  obtain ⟨γ₁, hγ₁, HM⟩ := scale_inviscidStructureFn_mono d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, HF⟩ := scale_face d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle P hP C₁ hC₁ ↦ ?_⟩
  set h : ℕ := (blockLength κ γ).toNat with hh
  set B : ℝ := (3 : ℝ) ^ (((h : ℝ) + 1) * ((d : ℝ) + γ) * P / 2) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨C₁ * B + C₁ * ((4 / 3 : ℝ) ^ P * (4 / 3 : ℝ) ^ P), by positivity, ?_⟩
  intro p q hp hpP hq M hM hrot e' he N₁ N₂ h₁ h₂ h₃ hstep
  have hp0 : 0 < p := by linarith
  have hcongr : ∀ (a b : ℤ) (h : a = b) (ha : 2 ≤ a) (hb : 2 ≤ b),
      inviscidStructureFn M e' p a ha = inviscidStructureFn M e' p b hb := by
    rintro a b rfl _ _
    rfl
  have mono : ∀ k : ℕ, ∀ (N : ℤ) (hN : 2 ≤ N - k) (hN' : 2 ≤ N),
      inviscidStructureFn M e' p (N - k) hN ≤ inviscidStructureFn M e' p N hN' := by
    intro k
    induction k with
    | zero => intro N hN hN'; exact (hcongr _ _ (by simp) _ _).le
    | succ k ih =>
      intro N hN hN'
      have h1 := HM γ hγ (hle.trans (min_le_left _ _)) M hM hrot e' he p hp (N - (k + 1))
        (by push_cast at hN; omega)
      refine (h1.trans_eq (hcongr _ _ (by ring) _ _)).trans (ih N (by push_cast at hN ⊢; omega) hN')
  have hlog : 0 ≤ Real.logb 3 ((N₁ : ℝ) + N₂ + 2) := by
    have : (2 : ℝ) ≤ N₁ := by exact_mod_cast h₁
    have : (2 : ℝ) ≤ N₂ := by exact_mod_cast h₂
    exact Real.logb_nonneg (by norm_num) (by linarith)
  have hg0 : 0 ≤ ((h : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉) :=
    add_nonneg (by positivity) (Int.ceil_nonneg (by positivity))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = (h : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉ :=
    ⟨_, Int.toNat_of_nonneg hg0⟩
  have hmono : inviscidStructureFn M e' p
      (N₁ - ((h : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉)) h₃ ≤ inviscidStructureFn M e' p N₁ h₁ :=
    (hcongr _ (N₁ - k) (by rw [hk]) h₃ (by omega)).trans_le (mono k N₁ (by omega) h₁)
  have hN4 : (4 : ℝ) ≤ (N₁ : ℝ) + N₂ := by
    have : (2 : ℝ) ≤ N₁ := by exact_mod_cast h₁
    have : (2 : ℝ) ≤ N₂ := by exact_mod_cast h₂
    linarith
  set A : ℝ := (((N₁ : ℝ) + N₂) + 3) ^ (p * (40 + d + γ) + q) with hA
  have hA1 : 1 ≤ A := Real.one_le_rpow (by linarith) (by positivity)
  have hX : (3 : ℝ) ^ (((d : ℝ) + γ) * ((h : ℝ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉) *
      p / 2) * ((N₁ + N₂ : ℝ) + 3) ^ (30 * p + q) ≤ B * A := by
    have hbase : 0 < (N₁ + N₂ : ℝ) + 3 := by linarith
    rw [hA, Real.rpow_add hbase, Real.rpow_add hbase, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((exjchain_pow_le hγ hp0 hN4 d h).trans ?_) (by positivity)
    rw [hB]
    gcongr
    norm_num
  have hS1 := (HF γ hγ (hle.trans (min_le_right _ _)) M hM hrot e' he p hp).2 N₁ h₁
  have hS2 := (HF γ hγ (hle.trans (min_le_right _ _)) M hM hrot e' he p hp).2 N₂ h₂
  have hone : ∀ S : ℝ≥0∞, ENNReal.ofReal ((3 / 4 : ℝ) ^ p) ≤ S →
      1 ≤ ENNReal.ofReal ((4 / 3 : ℝ) ^ p) * S := fun S hS ↦ by
    calc (1 : ℝ≥0∞) = ENNReal.ofReal ((4 / 3 : ℝ) ^ p) * ENNReal.ofReal ((3 / 4 : ℝ) ^ p) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by norm_num) (by norm_num)]
          norm_num
      _ ≤ _ := by gcongr
  refine hstep.trans ?_
  set S₁ := inviscidStructureFn M e' p N₁ h₁
  set S₂ := inviscidStructureFn M e' p N₂ h₂
  have t1 : ENNReal.ofReal (C₁ * (((N₁ : ℝ) + N₂) + 3) ^ (30 * p + q) *
      (3 : ℝ) ^ (((d : ℝ) + γ) * ((h : ℝ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉) * p / 2)) * S₂ *
      inviscidStructureFn M e' p (N₁ - ((h : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉)) h₃ ≤
      ENNReal.ofReal (C₁ * B * A) * S₁ * S₂ := by
    calc _ ≤ ENNReal.ofReal (C₁ * B * A) * S₂ * S₁ := by
          refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) hmono
          calc _ = C₁ * ((3 : ℝ) ^ (((d : ℝ) + γ) * ((h : ℝ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉) *
                  p / 2) * (((N₁ : ℝ) + N₂ + 3)) ^ (30 * p + q)) := by ring
            _ ≤ C₁ * (B * A) := by gcongr
            _ = _ := by ring
      _ = _ := by ring
  have t2 : ENNReal.ofReal C₁ ≤ ENNReal.ofReal (C₁ * ((4 / 3 : ℝ) ^ p * (4 / 3 : ℝ) ^ p) * A) * S₁ * S₂ := by
    calc ENNReal.ofReal C₁ = ENNReal.ofReal C₁ * 1 * 1 := by simp
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal ((4 / 3 : ℝ) ^ p) * S₁) *
          (ENNReal.ofReal ((4 / 3 : ℝ) ^ p) * S₂) := by
          gcongr
          · exact hone _ hS1
          · exact hone _ hS2
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal ((4 / 3 : ℝ) ^ p) * S₁) *
          (ENNReal.ofReal ((4 / 3 : ℝ) ^ p) * S₂) * ENNReal.ofReal A := le_mul_of_one_le_right' (by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hA1)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity)]
          ring
  have t2' : ENNReal.ofReal C₁ ≤ ENNReal.ofReal (C₁ * ((4 / 3 : ℝ) ^ P * (4 / 3 : ℝ) ^ P) * A) * S₁ * S₂ := by
    refine t2.trans ?_
    have hpow : (4 / 3 : ℝ) ^ p ≤ (4 / 3 : ℝ) ^ P :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hpP
    gcongr
  refine (add_le_add t1 t2').trans_eq ?_
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 3
  ring

theorem exjchain_arith (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ p : ℝ, 2 ≤ p → ∀ C₁ : ℝ, 0 < C₁ →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (N₁ N₂ : ℤ) (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂)
        (h₃ : 2 ≤ N₁ - (((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉)),
        inviscidStructureFn M e' p (N₁ + N₂) (by omega) ≤
          ENNReal.ofReal (C₁ * ((N₁ + N₂ : ℝ) + 3) ^ (30 * p) *
            (3 : ℝ) ^ (((d : ℝ) + γ) * (((blockLength κ γ).toNat : ℝ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉) *
              p / 2)) * inviscidStructureFn M e' p N₂ h₂ * inviscidStructureFn M e' p
              (N₁ - (((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉)) h₃ +
            ENNReal.ofReal C₁ →
        inviscidStructureFn M e' p (N₁ + N₂) (by omega) ≤
          ENNReal.ofReal (C * ((N₁ + N₂ : ℝ) + 3) ^ (p * (40 + d + γ))) *
            inviscidStructureFn M e' p N₁ h₁ * inviscidStructureFn M e' p N₂ h₂ := by
  obtain ⟨γA, hγA, H⟩ := exjchain_arith_of_oscillation_loss d hd cstar hcstar κ
  exact ⟨γA, hγA, fun γ hγ hle p hp C₁ hC₁ ↦ by
    obtain ⟨C, hC, HC⟩ := H γ hγ hle p (by linarith) C₁ hC₁
    exact ⟨C, hC, by simpa only [add_zero] using HC p 0 (by linarith) le_rfl le_rfl⟩⟩

end IntermittentField
