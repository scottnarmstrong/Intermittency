module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Ext.Scale.FaceGe
import IntermittentField.Exponents.Conventions.Step.Short

/-!
# Joining, Step 3: the other depths (08:225-227)

If `N₂ < h + 2` or `N₁ < g + c_d`, then `min {N₁, N₂} ≤ C + 2 log₃ (N + 2)`, and (e.ex.short) with `J` the larger
depth and `t` the smaller one, together with `2 ξ̄_p < p` and `𝒮⁰_p ≥ (3/4)^p` (e.ex.face), gives
`𝒮⁰_p(N₁ + N₂) ≤ C (N + 3)^p 𝒮⁰_p(N₁) 𝒮⁰_p(N₂)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- Step 3 of the proof of (e.B.joining): the depth `t = N₂` (or `N₁`) is bounded by a constant, resp. by a constant
plus `2 log₃(N+2)`. Here `h = (blockLength κ γ).toNat`, `g = h + ⌈2 log₃ (N + 2)⌉`, and `cd` is any natural number. -/
theorem exjoin_short_of_growth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) :
    ∃ γB : ℝ, 0 < γB ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ P : ℝ, 1 ≤ P → ∀ cd : ℕ, ∀ Cp : ℝ, 0 < Cp →
      ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 1 ≤ p → p ≤ P →
      (∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ e' : Vec d, vecNorm e' = 1 → ∀ (J : ℤ) (hJ : 2 ≤ J) (t : ℕ),
          inviscidStructureFn M e' p (J + t) (by omega) ≤
            ENNReal.ofReal (Cp * (3 : ℝ) ^ (p / 2 * t)) * inviscidStructureFn M e' p J hJ) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (N₁ N₂ : ℤ) (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂),
        (N₂ < ((blockLength κ γ).toNat : ℤ) + 2 ∨
          N₁ < ((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉ + cd) →
        inviscidStructureFn M e' p (N₁ + N₂) (by omega) ≤
          ENNReal.ofReal (C * ((N₁ + N₂ : ℝ) + 3) ^ p) * inviscidStructureFn M e' p N₁ h₁ *
            inviscidStructureFn M e' p N₂ h₂ := by
  obtain ⟨γB, hγB, HF⟩ := scale_face d hd cstar hcstar
  refine ⟨γB, hγB, fun γ hγ hle P hP cd Cp hCp ↦ ?_⟩
  set h : ℕ := (blockLength κ γ).toNat with hh
  let C := Cp * (4 / 3 : ℝ) ^ P * (3 : ℝ) ^ (P / 2 * ((h : ℝ) + 1 + cd))
  refine ⟨C, by positivity, fun p hp hpP HC ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  -- the core step: `𝒮(J + t) ≤ C 3^{p t / 2} (4/3)^p 𝒮(J) 𝒮(t)`
  have core : ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (J : ℤ) (t : ℕ) (hJ : 2 ≤ J) (ht : 2 ≤ (t : ℤ)),
      inviscidStructureFn M e' p (J + t) (by omega) ≤
        ENNReal.ofReal (Cp * (3 : ℝ) ^ (p / 2 * t) * (4 / 3 : ℝ) ^ p) *
          inviscidStructureFn M e' p J hJ * inviscidStructureFn M e' p t ht := by
    intro M hM hrot e' he J t hJ ht
    have hSt := (HF γ hγ hle M hM hrot e' he p hp).2 t ht
    have hS1 := HC M hM hrot e' he J hJ t
    have hone : 1 ≤ ENNReal.ofReal ((4 / 3 : ℝ) ^ p) * inviscidStructureFn M e' p t ht := by
      calc (1 : ℝ≥0∞) = ENNReal.ofReal ((4 / 3 : ℝ) ^ p) * ENNReal.ofReal ((3 / 4 : ℝ) ^ p) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by norm_num) (by norm_num)]
            norm_num
        _ ≤ _ := by gcongr
    calc inviscidStructureFn M e' p (J + t) (by omega)
        ≤ ENNReal.ofReal (Cp * 3 ^ (p / 2 * (t : ℝ))) * inviscidStructureFn M e' p J hJ := hS1
      _ ≤ ENNReal.ofReal (Cp * 3 ^ (p / 2 * (t : ℝ))) * inviscidStructureFn M e' p J hJ *
            (ENNReal.ofReal ((4 / 3 : ℝ) ^ p) * inviscidStructureFn M e' p t ht) :=
          le_mul_of_le_of_one_le le_rfl hone
      _ = _ := by
          have : ENNReal.ofReal (Cp * (3 : ℝ) ^ (p / 2 * (t : ℝ)) * (4 / 3 : ℝ) ^ p) =
              ENNReal.ofReal (Cp * (3 : ℝ) ^ (p / 2 * (t : ℝ))) * ENNReal.ofReal ((4 / 3 : ℝ) ^ p) :=
            ENNReal.ofReal_mul (by positivity)
          rw [this]
          ring
  intro M hM hrot e' he N₁ N₂ h₁ h₂ hcase
  have hN : (4 : ℝ) ≤ (N₁ : ℝ) + N₂ := by
    have : (2 : ℝ) ≤ N₁ := by exact_mod_cast h₁
    have : (2 : ℝ) ≤ N₂ := by exact_mod_cast h₂
    linarith
  set N : ℝ := (N₁ : ℝ) + N₂ with hNdef
  have hlogn : 0 ≤ Real.logb 3 (N + 2) := Real.logb_nonneg (by norm_num) (by linarith)
  have key : ∀ t : ℝ, t ≤ h + 1 + cd + 2 * Real.logb 3 (N + 2) →
      (3 : ℝ) ^ (p / 2 * t) ≤ (3 : ℝ) ^ (p / 2 * ((h : ℝ) + 1 + cd)) * (N + 3) ^ p := by
    intro t ht
    calc (3 : ℝ) ^ (p / 2 * t)
        ≤ (3 : ℝ) ^ (p / 2 * ((h : ℝ) + 1 + cd + 2 * Real.logb 3 (N + 2))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left ht (by positivity))
      _ = (3 : ℝ) ^ (p / 2 * ((h : ℝ) + 1 + cd)) * ((3 : ℝ) ^ (Real.logb 3 (N + 2))) ^ p := by
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1
          ring
      _ ≤ _ := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
          gcongr
          linarith
  have hfin : ∀ (J t : ℤ) (hJ : 2 ≤ J) (ht : 2 ≤ t), (t : ℝ) ≤ h + 1 + cd + 2 * Real.logb 3 (N + 2) →
      inviscidStructureFn M e' p (J + t) (by omega) ≤
        ENNReal.ofReal (C * (N + 3) ^ p) *
          inviscidStructureFn M e' p J hJ * inviscidStructureFn M e' p t ht := by
    intro J t hJ ht htb
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k := ⟨t.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    refine (core M hM hrot e' he J k hJ ht).trans ?_
    have := key (k : ℝ) (by simpa using htb)
    refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
    calc Cp * (3 : ℝ) ^ (p / 2 * (k : ℝ)) * (4 / 3 : ℝ) ^ p
        ≤ Cp * ((3 : ℝ) ^ (p / 2 * ((h : ℝ) + 1 + cd)) * (N + 3) ^ p) * (4 / 3 : ℝ) ^ p := by gcongr
      _ = Cp * (4 / 3 : ℝ) ^ p * (3 : ℝ) ^ (p / 2 * ((h : ℝ) + 1 + cd)) * (N + 3) ^ p := by ring
      _ ≤ C * (N + 3) ^ p := by
        unfold C
        gcongr <;> norm_num
  rcases hcase with hA | hB
  · have hA' : (N₂ : ℝ) ≤ h + 1 + cd + 2 * Real.logb 3 (N + 2) := by
      have : (N₂ : ℝ) ≤ h + 1 := by exact_mod_cast (by omega : N₂ ≤ (h : ℤ) + 1)
      linarith
    exact hfin N₁ N₂ h₁ h₂ hA'
  · have hB' : (N₁ : ℝ) ≤ h + 1 + cd + 2 * Real.logb 3 (N + 2) := by
      have h1 : (N₁ : ℝ) < h + ⌈2 * Real.logb 3 (N + 2)⌉ + cd := by exact_mod_cast hB
      have h2 := Int.ceil_lt_add_one (2 * Real.logb 3 (N + 2))
      linarith
    have := hfin N₂ N₁ h₂ h₁ hB'
    have hc : N₂ + N₁ = N₁ + N₂ := add_comm _ _
    have hcongr : ∀ (a b : ℤ) (h : a = b) (ha : 2 ≤ a) (hb : 2 ≤ b),
        inviscidStructureFn M e' p a ha = inviscidStructureFn M e' p b hb := by
      rintro a b rfl _ _
      rfl
    rw [hcongr _ _ hc _ (by omega)] at this
    refine this.trans (le_of_eq ?_)
    ring

theorem exjoin_short (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ p : ℝ, 2 ≤ p → p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) → ∀ cd : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (N₁ N₂ : ℤ) (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂),
        (N₂ < ((blockLength κ γ).toNat : ℤ) + 2 ∨
          N₁ < ((blockLength κ γ).toNat : ℤ) + ⌈2 * Real.logb 3 ((N₁ : ℝ) + N₂ + 2)⌉ + cd) →
        inviscidStructureFn M e' p (N₁ + N₂) (by omega) ≤
          ENNReal.ofReal (C * ((N₁ + N₂ : ℝ) + 3) ^ p) * inviscidStructureFn M e' p N₁ h₁ *
            inviscidStructureFn M e' p N₂ h₂ := by
  obtain ⟨γ₁, crg, C₁, hγ₁, hcrg, -, H⟩ := exconv_short d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, Hshort⟩ := exjoin_short_of_growth d hd cstar hcstar κ
  refine ⟨min γ₁ γ₂, crg, lt_min hγ₁ hγ₂, hcrg, fun γ hγ hle p hp hpc cd ↦ ?_⟩
  obtain ⟨hξ, Cp, hCp, HC⟩ := H γ hγ (hle.trans (min_le_left _ _)) p hp hpc
  obtain ⟨C, hC, Hshort'⟩ := Hshort γ hγ (hle.trans (min_le_right _ _)) p (by linarith) cd Cp hCp
  refine ⟨C, hC, Hshort' p (by linarith) le_rfl ?_⟩
  intro M hM hrot e' he J hJ t
  obtain ⟨-, hfin, hb⟩ := HC M hM hrot e' he J hJ t
  have hfin' := (HC M hM hrot e' he (J + t) (by omega) 0).2.1
  have hpow : (3 : ℝ) ^ (γ * growthExponent d p * (1 + C₁ / blockLength κ γ) * t) ≤
      (3 : ℝ) ^ (p / 2 * t) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
  rw [← ENNReal.ofReal_toReal hfin'.ne, ← ENNReal.ofReal_toReal hfin.ne,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hb.trans (by gcongr))

end IntermittentField
