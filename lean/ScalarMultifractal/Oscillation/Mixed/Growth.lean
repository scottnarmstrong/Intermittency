module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import AnomalousScaling.Frozen.Defs.blockLength
import IntermittentField.Exponents.Conventions.Real
import ScalarMultifractal.Growth.Short.Main
import ScalarMultifractal.OrderOne.Validity.FaceBound

/-!
# The `t`-fine factor of the mixed estimate

`sections/06-pressure.tex:115,119`: `𝒮⁰_t(j + 2) ≤ C_γ 3^{ξ̄_t j}` with `ξ̄_t ≤ t/4` for small `γ`, so that for
`t ≥ 4d` the factor `(3^{dj} 𝒮⁰_t(j + 2))^{1/t}` is at most `C_γ 3^{βj}`, `β ≤ 1/2` (`mixed_coeff_le`).
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Mixed

/-- `𝒮⁰_t(2 + j) ≤ C_γ 3^{tj/4}` for `γ ≤ γ₀(t)`, uniformly in the law and the unit vector. -/
theorem exists_inviscidStructureFn_depth_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {t : ℝ} (ht : 1 ≤ t) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∃ C : ℝ, 0 < C ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ j : ℕ, inviscidStructureFn M e' t (2 + j) (by omega) ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (t / 4 * j)) := by
  have : NeZero d := ⟨by omega⟩
  have ht0 : 0 < t := by linarith only [ht]
  have hκ : (2 : ℝ) / 3 < 3 / 4 ∧ (3 : ℝ) / 4 < 1 := by norm_num
  obtain ⟨γ₁, C, hγ₁, hC, HS⟩ := Growth.exists_inviscidStructureFn_short_growth d hd cstar hcstar (3 / 4) hκ t t ht le_rfl
  obtain ⟨F, hF, γ₂, hγ₂, HF⟩ := OrderOne.Validity.exists_inviscidStructureFn_face_bound d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, -, HT⟩ := exconv_blockLength_threshold hκ.1 1 one_pos
  have hA : 0 ≤ growthExponent d t := by unfold growthExponent; positivity
  set D : ℝ := growthExponent d t * (1 + C) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨min (min γ₁ γ₂) (min γ₃ (t / (4 * (D + 1)))), by positivity, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hle
  obtain ⟨-, Cγ, hCγ, HS⟩ := HS γ hγ h₁
  have hh : (1 : ℝ) ≤ blockLength (3 / 4) γ := (HT γ hγ h₃).1
  have hξ : γ * growthExponent d t * (1 + C / blockLength (3 / 4) γ) ≤ t / 4 := by
    rw [le_div_iff₀ (by positivity)] at h₄
    have h : C / blockLength (3 / 4) γ ≤ C := div_le_self hC.le hh
    calc γ * growthExponent d t * (1 + C / blockLength (3 / 4) γ) ≤ γ * growthExponent d t * (1 + C) := by gcongr
      _ = γ * D := by rw [hD]; ring
      _ ≤ t / 4 := by linarith only [h₄, hγ]
  refine ⟨Cγ * (F * (3 : ℝ) ^ (2 : ℤ)) ^ t, by positivity, fun M hM hrot e' he' j ↦ ?_⟩
  refine (HS M hM hrot t ⟨le_rfl, le_rfl⟩ e' he' 2 le_rfl j).trans
    ((mul_le_mul' le_rfl (((HF γ hγ h₂ M hM hrot e' he' 2 le_rfl).2 t ht0).1)).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (3 : ℝ) ^ (γ * growthExponent d t * (1 + C / blockLength (3 / 4) γ) * j) ≤ (3 : ℝ) ^ (t / 4 * j) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hξ (Nat.cast_nonneg j))
  calc _ = Cγ * (F * (3 : ℝ) ^ (2 : ℤ)) ^ t * (3 : ℝ) ^ (γ * growthExponent d t * (1 + C / blockLength (3 / 4) γ) * j) := by
        ring
    _ ≤ _ := by gcongr

/-- The coefficient of the mixed estimate is the power `p` of `C' (m+3)^{C'} 3^{j/2}`, `C' = max 1 C · max 1 S + e`, if
`4d ≤ t`: `3^{dj/t} ≤ 3^{j/4}` and `(S 3^{tj/4})^{1/t} ≤ max 1 S · 3^{j/4}`. -/
theorem mixed_coeff_le {C S e D t p : ℝ} (hS : 0 ≤ S) (he : 0 ≤ e) (ht : 1 ≤ t) (hD : 4 * D ≤ t)
    (hp : 1 ≤ p) (m j : ℕ) :
    C * ((m : ℝ) + 3) ^ (e * p) * (3 : ℝ) ^ (D * j * p / t) * (S * (3 : ℝ) ^ (t / 4 * j)) ^ (p / t) ≤
      ((max 1 C * max 1 S + e) * ((m : ℝ) + 3) ^ (max 1 C * max 1 S + e) * (3 : ℝ) ^ (1 / 2 * (j : ℝ))) ^ p := by
  have hp0 : 0 < p := by linarith only [hp]
  have ht0 : 0 < t := by linarith only [ht]
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hx : (1 : ℝ) ≤ (m : ℝ) + 3 := by linarith only [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hx0 : (0 : ℝ) < (m : ℝ) + 3 := by linarith only [hx]
  have h1 : C ≤ max 1 C ^ p := (le_max_right 1 C).trans (Real.self_le_rpow_of_one_le (le_max_left _ _) hp)
  have h2 : (3 : ℝ) ^ (D * j * p / t) ≤ ((3 : ℝ) ^ ((1 : ℝ) / 4 * j)) ^ p := by
    rw [← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [div_le_iff₀ ht0]
    have := mul_le_mul_of_nonneg_right hD (mul_nonneg hj hp0.le)
    linarith only [this]
  have h3 : (S * (3 : ℝ) ^ (t / 4 * j)) ^ (p / t) ≤ (max 1 S * (3 : ℝ) ^ ((1 : ℝ) / 4 * j)) ^ p := by
    rw [Real.mul_rpow hS (by positivity), Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), show t / 4 * (j : ℝ) * (p / t) = 1 / 4 * j * p by field_simp]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow hS (le_max_right 1 S) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (div_le_self hp0.le ht))
  have hQ : (0 : ℝ) ≤ max 1 C * max 1 S := by positivity
  calc _ ≤ max 1 C ^ p * (((m : ℝ) + 3) ^ e) ^ p * ((3 : ℝ) ^ ((1 : ℝ) / 4 * j)) ^ p *
        (max 1 S * (3 : ℝ) ^ ((1 : ℝ) / 4 * j)) ^ p := by
        rw [Real.rpow_mul hx0.le]
        gcongr
    _ = (max 1 C * max 1 S * ((m : ℝ) + 3) ^ e * (3 : ℝ) ^ (1 / 2 * (j : ℝ))) ^ p := by
        rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity), show 1 / 2 * (j : ℝ) = 1 / 4 * j + 1 / 4 * j by ring,
          Real.rpow_add (by norm_num)]
        congr 1; ring
    _ ≤ _ := by
        have h4 : ((m : ℝ) + 3) ^ e ≤ ((m : ℝ) + 3) ^ (max 1 C * max 1 S + e) :=
          Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hQ])
        gcongr
        linarith only [he]

end ScalarMultifractal.Oscillation.Mixed
