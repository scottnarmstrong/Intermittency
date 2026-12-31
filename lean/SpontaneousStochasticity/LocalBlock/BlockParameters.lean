module

public import SpontaneousStochasticity.LocalBlock.CellScales
import SpontaneousStochasticity.LocalBlock.AssignmentIndex

/-! # The common scale and regularity restrictions for a local block -/

public section

namespace SpontaneousStochasticity.LocalBlock

/-- After fixing the spacings and (c_1), one positive threshold gives
the floor-width inequalities, the small Hölder exponent, and the two
additional caps in the local block statement. -/
theorem localBlock_parameterCaps {Creg c1 δ : ℝ} (hCreg : 0 < Creg) (hc1 : 0 < c1)
    (hcbar : c1 ≤ min 1 (Real.log 2 / Real.log 3 / Creg)) (hδ : 0 < δ)
    (k k1 k2 : ℤ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      Creg * Real.sqrt γ₀ + γ₀ ≤ 1 / 4 ∧ 8 * γ₀ ≤ 1 / 128 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      let h := Blocks.blockWidth c1 γ
      4 * (k + k1 + k2) ≤ h ∧ (h : ℝ) ≤ (Real.sqrt γ)⁻¹ ∧
        Creg * Real.sqrt γ + γ ≤ 1 / 4 ∧
        (3 : ℝ) ^ (-(h : ℝ) / 2) ≤ δ ∧
        (3 : ℝ) ^ ((Creg * Real.sqrt γ) * (h : ℝ)) ≤ 2 := by
  obtain ⟨g, hg, H⟩ := localBlock_cellScales hCreg hc1 hcbar hδ k k1 k2
  let a := (1 / 8 : ℝ) / Creg
  let γ₀ := min g (min (1 / 1024) (a ^ 2))
  have ha : 0 < a := by dsimp only [a]; positivity
  have hγ₀ : 0 < γ₀ := lt_min hg (lt_min (by norm_num) (by positivity))
  have hγcap : γ₀ ≤ 1 / 1024 := (min_le_right _ _).trans (min_le_left _ _)
  have hβ : Creg * Real.sqrt γ₀ ≤ 1 / 8 := by
    have hh := Real.sqrt_le_sqrt (show γ₀ ≤ a ^ 2 from
      (min_le_right _ _).trans (min_le_right _ _))
    rw [Real.sqrt_sq ha.le] at hh
    exact (mul_le_mul_of_nonneg_left hh hCreg.le).trans_eq (by dsimp only [a]; field_simp)
  have hβγ : Creg * Real.sqrt γ₀ + γ₀ ≤ 1 / 4 := by linarith only [hβ, hγcap]
  refine ⟨γ₀, hγ₀, hγcap.trans (by norm_num), hβγ, by linarith only [hγcap], ?_⟩
  intro γ hγ hsmall h
  obtain ⟨h₁, h₂, h₃⟩ := H γ hγ (hsmall.trans (min_le_left _ _))
  have hh : (h : ℝ) ≤ c1 * (Real.sqrt γ)⁻¹ := Int.floor_le _
  have hcap : (h : ℝ) ≤ (Real.sqrt γ)⁻¹ := hh.trans
    (mul_le_of_le_one_left (by positivity) (hcbar.trans (min_le_left _ _)))
  exact ⟨h₁, hcap, (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall) hCreg.le)
    hsmall).trans hβγ, h₂, h₃⟩

/-- The nonempty parent colors all have the same size, and their
square-root Monte Carlo factor is bounded by the geometric error when
the dimension is at least two. -/
theorem localBlock_parentColor_rate (d : ℕ) (hd : 2 ≤ d) (k k1 k2 h : ℤ)
    (hk2 : 0 ≤ k2) (hlarge : k + k1 + k2 + 4 ≤ h) :
    let J := (3 : ℕ) ^ (h - k - k1 - k2 - 4).toNat
    ((J ^ d : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) ≤ (3 : ℝ) ^ (k + k1 + k2 + 4 - h) ∧
    ∀ N : ℕ, 2 * (N : ℝ) + 1 = (3 : ℝ) ^ (h - k - k1) →
      2 * (N : ℤ) + 1 = (3 : ℤ) ^ (k2 + 4).toNat * (J : ℤ) := by
  intro J
  let n := h - k - k1 - k2 - 4
  have hn : 0 ≤ n := by dsimp only [n]; omega
  have hJ : (J : ℝ) = (3 : ℝ) ^ n := by
    dsimp only [J]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg hn]
  constructor
  · have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hn' : 0 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Nat.cast_pow, hJ, ← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_intCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have he : (((k + k1 + k2 + 4 - h : ℤ) : ℝ)) = -(n : ℝ) := by
      exact_mod_cast (show k + k1 + k2 + 4 - h = -n by dsimp only [n]; omega)
    rw [he]
    nlinarith only [mul_nonneg hn' (sub_nonneg.mpr hd')]
  · intro N hN
    have he : ((3 : ℤ) ^ (k2 + 4).toNat : ℝ) = (3 : ℝ) ^ (k2 + 4) := by
      push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    have hh : 2 * (N : ℝ) + 1 = ((3 : ℤ) ^ (k2 + 4).toNat : ℝ) * (J : ℝ) := by
      rw [hN, he, hJ, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      congr 1
      dsimp only [n]
      omega
    exact_mod_cast hh

end SpontaneousStochasticity.LocalBlock
