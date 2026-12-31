module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
import IntermittentField.Ext.Max.Moments
import ScalarMultifractal.OrderOne.Clock.Growth

/-! # The growth of the structure function of order four (Section 14.2, Step 2e)

Source: `sections/14b-one.tex:326`. In the molecular regime the structure function of order `4` satisfies
`𝒮_4(m; n) ≤ C 3^{4γ(m-n)}`, with `C` depending only on the data: the growth exponent is
`A_d(4) = 2(d+4)/(d+2) ≤ 3`, and the correction of relative size `C/h` adds at most one more `γ`. -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Moments

/-- `𝒮_4(m; n) ≤ C 3^{4γ(m-n)}` in the molecular regime. -/
theorem exists_structureFn_four_le (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ 1 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (m : ℤ) (hm : n + 2 ≤ m),
        structureFn M e' 4 m n hm ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (4 * γ * ((m : ℝ) - n))) := by
  obtain ⟨c, C, Hs, γ₁, hc, hC, hHs, hγ₁, hγ₁', H, Hmol⟩ :=
    OrderOne.Clock.exists_structureFn_growth d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, -, H2⟩ := Hmol (3 * C) (by linarith)
  obtain ⟨γ₃, hγ₃, H3⟩ := exmax_exists_H32 d hd hcstar hκ hc 4
  refine ⟨min γ₁ (min γ₂ γ₃), Real.exp (4 * C + 3), lt_min hγ₁ (lt_min hγ₂ hγ₃.1),
    Real.one_le_exp (by linarith), fun γ hγ hle M hM hrot n hmol e' he' m hm ↦ ?_⟩
  have hle₁ := hle.trans (min_le_left _ _)
  have hle₂ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle₃ := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hh, -, H⟩ := H γ hγ hle₁
  have hhC := (H2 γ hγ hle₂).1
  have hp := ((H3 γ hγ hle₃).2 4 (by norm_num) le_rfl).1
  have hh1 : (1 : ℝ) ≤ blockLength κ γ := by linarith
  have hh0 : (0 : ℝ) < blockLength κ γ := by linarith
  have hmol1 := hmol.trans (inv_le_one_of_one_le₀ hh1)
  have hRr : Hs * (1 + 1) ≤ blockLength κ γ := by linarith
  obtain ⟨hpos, hfin, -⟩ := ((H M hM hrot 4 (by norm_num) hp e' he').1 1 zero_le_one hRr n hmol1).2 m hm
  have hlog := (H M hM hrot 4 (by norm_num) hp e' he').2 n hmol1 m hm
  set S := structureFn M e' 4 m n hm
  set A := growthExponent d 4 with hA
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hA0 : 0 ≤ A := by rw [hA, growthExponent]; positivity
  have hA3 : A ≤ 3 := by
    rw [hA, growthExponent, div_le_iff₀ (by positivity)]
    linarith
  have hD : (0 : ℝ) ≤ (m : ℝ) - n - 2 := by
    have : ((n + 2 : ℤ) : ℝ) ≤ m := by exact_mod_cast hm
    push_cast at this
    linarith
  have hρ0 : 0 ≤ molecularRatio M.nu γ cstar (n + 2) := by
    unfold molecularRatio
    have := hcstar.1
    positivity
  have hlog2 : Real.log (1 + molecularRatio M.nu γ cstar (n + 2)) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + molecularRatio M.nu γ cstar (n + 2))
    linarith
  have hlog0 : 0 ≤ Real.log (1 + molecularRatio M.nu γ cstar (n + 2)) := Real.log_nonneg (by linarith)
  have hsq : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 (hle₁.trans (hγ₁'.trans (by norm_num)))
  have hlog3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_three.le
  have h1 : C * 4 * Real.sqrt γ ≤ 4 * C := by nlinarith
  have h2 : C * (blockLength κ γ : ℝ)⁻¹ * γ * A * (m - n - 2) ≤ γ * ((m : ℝ) - n - 2) * Real.log 3 := by
    have h3 : C * (blockLength κ γ : ℝ)⁻¹ * A ≤ 1 := by
      rw [mul_right_comm, ← div_eq_mul_inv, div_le_one hh0]
      nlinarith
    calc _ = C * (blockLength κ γ : ℝ)⁻¹ * A * (γ * ((m : ℝ) - n - 2)) := by ring
      _ ≤ 1 * (γ * ((m : ℝ) - n - 2)) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ _ := by
          rw [one_mul]
          exact le_mul_of_one_le_right (by positivity) hlog3
  have h4 : γ * A * (m - n - 2) * Real.log 3 ≤ 3 * (γ * ((m : ℝ) - n - 2) * Real.log 3) := by
    calc _ = A * (γ * ((m : ℝ) - n - 2) * Real.log 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hA3 (by positivity)
  have h5 : A * (1 / 2 * Real.log (1 + molecularRatio M.nu γ cstar (n + 2))) ≤ 3 := by nlinarith
  have h6 : Real.log S.toReal ≤ 4 * C + 3 + Real.log 3 * (4 * γ * ((m : ℝ) - n)) := by
    have h7 := (abs_le.1 hlog).2
    have h8 : 0 ≤ γ * 2 * Real.log 3 := by positivity
    nlinarith
  have hS0 : 0 < S.toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  rw [← ENNReal.ofReal_toReal hfin.ne]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
  exact (Real.log_le_iff_le_exp hS0).1 h6

end ScalarMultifractal.One.Diff.Moments
