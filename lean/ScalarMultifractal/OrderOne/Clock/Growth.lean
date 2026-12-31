module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Ext.Induct.Main
import AnomalousScaling.Frozen.tau_properties
import ScalarMultifractal.OrderOne.Clock.Bridge

/-!
# Growth of the structure functions from the order one, against the height and against the depth

Theorem 3.5 of *The multifractal structure* at positive viscosity (`sections/02-results.tex:67-73`), for `𝒮_p(m; n)`
and `H = H_m(n)`, with one set of constants for the initial bound, (e.pressure.endpoint), its molecular form, and the
form relative to the depth: if `ϱ_{n+2} ≤ 1`, the height may be replaced by `γ (m - n - 2) log 3` at the cost
`½ A_d(p) log (1 + ϱ_{n+2})`, which tends to zero as `ν ↓ 0`. The last form gives the assertion at `ν = 0`
(`sections/06-pressure.tex:57`). The input is AZ's clock estimate `Pressure.pressure_growth`, for all orders `p ≥ 1`.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.OrderOne.Clock

/-- From the growth relative to the height `H`, with `R = 1`, to the growth relative to the depth `t ≥ H`. -/
private theorem abs_log_sub_depth_le {x x₀ A H t s B L m : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h₀ : |Real.log x₀| ≤ s) (hg : |Real.log (x / x₀) - A * H| ≤ s + B * min ((1 + 1) * H) m)
    (hH : 0 ≤ t - H) (hL : t - H ≤ L) : |Real.log x - A * t| ≤ 2 * s + 2 * B * t + A * L := by
  rw [Real.log_div hx.ne' hx₀.ne'] at hg
  have h₁ := mul_le_mul_of_nonneg_left ((min_le_left ((1 + 1) * H) m).trans
    (by linarith only [hH] : (1 + 1) * H ≤ 2 * t)) hB
  have h₂ := mul_le_mul_of_nonneg_left hL hA
  have h₃ := mul_nonneg hA hH
  rw [abs_le] at h₀ hg ⊢
  constructor <;> linarith only [h₀.1, h₀.2, hg.1, hg.2, h₁, h₂, h₃]

/-- **Theorem 3.5 at `ν > 0`**, `h = blockLength κ γ`. The constants depend only on the data, and the threshold of the
molecular form also on `Cmol`. For `γ ≤ γ₀` the choice `R = 1` is allowed and the range of orders contains `[1, 2]`. -/
theorem exists_structureFn_growth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c C Hstar γ₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ 1 ≤ Hstar ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        2 * Hstar ≤ blockLength κ γ ∧ 2 ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        (∀ R : ℝ, 0 ≤ R → Hstar * (1 + R) ≤ blockLength κ γ → ∀ n : ℤ,
          molecularRatio M.nu γ cstar (n + 2) ≤ R →
          |Real.log (structureFn M e' p (n + 2) n le_rfl).toReal| ≤ C * p * Real.sqrt γ ∧
          ∀ (m : ℤ) (hm : n + 2 ≤ m), 0 < structureFn M e' p m n hm ∧ structureFn M e' p m n hm < ⊤ ∧
            |Real.log ((structureFn M e' p m n hm).toReal / (structureFn M e' p (n + 2) n le_rfl).toReal) -
              growthExponent d p * height M.nu γ cstar m n| ≤
              C * p * Real.sqrt γ + C * growthExponent d p / blockLength κ γ *
                min ((1 + R) * height M.nu γ cstar m n)
                  (height M.nu γ cstar m n + Real.log (1 + R) / 2)) ∧
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ 1 → ∀ (m : ℤ) (hm : n + 2 ≤ m),
          |Real.log (structureFn M e' p m n hm).toReal -
              γ * growthExponent d p * (m - n - 2) * Real.log 3| ≤
            C * p * Real.sqrt γ + C * (blockLength κ γ : ℝ)⁻¹ * γ * growthExponent d p * (m - n - 2) +
              growthExponent d p * (1 / 2 * Real.log (1 + molecularRatio M.nu γ cstar (n + 2)))) ∧
      ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
        Cmol ≤ blockLength κ γ ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
        ∀ (m : ℤ) (hm : n + 2 ≤ m),
          |Real.log ((structureFn M e' p m n hm).toReal / (structureFn M e' p (n + 2) n le_rfl).toReal) -
            growthExponent d p * height M.nu γ cstar m n| ≤
            C * p * Real.sqrt γ + C * growthExponent d p * height M.nu γ cstar m n / blockLength κ γ := by
  obtain ⟨_, c, C, Hstar, γ₀, hc, hC, hHstar, hγ₀, hγ₀', H⟩ :=
    Pressure.pressure_growth d hd cstar hcstar κ hκ
  have hC4 : C ≤ 4 * C := by linarith only [hC]
  -- the real and the natural block length agree
  have hcast {γ : ℝ} (h : 2 * Hstar ≤ ((blockLength κ γ).toNat : ℝ)) :
      ((blockLength κ γ).toNat : ℝ) = blockLength κ γ := by
    have h₁ : 0 < (blockLength κ γ).toNat := by
      have : (0 : ℝ) < (blockLength κ γ).toNat := by linarith only [h, hHstar]
      exact_mod_cast this
    exact_mod_cast Int.toNat_of_nonneg (Int.lt_toNat.1 h₁).le
  refine ⟨c, 4 * C, Hstar, γ₀, hc, hC.trans hC4, hHstar, hγ₀, hγ₀', fun γ hγ hγle ↦ ?_,
    fun Cmol hCmol ↦ ?_⟩
  · obtain ⟨_, -, -, H⟩ := H 0 le_rfl
    obtain ⟨hh, h2, -, H⟩ := H γ hγ hγle
    have hb := hcast hh
    rw [hb] at hh h2 H
    refine ⟨hh, h2, fun M hM hrot p hp hpc e' he ↦ ?_⟩
    have hh₀ : (0 : ℝ) < blockLength κ γ := by linarith only [hh, hHstar]
    have hA : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
    have hbr {m n : ℤ} (hm : n + 2 ≤ m) := structureFn_eq_structureFunction_of_pos M hrot hm he he
      (zero_lt_one.trans_le hp)
    have hτ (n : ℤ) := (tau_properties cstar hcstar γ ⟨hγ, hγle.trans hγ₀'⟩ M.nu M.nu_pos).2.2.1 (n + 2)
    -- the estimates of AZ at the scale `m`
    have key (R : ℝ) (hR : 0 ≤ R) (hRh : Hstar * (1 + R) ≤ blockLength κ γ) (n : ℤ)
        (hρ : molecularRatio M.nu γ cstar (n + 2) ≤ R) :
        |Real.log (structureFn M e' p (n + 2) n le_rfl).toReal| ≤ C * p * Real.sqrt γ ∧
        ∀ (m : ℤ) (hm : n + 2 ≤ m), 0 < structureFn M e' p m n hm ∧ structureFn M e' p m n hm < ⊤ ∧
          |Real.log ((structureFn M e' p m n hm).toReal / (structureFn M e' p (n + 2) n le_rfl).toReal) -
            growthExponent d p * height M.nu γ cstar m n| ≤
            C * p * Real.sqrt γ + C * growthExponent d p / blockLength κ γ *
              min ((1 + R) * height M.nu γ cstar m n)
                (height M.nu γ cstar m n + Real.log (1 + R) / 2) := by
      obtain ⟨h₀, -, -, -, hg⟩ := H p hp hpc R hR hRh M hM hrot n hρ e' e' he he
      simp only [Nat.cast_zero, add_zero] at h₀ hg
      refine ⟨by rwa [hbr], fun m hm ↦ ?_⟩
      obtain ⟨hpos, hfin, hg, -⟩ := hg (m - n - 2).toNat
      rw [show n + 2 + ((m - n - 2).toNat : ℤ) = m by omega] at hpos hfin hg
      rw [hbr, hbr, height, div_eq_inv_mul _ (2 : ℝ), inv_eq_one_div]
      exact ⟨hpos, hfin, hg⟩
    refine ⟨fun R hR hRh n hρ ↦ ?_, fun n hρ m hm ↦ ?_⟩
    · obtain ⟨h₀, hg⟩ := key R hR hRh n hρ
      refine ⟨h₀.trans (by gcongr), fun m hm ↦ ?_⟩
      obtain ⟨hpos, hfin, hg⟩ := hg m hm
      refine ⟨hpos, hfin, hg.trans ?_⟩
      have hH : 0 ≤ height M.nu γ cstar m n := by
        refine le_trans ?_ ((tau_properties cstar hcstar γ ⟨hγ, hγle.trans hγ₀'⟩ M.nu M.nu_pos).2.1
          (n + 2) (m - n - 2).toNat).1
        have := hcstar.1
        unfold molecularRatio
        positivity
      have hlog : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith only [hR])
      gcongr
    · obtain ⟨h₀, hg⟩ := key 1 zero_le_one (by linarith only [hh]) n hρ
      obtain ⟨hpos, hfin, hg⟩ := hg m hm
      obtain ⟨hpos₀, hfin₀, -⟩ := (key 1 zero_le_one (by linarith only [hh]) n hρ).2 (n + 2) le_rfl
      have hgm : (((m - n - 2).toNat : ℕ) : ℝ) = m - n - 2 := by
        have : (((m - n - 2).toNat : ℕ) : ℤ) = m - n - 2 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have hτ := hτ n (m - n - 2).toNat
      rw [hgm] at hτ
      have hmn : (0 : ℝ) ≤ m - n - 2 := hgm ▸ Nat.cast_nonneg _
      have hE := abs_log_sub_depth_le (ENNReal.toReal_pos hpos.ne' hfin.ne)
        (ENNReal.toReal_pos hpos₀.ne' hfin₀.ne) hA (by positivity) h₀ hg hτ.1 (hτ.2.trans (min_le_right _ _))
      have hlog3 : Real.log 3 ≤ 2 := by
        linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
      have hT : 0 ≤ C * (blockLength κ γ : ℝ)⁻¹ * γ * growthExponent d p * (m - n - 2) := by positivity
      have hT' := mul_le_mul_of_nonneg_left hlog3 hT
      have hs : 0 ≤ C * p * Real.sqrt γ := by positivity
      rw [show γ * growthExponent d p * ((m : ℝ) - n - 2) * Real.log 3 =
        growthExponent d p * (Real.log 3 * γ * (m - n - 2)) by ring]
      refine hE.trans ?_
      rw [show 2 * (C * growthExponent d p / (blockLength κ γ : ℝ)) * (Real.log 3 * γ * (m - n - 2)) =
        2 * (C * (blockLength κ γ : ℝ)⁻¹ * γ * growthExponent d p * (m - n - 2) * Real.log 3) by
          rw [div_eq_mul_inv]; ring]
      linarith only [hT', hs]
  · obtain ⟨γ₁, hγ₁, hγ₁', H⟩ := H Cmol hCmol
    refine ⟨γ₁, hγ₁, hγ₁', fun γ hγ hγle ↦ ?_⟩
    obtain ⟨hh, -, hmol, H⟩ := H γ hγ (hγle.trans hγ₁')
    have hb := hcast hh
    rw [hb] at hh hmol H
    have hh₀ : (0 : ℝ) < blockLength κ γ := by linarith only [hh, hHstar]
    refine ⟨hmol hγle, fun M hM hrot p hp hpc e' he n hρ m hm ↦ ?_⟩
    have hA : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
    obtain ⟨-, -, -, -, hg⟩ := H p hp hpc 1 zero_le_one (by linarith only [hh]) M hM hrot n
      (hρ.trans ((div_le_one hh₀).2 (hmol hγle))) e' e' he he
    have hg := (hg (m - n - 2).toNat).2.2.2 hγle hρ
    simp only [Nat.cast_zero, add_zero] at hg
    rw [show n + 2 + ((m - n - 2).toNat : ℤ) = m by omega] at hg
    rw [structureFn_eq_structureFunction_of_pos M hrot hm he he (zero_lt_one.trans_le hp),
      structureFn_eq_structureFunction_of_pos M hrot le_rfl he he (zero_lt_one.trans_le hp), height]
    refine hg.trans ?_
    have hH : 0 ≤ tau M.nu γ cstar (n + 2) (m - n - 2).toNat := by
      refine le_trans ?_ ((tau_properties cstar hcstar γ ⟨hγ, hγle.trans (hγ₁'.trans hγ₀')⟩ M.nu
        M.nu_pos).2.1 (n + 2) (m - n - 2).toNat).1
      have := hcstar.1
      unfold molecularRatio
      positivity
    gcongr

end ScalarMultifractal.OrderOne.Clock
