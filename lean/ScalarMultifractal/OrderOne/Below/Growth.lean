module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.structureFn
import IntermittentField.Genealogy.Split.Main.Scales
import ScalarMultifractal.OrderOne.Below.Interpolation
import ScalarMultifractal.OrderOne.Clock.Growth
import ScalarMultifractal.OrderOne.Validity.Main

/-!
# Growth of the structure functions of orders below one at positive viscosity

The two bounds of Proposition 6.3 of *The multifractal structure* (`sections/06-pressure.tex:60-73`) at `ν > 0`: the
growth of the orders `1` and `1 + t` (`Clock.exists_structureFn_growth` with `R = 1`), extrapolated to `p < 1`.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.OrderOne.Below

/-- The growth relative to the first scale, at an order `q ≤ 2`, bounds `log x` with one error for all orders. -/
private theorem abs_log_sub_le {x x₀ A H C g h q u : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀) (hC : 0 ≤ C) (hA1 : A ≤ 1)
    (hA : 0 ≤ A) (hq : q ≤ 2) (hg0 : 0 ≤ g) (hh : 0 < h) (hH : 0 ≤ H) (h₀ : |Real.log x₀| ≤ C * q * g)
    (hg : |Real.log (x / x₀) - A * H| ≤ C * q * g + C * A / h * min ((1 + 1) * H) u) :
    |Real.log x - A * H| ≤ 4 * C * (g + H / h) := by
  rw [Real.log_div hx.ne' hx₀.ne'] at hg
  have hCg : C * q * g ≤ C * 2 * g := by gcongr
  have hmin : C * A / h * min ((1 + 1) * H) u ≤ C * 1 / h * ((1 + 1) * H) :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans (by gcongr)
  have hpos : 0 ≤ C * (H / h) := by positivity
  rw [show C * 1 / h * ((1 + 1) * H) = 2 * (C * (H / h)) by ring] at hmin
  rw [abs_le] at h₀ hg ⊢
  constructor <;> linarith only [h₀.1, h₀.2, hg.1, hg.2, hCg, hmin, hpos]

/-- **Proposition 6.3 at `ν > 0`.** For small `γ` the choice `R = 1` in Theorem 3.5 is allowed and the orders `[1, 2]` are in
its range; one constant serves all `p ∈ (0, 1)` and `t ∈ (0, 1]`. -/
theorem exists_log_structureFn_bounds (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 0 < p → p < 1 → ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ 1 → ∀ (m : ℤ) (hm : n + 2 ≤ m),
        (growthExponent d p - (1 - p) * (1 + t - p) / (2 * (d + 2))) * height M.nu γ cstar m n -
            C * (1 + (1 - p) / t) * (Real.sqrt γ + height M.nu γ cstar m n / blockLength κ γ) ≤
          Real.log (structureFn M e' p m n hm).toReal ∧
        Real.log (structureFn M e' p m n hm).toReal ≤
          p * growthExponent d 1 * height M.nu γ cstar m n +
            C * p * (Real.sqrt γ + height M.nu γ cstar m n / blockLength κ γ) := by
  obtain ⟨c, C, Hstar, γ₁, -, hC, hHstar, hγ₁, -, hG, -⟩ :=
    Clock.exists_structureFn_growth d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, hV⟩ := Validity.exists_structureFn_valid d hd cstar hcstar
  refine ⟨8 * C, min γ₁ γ₂, by positivity, lt_min hγ₁ hγ₂,
    fun γ hγ hle M hM hrot p hp hp1 t ht ht1 e' he n hρ m hm ↦ ?_⟩
  obtain ⟨hh, h2, hG⟩ := hG γ hγ (hle.trans (min_le_left _ _))
  have hh₀ : (0 : ℝ) < blockLength κ γ := by linarith only [hh, hHstar]
  have hS := fun q hq ↦ ((hV γ hγ (hle.trans (min_le_right _ _)) M hM hrot e' he q hq).1 m n hm).2
  have hH := gnsplit_height_nonneg (ν := M.nu) hγ hcstar.1 (show n ≤ m - 2 by omega)
  have hf (q : ℝ) (hq : 1 ≤ q) (hq2 : q ≤ 2) : |Real.log (structureFn M e' q m n hm).toReal -
      growthExponent d q * height M.nu γ cstar m n| ≤
        4 * C * (Real.sqrt γ + height M.nu γ cstar m n / blockLength κ γ) := by
    obtain ⟨h₀, hg⟩ := (hG M hM hrot q hq (hq2.trans h2) e' he).1 1 zero_le_one (by linarith only [hh]) n hρ
    obtain ⟨hpos₀, hfin₀, -⟩ := hg (n + 2) le_rfl
    obtain ⟨hpos, hfin, hg⟩ := hg m hm
    refine abs_log_sub_le (ENNReal.toReal_pos hpos.ne' hfin.ne) (ENNReal.toReal_pos hpos₀.ne' hfin₀.ne)
      (by linarith only [hC]) ?_ (by unfold growthExponent; positivity) hq2 (Real.sqrt_nonneg _) hh₀ hH h₀ hg
    unfold growthExponent
    rw [div_le_one (by positivity)]
    calc q * (q + d) ≤ 2 * (2 + d) := by gcongr
      _ = 2 * (d + 2) := by ring
  have h1 := abs_le.1 (hf 1 le_rfl one_le_two)
  have h2 := abs_le.1 (hf (1 + t) (by linarith only [ht]) (by linarith only [ht1]))
  obtain ⟨hlow, hup⟩ := log_structureFn_mem_of_lt_one M e' hm hS hp hp1 ht
  have hE : 0 ≤ C * (Real.sqrt γ + height M.nu γ cstar m n / blockLength κ γ) := by positivity
  have hs : 0 ≤ (1 - p) / t := div_nonneg (by linarith only [hp1]) ht.le
  have hL : growthExponent d p - (1 - p) * (1 + t - p) / (2 * (d + 2)) =
      growthExponent d 1 - (1 - p) / t * (growthExponent d (1 + t) - growthExponent d 1) := by
    unfold growthExponent
    field_simp
    ring
  rw [hL]
  generalize Real.sqrt γ + height M.nu γ cstar m n / blockLength κ γ = E at *
  constructor
  · have h3 := mul_le_mul_of_nonneg_left (sub_le_sub h2.2 h1.1) hs
    linarith only [hlow, h1.1, h3, hE]
  · have h3 := mul_le_mul_of_nonneg_left h1.2 hp.le
    have h4 := mul_nonneg hp.le hE
    linarith only [hup, h3, h4]

end ScalarMultifractal.OrderOne.Below
