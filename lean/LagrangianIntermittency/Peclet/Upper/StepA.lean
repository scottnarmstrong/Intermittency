module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import LagrangianIntermittency.Frozen.Defs.pecletNumber
public import LagrangianIntermittency.Peclet.Lower.Scales
public import LagrangianIntermittency.Peclet.Upper.Unit
import IntermittentField.Ceiling.Basic.HeightBounds
import LagrangianIntermittency.Frozen.chainOscillation_moment_growing_le
import LagrangianIntermittency.Cubes.Oscillation.Height
import LagrangianIntermittency.Peclet.Upper.Arith

/-!
# The upper bound of Theorem 3.13 for `m ≥ n + k_b + 6` (`sections/05:91-100`, Step 4)

For a unit direction `e`, the unit-direction moment `lipeu_unit` (Hölder) combined with Proposition 4.3
at `R = 1`, `j = n + 3`, `r = q = p h/(h-1)` bounds `E ⨍_{□_{m-2}} |∇u_m[e]|^p` by
`K Pe_m^{A_d(p)(1 + (2 + 4C_×)/h)}` (`lipeu_caseA`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Algsuperdiff.Frozen.Assumptions
  Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

theorem lipeu_caseA (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ kb : ℕ, 4 ≤ kb ∧ ∃ cx Cx Hx γ₀ ε : ℝ, 0 < cx ∧ cx ≤ 1 ∧ 1 ≤ Cx ∧ 1 ≤ Hx ∧ 0 < γ₀ ∧ 0 < ε ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → 3 ≤ (blockLength κ γ : ℝ) → 2 * Hx ≤ (blockLength κ γ : ℝ) →
    γ * blockLength κ γ ≤ ε → ∀ p : ℝ, 2 ≤ p →
    p ≤ cx / 2 * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∃ K : ℝ, 0 < K ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, 4 ≤ pecletNumber M m →
    Peclet.lipec_cellScale M.nu γ cstar (blockLength κ γ) + kb + 6 ≤ m →
    ∀ e : Vec d, vecNorm e = 1 →
    ∃ F : (ℤ → ShellField d) → ℝ≥0∞, AEMeasurable F M.P.toMeasure ∧
      (∀ᵐ ω ∂M.P.toMeasure, lipeu_avgGrad M m p e ω ≤ F ω) ∧
      ∫⁻ ω, F ω ∂M.P.toMeasure ≤ ENNReal.ofReal (K * pecletNumber M m ^
        (growthExponent d p * (1 + (2 + 4 * Cx) / blockLength κ γ))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Creg, γSS, hCreg, hγSS, -, -, hunit⟩ := lipeu_unit d cstar hcstar.1
  obtain ⟨kb, hkb, hosc⟩ := chainOscillation_moment_growing_le d hd
  obtain ⟨cx, γx, Cx, Hx, hcx, hcx1, hγx, hCx, hHx, hOsc⟩ := hosc cstar hcstar κ hκ
  obtain ⟨γs, hγs, -, hscales⟩ := lipeu_scales d hd cstar hcstar
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨kb, hkb, cx, Cx, Hx, min γx (min γSS γs), ((4 * Creg * Real.log 3)⁻¹) ^ 2, hcx, hcx1, hCx, hHx,
    lt_min hγx (lt_min hγSS hγs), by positivity, fun γ hγ hγle hh3 hh2H hγh p hp hpc ↦ ?_⟩
  have hγx' : γ ≤ γx := hγle.trans (min_le_left _ _)
  have hγSS' : γ ≤ γSS := hγle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγs' : γ ≤ γs := hγle.trans ((min_le_right _ _).trans (min_le_right _ _))
  set h : ℝ := (blockLength κ γ : ℝ) with hhdef
  have hh0 : 0 < h := by linarith
  have hh1 : 0 < h - 1 := by linarith
  have hp0 : 0 < p := by linarith
  set Ē : ℝ := growthExponent d p * (1 + (2 + 4 * Cx) / h) with hĒ
  have hpc' : p ≤ cx / 2 * (γ * h) ^ (-(1 / 2 : ℝ)) := hpc
  obtain ⟨K, hK, hKM⟩ := hunit γ hγ hγSS' p h (by linarith) (by linarith)
    (lipeu_lambda_le (by linarith : 0 < Creg) (by linarith : cx / 2 ≤ 1) hγ hh0 hpc' hγh)
  refine ⟨K * Cx ^ p * (3 : ℝ) ^ (γ * Ē), by positivity, fun M hM hrot m hPe hm e he ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hscales γ hγ hγs' h hh3 M hM hrot m hPe
  set n := Peclet.lipec_cellScale M.nu γ cstar (blockLength κ γ) with hn
  set q := p * h / (h - 1) with hq
  have hqp : p ≤ q := by
    rw [hq, le_div_iff₀ hh1]; nlinarith
  have hq2p : q ≤ 2 * p := by
    rw [hq, div_le_iff₀ hh1]; nlinarith
  have hγh0 : 0 < γ * h := by positivity
  have hqc : q ≤ cx * (γ * h) ^ (-(1 / 2 : ℝ)) := by
    have : 0 ≤ (γ * h) ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith
  obtain ⟨-, hMom⟩ := hOsc 1 zero_le_one γ hγ hγx' (by linarith) M hM hrot e he n m
    (by omega) (h5.trans (by rw [div_le_one hh0]; linarith)) (n + 3) le_rfl (by omega) q
    (by linarith) hqc
  obtain ⟨F, hFm, hFa, hFi⟩ := hKM M hM _ n m h1 h2.le h3 (by omega) e _ (by positivity) hMom
  refine ⟨F, hFm, hFa, hFi.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hPe1 : 1 ≤ pecletNumber M m := by linarith
  have hH := height_le_mul_sub M.nu hγ hcstar.1 (m := m) (n := n + 3 - 2) (by omega)
  have hPe3 : (3 : ℝ) ^ (γ * (((m - n - 1 : ℤ) : ℝ) - 1)) ≤ pecletNumber M m := by
    refine le_trans ?_ h6
    have : (1 : ℝ) ≤ 2 / 3 * Real.sqrt h := by
      have : (3 / 2 : ℝ) ≤ Real.sqrt h := Real.le_sqrt_of_sq_le (by nlinarith)
      linarith
    calc _ = 1 * (3 : ℝ) ^ (γ * ((m : ℝ) - n - 2)) := by rw [one_mul]; congr 2; push_cast; ring
      _ ≤ _ := by gcongr
  have hHe : heightError 1 (height M.nu γ cstar m (n + 3 - 2)) ≤
      2 * height M.nu γ cstar m (n + 3 - 2) := by
    refine (min_le_left _ _).trans (le_of_eq ?_); ring
  have hApos : 0 ≤ growthExponent d q / q := by
    unfold growthExponent; positivity
  have := lipeu_Bpow_le (p := p) (Aq := growthExponent d q / q) (Cx := Cx) (h := h)
    (H := height M.nu γ cstar m (n + 3 - 2)) (hE := heightError 1 (height M.nu γ cstar m (n + 3 - 2)))
    (E := growthExponent d q / q * p * (1 + 2 * Cx / h)) (Ē := Ē) (x := ((m - n - 1 : ℤ) : ℝ))
    (Pe := pecletNumber M m) (γ := γ) hp0 hApos (by linarith) hh0 hγ.le hHe (by
      refine hH.trans (le_of_eq ?_); push_cast; ring) rfl (lipeu_exponent_le d hp (by linarith) hCx)
    hPe3 hPe1
  rw [mul_assoc K, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa using this) hK.le

end LagrangianIntermittency
