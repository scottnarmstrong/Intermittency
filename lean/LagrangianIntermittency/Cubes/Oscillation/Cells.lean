module

public import IntermittentField.Dissipation.Moments.Osc.Directional
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError
import IntermittentField.Frozen.log_structureFn_sub_height_le
import LagrangianIntermittency.Cubes.Oscillation.Height

/-! # The mean gradients of the cells (Proposition 4.3, Step 2, `e.cubes.cells`)

The `t`-th moment of the mean gradient `|𝔹_{Q^{(k)}} ξ|` of the ancestor cell of scale `k`,
averaged over the cells of scale `n` and the shells. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace LagrangianIntermittency

open IntermittentField

/-- Step 2 of Proposition 4.3, to the power `t`: the constants are those of *The intermittent
field*'s Proposition 4.1(2). `H'` is any upper bound of the height `H_m(k)`. -/
private theorem liosc_cells_pow (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γhat C Hstar : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < γhat ∧ γhat ≤ 1 / 256 ∧ 1 ≤ C ∧ 1 ≤ Hstar ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γhat → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ n k m : ℤ, n ≤ k → k + 2 ≤ m →
    molecularRatio M.nu γ cstar (k + 2) ≤ R →
    ∀ t : ℝ, 2 ≤ t → t ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ H' : ℝ, height M.nu γ cstar m k ≤ H' →
    haveI := neZero_of_model M
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      vecNorm (cubeAverage M.nu_pos m 0 ω
        (cube (latticePt n (SecondOrder.soCentre n (k + 2) y)) k) ξ) ^ t) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((d : ℝ) ^ (t / 2) * Real.exp (2 * C * t * Real.sqrt γ +
        growthExponent d t * (H' + C / blockLength κ γ * heightError R H')) ) := by
  obtain ⟨c, γhat, C, Hstar, hc, hc1, hγhat, hγ256, hC, hH, hcross⟩ :=
    IntermittentField.log_structureFn_sub_height_le d hd cstar hcstar κ hκ
  refine ⟨c, γhat, C, Hstar, hc, hc1, hγhat, hγ256, hC, hH, ?_⟩
  intro R hR γ hγ hγh hh M hM hRot ξ hξ n k m hnk hkm hρ t ht htc H' hH'
  have := neZero_of_model M
  have hblock : (1 : ℝ) ≤ blockLength κ γ := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + R by linarith) (by linarith : 0 ≤ Hstar)
    linarith
  obtain ⟨hpos, hfin, hlog, -⟩ := hcross R hR γ hγ hγh hh M hM hRot k hρ t ht htc ξ hξ m hkm
  obtain ⟨hpos0, hfin0, -, hup0⟩ := hcross R hR γ hγ hγh hh M hM hRot k hρ t ht htc ξ hξ (k + 2) le_rfl
  rw [liosc_height_self hγ hcstar.1 k] at hup0
  have hA : 0 ≤ growthExponent d t := by unfold growthExponent; positivity
  set S := structureFn M ξ t m k hkm with hSdef
  set S0 := structureFn M ξ t (k + 2) k le_rfl with hS0def
  have hSpos : 0 < S.toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hS0pos : 0 < S0.toReal := ENNReal.toReal_pos hpos0.ne' hfin0.ne
  have hS0le : S0.toReal ≤ Real.exp (C * t * Real.sqrt γ) := by
    refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hup0.trans (le_of_eq ?_))
    simp
  have hratio := (abs_le.mp hlog).2
  have hmain : S.toReal ≤ Real.exp (2 * C * t * Real.sqrt γ + growthExponent d t * height M.nu γ cstar m k +
      C * growthExponent d t / blockLength κ γ * heightError R (height M.nu γ cstar m k)) := by
    have h1 : S.toReal / S0.toReal ≤ Real.exp (growthExponent d t * height M.nu γ cstar m k +
        (C * t * Real.sqrt γ + C * growthExponent d t / blockLength κ γ *
          heightError R (height M.nu γ cstar m k))) := by
      rw [← Real.log_le_iff_le_exp (div_pos hSpos hS0pos)]
      exact sub_le_iff_le_add'.mp hratio
    rw [div_le_iff₀ hS0pos] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left hS0le (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [← Real.exp_add]
    congr 1
    ring
  have hmono : growthExponent d t * height M.nu γ cstar m k +
      C * growthExponent d t / blockLength κ γ * heightError R (height M.nu γ cstar m k) ≤
      growthExponent d t * (H' + C / blockLength κ γ * heightError R H') := by
    have hB := liosc_heightError_mono hR hH'
    have hCh : 0 ≤ C / blockLength κ γ := div_nonneg (by linarith) (by linarith)
    calc _ = growthExponent d t * (height M.nu γ cstar m k +
          C / blockLength κ γ * heightError R (height M.nu γ cstar m k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hH' (mul_le_mul_of_nonneg_left hB hCh)) hA
  have hSle : S ≤ ENNReal.ofReal (Real.exp (2 * C * t * Real.sqrt γ +
      growthExponent d t * (H' + C / blockLength κ γ * heightError R H'))) :=
    (ENNReal.le_ofReal_iff_toReal_le hfin.ne (Real.exp_pos _).le).mpr
      (hmain.trans (Real.exp_le_exp.mpr (by linarith)))
  refine (osc_ancestor_moment_le hd hcstar M hM hRot ξ hξ hnk hkm ht).trans ?_
  exact (mul_le_mul' le_rfl hSle).trans_eq (ENNReal.ofReal_mul (by positivity)).symm

/-- `t γ ≤ 1` in the range of orders of Step 2. -/
private theorem liosc_order_mul_le {c γ h t : ℝ} (hc : c ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (h1 : 1 ≤ h) (ht : t ≤ c * (γ * h) ^ (-(1 / 2 : ℝ))) : t * γ ≤ 1 := by
  have hgh : 0 < γ * h := by positivity
  have h2 : (γ * h) ^ (-(1 / 2 : ℝ)) ≤ γ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hγ (by nlinarith) (by norm_num)
  have h3 : 0 ≤ (γ * h) ^ (-(1 / 2 : ℝ)) := by positivity
  have h4 : t ≤ γ ^ (-(1 / 2 : ℝ)) := by nlinarith
  have h5 : γ ^ (-(1 / 2 : ℝ)) * γ = γ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hγ.ne']
    norm_num
  calc t * γ ≤ γ ^ (-(1 / 2 : ℝ)) * γ := mul_le_mul_of_nonneg_right h4 hγ.le
    _ = γ ^ (1 / 2 : ℝ) := h5
    _ ≤ 1 := Real.rpow_le_one hγ.le hγ1 (by norm_num)

/-- Step 2 of Proposition 4.3 (`e.cubes.cells`): for `H ≥ 0` with `H_m(k) ≤ H + γ log 3`, the `L^t`
norm over the shells and the cells of scale `n` of the mean gradient of the ancestor of scale `k`
is at most `√d exp (C₂ + A_d(t)/t (H + C/h B_R(H)))`, `C₂ = 2C + (1 + C) log 3`. -/
theorem liosc_cells (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γhat C Hstar : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < γhat ∧ γhat ≤ 1 / 256 ∧ 1 ≤ C ∧ 1 ≤ Hstar ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γhat → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ n k m : ℤ, n ≤ k → k + 2 ≤ m →
    molecularRatio M.nu γ cstar (k + 2) ≤ R →
    ∀ t : ℝ, 2 ≤ t → t ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ H : ℝ, 0 ≤ H → height M.nu γ cstar m k ≤ H + γ * Real.log 3 →
    haveI := neZero_of_model M
    (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      vecNorm (cubeAverage M.nu_pos m 0 ω
        (cube (latticePt n (SecondOrder.soCentre n (k + 2) y)) k) ξ) ^ t) ∂M.P.toMeasure) ^ (1 / t) ≤
      ENNReal.ofReal (Real.sqrt d * Real.exp (2 * C + (1 + C) * Real.log 3 +
        growthExponent d t / t * (H + C / blockLength κ γ * heightError R H))) := by
  obtain ⟨c, γhat, C, Hstar, hc, hc1, hγhat, hγ256, hC, hH, hpow⟩ :=
    liosc_cells_pow d hd cstar hcstar κ hκ
  refine ⟨c, γhat, C, Hstar, hc, hc1, hγhat, hγ256, hC, hH, ?_⟩
  intro R hR γ hγ hγh hh M hM hRot ξ hξ n k m hnk hkm hρ t ht htc H hH0 hHk
  have := neZero_of_model M
  have hγ1 : γ ≤ 1 := hγh.trans (hγ256.trans (by norm_num))
  have ht0 : 0 < t := by linarith
  have hb1 : (1 : ℝ) ≤ blockLength κ γ := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + R by linarith) (by linarith : 0 ≤ Hstar)
    linarith
  have hRh : (1 + R) / blockLength κ γ ≤ 1 := by
    rw [div_le_one (by linarith)]
    nlinarith
  have htγ := liosc_order_mul_le hc1 hγ hγ1 hb1 htc
  have hA : growthExponent d t / t = (t + d) / (2 * (d + 2)) := by
    unfold growthExponent
    field_simp
  have hAt : growthExponent d t / t * γ ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hγ.le) htγ
    rw [hA, div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hA0 : 0 ≤ growthExponent d t / t := by rw [hA]; positivity
  have hpw := hpow R hR γ hγ hγh hh M hM hRot ξ hξ n k m hnk hkm hρ t ht htc
    (H + γ * Real.log 3) hHk
  refine (ENNReal.rpow_le_rpow hpw (by positivity)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.rpow_mul (by positivity),
    ← Real.exp_mul, show t / 2 * (1 / t) = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hδ : 0 ≤ γ * Real.log 3 := by positivity
  have hBR := liosc_heightError_add_le hR H hδ
  have hsq : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr hγ1
  have hCh : 0 ≤ C / blockLength κ γ := div_nonneg (by linarith) (by linarith)
  have hcut : (1 + R) * (γ * Real.log 3) * (C / blockLength κ γ) ≤ γ * Real.log 3 * C := by
    have : (1 + R) / blockLength κ γ ≤ 1 := hRh
    calc (1 + R) * (γ * Real.log 3) * (C / blockLength κ γ)
        = (γ * Real.log 3) * C * ((1 + R) / blockLength κ γ) := by ring
      _ ≤ (γ * Real.log 3) * C * 1 := by gcongr
      _ = _ := mul_one _
  have hstep : growthExponent d t / t * ((H + γ * Real.log 3) +
      C / blockLength κ γ * heightError R (H + γ * Real.log 3)) ≤
      growthExponent d t / t * (H + C / blockLength κ γ * heightError R H) +
        (1 + C) * Real.log 3 := by
    have h1 : (H + γ * Real.log 3) + C / blockLength κ γ * heightError R (H + γ * Real.log 3) ≤
        (H + C / blockLength κ γ * heightError R H) + γ * Real.log 3 * (1 + C) := by
      nlinarith [mul_le_mul_of_nonneg_left hBR hCh]
    calc _ ≤ growthExponent d t / t * ((H + C / blockLength κ γ * heightError R H) +
          γ * Real.log 3 * (1 + C)) := mul_le_mul_of_nonneg_left h1 hA0
      _ = growthExponent d t / t * (H + C / blockLength κ γ * heightError R H) +
          (growthExponent d t / t * γ) * (Real.log 3 * (1 + C)) := by ring
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hAt (by positivity : 0 ≤ Real.log 3 * (1 + C))
        nlinarith
  have hE : (2 * C * t * Real.sqrt γ + growthExponent d t * ((H + γ * Real.log 3) +
      C / blockLength κ γ * heightError R (H + γ * Real.log 3))) * (1 / t) =
      2 * C * Real.sqrt γ + growthExponent d t / t * ((H + γ * Real.log 3) +
      C / blockLength κ γ * heightError R (H + γ * Real.log 3)) := by
    field_simp
  rw [hE]
  nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 2 * C)]

end LagrangianIntermittency
