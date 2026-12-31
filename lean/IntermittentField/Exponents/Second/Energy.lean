module

public import IntermittentField.Exponents.Second.Step
import IntermittentField.Exponents.Conventions.Mean
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Inviscid.PreA.EnergyMoments
import IntermittentField.Equipartition.Measurable
import IntermittentField.Equipartition.EnergyMean
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Window.Objects

/-!
# Second order, Step 1: the total energy (08:241-244)

`τ_k(ν) = 𝔼[e_k·𝕐^ν_{A_*}e_k]` is bounded above uniformly in `ν` by the moments of `R = ivpre_R`
(`extwo_energy_upper`), and below, for `ν` small, by applying `extwo_cell_B` to the cell `A_*` itself with
`q = 1/2` and using `𝔼 𝔹^ν_{A_*} → b·Id`, `b ≥ 3/4` (`extwo_energy_lower`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The total energy is bounded uniformly in the viscosity. -/
theorem extwo_energy_upper (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ν : {v : ℝ // 0 < v}, ∑ k, ∫⁻ ω, ENNReal.ofReal (extwoTau { M with nu := ν.1, nu_pos := ν.2 } k ω)
        ∂M.P.toMeasure ≤ C := by
  obtain ⟨γ₀, h0, H⟩ := ivpre_R_moments d cstar hc
  refine ⟨γ₀, h0, fun γ hγ hle ↦ ?_⟩
  obtain ⟨B, hB, HB⟩ := H γ hγ hle 2
  refine ⟨d * (ENNReal.ofReal ((((3 : ℝ) ^ (-2 : ℤ)) ^ d)⁻¹) * B), ENNReal.mul_lt_top (by simp)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB), fun M hM hrot ν ↦ ?_⟩
  set M' : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 } with hM'
  have hR := HB M' hM hrot ⟨M'.nu, M'.nu_pos⟩
  calc _ ≤ ∑ k : Fin d, ENNReal.ofReal ((((3 : ℝ) ^ (-2 : ℤ)) ^ d)⁻¹) * B := Finset.sum_le_sum fun k _ ↦ by
        refine le_trans (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
          (extwo_energy_le M' ω (extwo_vecNorm_single k) (hQ := compare_cube_mono (0 : Vec d) (k := -2) (l := 0) (by norm_num)))) ?_
        have hR0 : ∀ ω, 0 ≤ ivpre_R M' ⟨M'.nu, M'.nu_pos⟩ ω := fun ω ↦ zero_le_one.trans (ivpre_one_le_R _ _ _)
        have : ∀ ω, ENNReal.ofReal ((((3 : ℝ) ^ (-2 : ℤ)) ^ d)⁻¹ * ivpre_R M' ⟨M'.nu, M'.nu_pos⟩ ω ^ 2) =
            ENNReal.ofReal ((((3 : ℝ) ^ (-2 : ℤ)) ^ d)⁻¹) *
              ENNReal.ofReal (ivpre_R M' ⟨M'.nu, M'.nu_pos⟩ ω) ^ (2 : ℝ) := fun ω ↦ by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (hR0 ω), ENNReal.rpow_two]
        simp_rw [this]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = _ := by simp

theorem extwo_ofReal_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable f μ) : ENNReal.ofReal (∫ ω, f ω ∂μ) ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ := by
  have hg : Integrable (fun ω ↦ max (f ω) 0) μ := hf.pos_part
  calc ENNReal.ofReal (∫ ω, f ω ∂μ) ≤ ENNReal.ofReal (∫ ω, max (f ω) 0 ∂μ) :=
        ENNReal.ofReal_le_ofReal (integral_mono hf hg fun ω ↦ le_max_left _ _)
    _ = ∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun ω ↦ le_max_right _ _)
    _ = _ := lintegral_congr fun ω ↦ by
        rcases le_total (f ω) 0 with h | h
        · simp [max_eq_right h, ENNReal.ofReal_of_nonpos h]
        · simp [max_eq_left h]

theorem extwo_real_step {A x : ℝ} (hA : 0 < A) (hx : 0 ≤ x)
    (h : 5 / 8 ≤ A ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) + 1 / 8) : 1 / (4 * A) ≤ x := by
  rw [← Real.mul_rpow hA.le hx] at h
  have h2 : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ ((A * x) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  rw [← Real.rpow_mul (mul_nonneg hA.le hx)] at h2
  norm_num at h2
  rw [div_le_iff₀ (by positivity)]
  nlinarith


theorem extwo_entry_le (B : Mat d) (a : Fin d) : B a a ≤ vecNorm (matVecMul B (Pi.single a 1)) := by
  have h1 : matVecMul B (Pi.single a 1) a = B a a := by
    simp [matVecMul, Pi.single_apply]
  have h2 := PiLp.norm_apply_le (WithLp.toLp 2 (matVecMul B (Pi.single a 1)) : EuclideanSpace ℝ (Fin d)) a
  rw [Real.norm_eq_abs] at h2
  exact (le_abs_self _).trans (h1 ▸ h2)

/-- The constants of Step 1: `t₀`, the cut `K = C(1+t₀)⁶` and `ε = Ce^{-t₀}` with `9 C_f ε ≤ 1/8`. -/
theorem extwo_lower_consts {Cf C : ℝ} (hCf : 0 < Cf) (hC : 0 < C) :
    ∃ t₀ : ℝ, 1 ≤ t₀ ∧ 9 * Cf * (C * Real.exp (-t₀)) ≤ 1 / 8 := by
  have h72 : 0 < 72 * Cf * C := by positivity
  refine ⟨max 1 (Real.log (72 * Cf * C)), le_max_left _ _, ?_⟩
  have h1 : -max 1 (Real.log (72 * Cf * C)) ≤ Real.log (72 * Cf * C)⁻¹ := by
    rw [Real.log_inv]; linarith [le_max_right 1 (Real.log (72 * Cf * C))]
  have h2 : Real.exp (-max 1 (Real.log (72 * Cf * C))) ≤ (72 * Cf * C)⁻¹ :=
    (Real.exp_le_exp.2 h1).trans_eq (Real.exp_log (inv_pos.2 h72))
  calc 9 * Cf * (C * Real.exp (-max 1 (Real.log (72 * Cf * C))))
      = 9 * Cf * C * Real.exp (-max 1 (Real.log (72 * Cf * C))) := by ring
    _ ≤ 9 * Cf * C * (72 * Cf * C)⁻¹ := by gcongr
    _ = 1 / 8 := by field_simp; norm_num

/-- Jensen: `𝔼 τ^{1/2} ≤ (𝔼 τ)^{1/2}` for the energy of `A_*`. -/
theorem extwo_energy_sqrt (M : ABKModel d) (a : Fin d) :
    ∫⁻ ω, ENNReal.ofReal (extwoTau M a ω ^ (1 / 2 : ℝ)) ∂M.P.toMeasure ≤
      (∫⁻ ω, ENNReal.ofReal (extwoTau M a ω) ∂M.P.toMeasure) ^ (1 / 2 : ℝ) := by
  have hQ : cube (0 : Vec d) (-2) ⊆ cube 0 0 := compare_cube_mono (0 : Vec d) (k := -2) (l := 0) (by norm_num)
  have hτ0 : ∀ ω, 0 ≤ extwoTau M a ω := fun ω ↦ equi_energy_nonneg M 0 _ _ _ hQ ω
  have hm : Measurable fun ω ↦ ENNReal.ofReal (extwoTau M a ω ^ (1 / 2 : ℝ)) :=
    ((equi_measurable_energyTensor M 0 (-2) 0 (Pi.single a 1) hQ).pow_const _).ennreal_ofReal
  have h := extwo_holder M.P.toMeasure hm Set.univ
  rw [Measure.restrict_toMeasurable (by simp), Measure.restrict_univ] at h
  simp only [measure_univ, ENNReal.one_rpow, mul_one] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr fun ω ↦ ?_
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.rpow_nonneg (hτ0 ω) _), ← Real.rpow_natCast, ← Real.rpow_mul (hτ0 ω)]
  norm_num

/-- Step 1, lower bound at a fixed viscosity: if `𝔼 (𝔹_{A_*})_{aa} > 5/8` then `τ_a ≥ c₁`. -/
theorem extwo_energy_lower_of_mean (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ c₁ : ℝ, 0 < γ₀ ∧ 0 < c₁ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ a : Fin d,
      5 / 8 < ∫ ω, cubeMatrix M.nu_pos 0 0 (cube 0 (-2)) ω a a ∂M.P.toMeasure →
      ENNReal.ofReal c₁ ≤ ∫⁻ ω, ENNReal.ofReal (extwoTau M a ω) ∂M.P.toMeasure := by
  obtain ⟨γ₁, Cf, h1, hCf, HB⟩ := extwo_cell_B d hd cstar hc
  obtain ⟨C, γ₂, hC, hγ₂, HT⟩ := extwo_tail d hd hc.1
  obtain ⟨t₀, ht₀, hη⟩ := extwo_lower_consts hCf hC
  have hK0 : 0 < C * (1 + t₀) ^ 6 := by positivity
  refine ⟨min (min γ₁ γ₂) 1, 1 / (144 * (C * (1 + t₀) ^ 6) ^ 2), lt_min (lt_min h1 hγ₂) one_pos,
    by positivity, fun γ hγ hle M hM hrot a hν ↦ ?_⟩
  have hγ1 : γ ≤ γ₁ := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hγ2 : γ ≤ γ₂ := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hγ4 : γ ≤ 1 := hle.trans (min_le_right _ _)
  have hint : Integrable (fun ω ↦ cubeMatrix M.nu_pos 0 0 (cube 0 (-2)) ω a a) M.P.toMeasure := by
    by_contra h
    rw [integral_undef h] at hν
    norm_num at hν
  have hA : ENNReal.ofReal (5 / 8) ≤ ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul
      (cubeMatrix M.nu_pos 0 0 (cube 0 (-2)) ω) (Pi.single a 1))) ∂M.P.toMeasure :=
    (ENNReal.ofReal_le_ofReal hν.le).trans ((extwo_ofReal_integral_le hint).trans
      (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (extwo_entry_le _ a)))
  have hT := HT γ M hM hrot hγ2 0 (-2) (by norm_num) t₀ ht₀
  have hcell := HB γ hγ hγ1 M hM hrot (Pi.single a 1) (extwo_vecNorm_single a) 2 le_rfl 0 (by simp [cellIndex])
    (C * (1 + t₀) ^ 6) (ENNReal.ofReal (C * Real.exp (-t₀))) (by simpa [TwoLevel.latticePt_zero] using hT)
    (1 / 2) (by norm_num)
  have e1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  simp only [TwoLevel.latticePt_zero, e1, Real.rpow_one] at hcell
  have hH := extwo_energy_sqrt M a
  set X := ∫⁻ ω, ENNReal.ofReal (extwoTau M a ω) ∂M.P.toMeasure with hX
  by_cases hXt : X = ⊤
  · rw [hXt]; exact le_top
  set A : ℝ := 4 * (3 : ℝ) ^ (γ * ((2 : ℤ) : ℝ)) * (C * (1 + t₀) ^ 6) ^ 2 with hA'
  have hA0 : 0 < A := by positivity
  have h9 : (3 : ℝ) ^ (γ * ((2 : ℤ) : ℝ)) ≤ 9 := by
    calc (3 : ℝ) ^ (γ * ((2 : ℤ) : ℝ)) ≤ (3 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ = 9 := by norm_num
  have hε : ENNReal.ofReal (Cf * 3 ^ 2) * ENNReal.ofReal (C * Real.exp (-t₀)) ≤ ENNReal.ofReal (1 / 8) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    norm_num
    linarith
  have h1 : ENNReal.ofReal (5 / 8) ≤ ENNReal.ofReal (A ^ (1 / 2 : ℝ)) * X ^ (1 / 2 : ℝ) + ENNReal.ofReal (1 / 8) :=
    hA.trans (hcell.trans (add_le_add (mul_le_mul' le_rfl hH) hε))
  rw [← ENNReal.ofReal_toReal hXt, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hA0.le _), ← ENNReal.ofReal_add (by positivity) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 := extwo_real_step hA0 ENNReal.toReal_nonneg h1
  rw [← ENNReal.ofReal_toReal hXt]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ h2)
  rw [one_div_le_one_div (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right h9 (sq_nonneg (C * (1 + t₀) ^ 6))
  rw [hA']
  nlinarith

/-- Step 1, lower bound: for `ν` small, `∑_k τ_k(ν) ≥ c₁`, with `c₁` independent of `γ ≤ γ₀` and of `M`. -/
theorem extwo_energy_lower (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ c₁ : ℝ, 0 < γ₀ ∧ 0 < c₁ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0), ENNReal.ofReal c₁ ≤
        ∑ k, ∫⁻ ω, ENNReal.ofReal (extwoTau { M with nu := ν.1, nu_pos := ν.2 } k ω) ∂M.P.toMeasure := by
  obtain ⟨γ₁, c₁, h1, hc1, H⟩ := extwo_energy_lower_of_mean d hd cstar hc
  obtain ⟨γ₃, h3, HM⟩ := exconv_limit_mean d hd cstar hc
  refine ⟨min γ₁ γ₃, c₁, lt_min h1 h3, hc1, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨b, hb, -, hlim⟩ := HM γ hγ (hle.trans (min_le_right _ _)) M hM hrot
  set a : Fin d := ⟨0, Nat.pos_of_neZero d⟩ with ha
  have hb' : (5 / 8 : ℝ) < b * (1 : Mat d) a a := by
    rw [Matrix.one_apply_eq, mul_one]; linarith [(abs_le.1 hb).1]
  filter_upwards [(hlim 0 a a).eventually (lt_mem_nhds hb')] with ν hν
  simp only [zero_sub] at hν
  exact (H γ hγ (hle.trans (min_le_left _ _)) { M with nu := ν.1, nu_pos := ν.2 } hM hrot a hν).trans
    (Finset.single_le_sum (f := fun k : Fin d ↦ ∫⁻ ω, ENNReal.ofReal
      (extwoTau { M with nu := ν.1, nu_pos := ν.2 } k ω) ∂M.P.toMeasure) (fun _ _ ↦ zero_le) (Finset.mem_univ a))

end IntermittentField
