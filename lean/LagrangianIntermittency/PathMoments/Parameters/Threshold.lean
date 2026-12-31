module

public import AnomalousScaling.Frozen.Defs.blockLength
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import IntermittentField.Exponents.Conventions.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The parameters of §12: the order `c♯` and the threshold `γ_R`

`sections/09-path.tex:29-41`: `c♯ = ½ min {1, c_cr, c_×}` (`e.mp.csharp`), `p♯ = c♯ (γh)^{−1/2}`, and the threshold
`γ_R` below which the conditions (i)–(iv) hold. The input constants are free real numbers. -/

public section

open Filter Topology AnomalousScaling

namespace LagrangianIntermittency.PathMoments

/-- `c♯ = ½ min {1, c_cr, c_×}` (`e.mp.csharp`). -/
@[expose] noncomputable def ljmpar_csharp (ccr cx : ℝ) : ℝ := min 1 (min ccr cx) / 2

/-- `0 < c♯`, `c♯ ≤ ½`, `c♯ ≤ c_cr/2` and `c♯ ≤ c_×/2`. -/
theorem ljmpar_csharp_bounds {ccr cx : ℝ} (hccr : 0 < ccr) (hcx : 0 < cx) :
    0 < ljmpar_csharp ccr cx ∧ ljmpar_csharp ccr cx ≤ 1 / 2 ∧ ljmpar_csharp ccr cx ≤ ccr / 2 ∧
      ljmpar_csharp ccr cx ≤ cx / 2 := by
  unfold ljmpar_csharp
  have h0 : 0 < min 1 (min ccr cx) := lt_min one_pos (lt_min hccr hcx)
  have h1 : min 1 (min ccr cx) ≤ 1 := min_le_left _ _
  have h2 : min 1 (min ccr cx) ≤ ccr := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : min 1 (min ccr cx) ≤ cx := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem ljmpar_tendsto_mul_log_pow (n : ℕ) :
    Tendsto (fun γ : ℝ ↦ γ * |Real.log γ| ^ n) (𝓝[>] 0) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : Tendsto (fun γ : ℝ ↦ γ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h
  have h := ((tendsto_log_mul_rpow_nhdsGT_zero (r := (n : ℝ)⁻¹) (by positivity)).abs).pow n
  rw [abs_zero, zero_pow hn.ne'] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  rw [abs_mul, mul_pow, abs_of_pos (Real.rpow_pos_of_pos hγ _),
    Real.rpow_inv_natCast_pow hγ.le hn.ne', mul_comm]

/-- `γ h |log γ|ⁿ → 0` for the block length `h`. -/
private theorem ljmpar_tendsto_blockLength {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    Tendsto (fun γ : ℝ ↦ γ * (blockLength κ γ : ℝ) * |Real.log γ| ^ n) (𝓝[>] 0) (𝓝 0) := by
  have h := ((ljmpar_tendsto_mul_log_pow (n + 1)).const_mul (κ / Real.log 3)).add
    (ljmpar_tendsto_mul_log_pow n)
  rw [mul_zero, add_zero] at h
  have hnn : ∀ γ : ℝ, (0 : ℝ) ≤ blockLength κ γ := fun γ ↦ by
    exact_mod_cast Int.ceil_nonneg (mul_nonneg hκ (abs_nonneg (Real.logb 3 γ)))
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    exact mul_nonneg (mul_nonneg hγ.le (hnn γ)) (by positivity)
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  have hb : (blockLength κ γ : ℝ) ≤ κ * (|Real.log γ| / Real.log 3) + 1 := by
    have := (Int.ceil_lt_add_one (κ * |Real.logb 3 γ|)).le
    unfold blockLength
    rw [Real.logb, abs_div, abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3))] at this ⊢
    exact this
  calc γ * (blockLength κ γ : ℝ) * |Real.log γ| ^ n
      ≤ γ * (κ * (|Real.log γ| / Real.log 3) + 1) * |Real.log γ| ^ n := by gcongr
    _ = κ / Real.log 3 * (γ * |Real.log γ| ^ (n + 1)) + γ * |Real.log γ| ^ n := by ring

/-- The threshold `γ_R` of `09:34-41`. For `γ ≤ γ_R`, with `h = ⌈κ|log₃ γ|⌉` and `p♯ = c♯ (γh)^{−1/2}`:
(i) `γ ≤ γ_thr` (take `γ_thr` the minimum of all input thresholds) and `C √γ |log γ| + 2γ log 3 ≤ 1`;
(ii) `h ≥ 4` and `h ≥ (1 + R) max {H_*, H_×, 2 C_row}`;
(iii) `p♯ ≥ 3`, `C_reg √γ ≤ ½` and `exp (−1/(16 C_reg γ)) ≤ ½`;
(iv) `2 p♯ h` is at most each of `c_loc γ⁻¹`, `(C_t γ |log γ|⁶)⁻¹`, `(4 C_reg γ log 3)⁻¹` (written as products),
and `2 c_ex C_ex C_t γ |log γ|⁶ h ≤ 1`. -/
theorem ljmpar_exists_threshold {κ csharp γthr Creg cloc : ℝ} (hκ : 2 / 3 < κ) (hcsharp : 0 < csharp)
    (hγthr : 0 < γthr) (hCreg : 0 < Creg) (hcloc : 0 < cloc) (Cht Hs Hx Crow Ct cex Cex R : ℝ) :
    ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γR →
      let h : ℝ := blockLength κ γ
      let psharp : ℝ := csharp * (γ * h) ^ (-(1 / 2 : ℝ))
      γ ≤ γthr ∧ Cht * Real.sqrt γ * |Real.log γ| + 2 * γ * Real.log 3 ≤ 1 ∧
      4 ≤ h ∧ Hs * (1 + R) ≤ h ∧ Hx * (1 + R) ≤ h ∧ 2 * Crow * (1 + R) ≤ h ∧
      3 ≤ psharp ∧ Creg * Real.sqrt γ ≤ 1 / 2 ∧ Real.exp (-(1 / (16 * Creg * γ))) ≤ 1 / 2 ∧
      2 * psharp * h * γ ≤ cloc ∧
      2 * psharp * h * (Ct * γ * |Real.log γ| ^ 6) ≤ 1 ∧
      2 * psharp * h * (4 * Creg * γ * Real.log 3) ≤ 1 ∧
      2 * cex * Cex * Ct * γ * |Real.log γ| ^ 6 * h ≤ 1 := by
  have hκ0 : (0 : ℝ) ≤ κ := by linarith
  obtain ⟨δ, hδ0, hδ⟩ := IntermittentField.exconv_small_sqrt_mul_log Cht
  obtain ⟨γ₀, hγ₀, -, hblock⟩ := IntermittentField.exconv_blockLength_threshold hκ
    (max 4 (max (Hs * (1 + R)) (max (Hx * (1 + R)) (2 * Crow * (1 + R))))) one_pos
  have hs : Tendsto (fun γ : ℝ ↦ Real.sqrt (γ * (blockLength κ γ : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ljmpar_tendsto_blockLength hκ0 0).sqrt
  have hs6 : Tendsto (fun γ : ℝ ↦ Real.sqrt (γ * (blockLength κ γ : ℝ)) * |Real.log γ| ^ 6)
      (𝓝[>] 0) (𝓝 0) := by
    have h12 := (ljmpar_tendsto_blockLength hκ0 12).sqrt
    rw [Real.sqrt_zero] at h12
    refine h12.congr fun γ ↦ ?_
    rw [Real.sqrt_mul' _ (by positivity), show |Real.log γ| ^ 12 = (|Real.log γ| ^ 6) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have small : ∀ {f : ℝ → ℝ} (a : ℝ) {b : ℝ}, 0 < b → Tendsto f (𝓝[>] 0) (𝓝 0) →
      ∀ᶠ γ in 𝓝[>] 0, a * f γ ≤ b := fun a b hb hf ↦
    (by simpa using hf.const_mul a : Tendsto _ _ (𝓝 (0 : ℝ))).eventually_le_const hb
  have hev := (small 3 hcsharp hs).and <| (small (2 * csharp) hcloc hs).and <|
    (small (2 * Ct * csharp) one_pos hs6).and <|
    (small (8 * Creg * Real.log 3 * csharp) one_pos hs).and
    (small (2 * cex * Cex * Ct) one_pos (ljmpar_tendsto_blockLength hκ0 6))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  refine ⟨min (1 / 32) (min u (min γthr (min δ (min γ₀ (min (1 / (16 * Creg)) ((2 * Creg)⁻¹ ^ 2)))))),
    lt_min (by norm_num) (lt_min hu (lt_min hγthr (lt_min hδ0 (lt_min hγ₀
      (lt_min (by positivity) (by positivity)))))), min_le_left _ _, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨h32, hγu, hγt, hγδ, hγγ₀, hγexp, hγsq⟩ := hle
  intro h psharp
  obtain ⟨h3s, hloc, hCt, hreg, hex⟩ := hsub ⟨hγ, hγu⟩
  have hh := (hblock γ hγ hγγ₀).1
  simp only [max_le_iff] at hh
  obtain ⟨h4, hHs, hHx, hCrow⟩ := hh
  have hx : 0 < γ * h := mul_pos hγ (lt_of_lt_of_le (by norm_num) h4)
  set s : ℝ := Real.sqrt (γ * h) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 hx
  have hp : psharp = csharp * s⁻¹ := by
    simp only [psharp, hsdef, Real.sqrt_eq_rpow, Real.rpow_neg hx.le]
  have hphg : psharp * h * γ = csharp * s := by
    have hsq : s ^ 2 = γ * h := Real.sq_sqrt hx.le
    rw [hp, mul_assoc, mul_comm h, ← hsq]
    field_simp
  refine ⟨hγt, ?_, h4, hHs, hHx, hCrow, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hδ γ hγ hγδ
    have h2 : Real.log 3 ≤ 2 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)).trans (by norm_num)
    have h3 : γ * Real.log 3 ≤ 1 / 32 * 2 :=
      mul_le_mul h32 h2 (Real.log_nonneg (by norm_num)) (by norm_num)
    linarith
  · rw [hp, ← div_eq_mul_inv, le_div_iff₀ hs0]
    exact h3s
  · have : Real.sqrt γ ≤ (2 * Creg)⁻¹ := (Real.sqrt_le_left (by positivity)).2 hγsq
    calc Creg * Real.sqrt γ ≤ Creg * (2 * Creg)⁻¹ := mul_le_mul_of_nonneg_left this hCreg.le
      _ = 1 / 2 := by field_simp
  · have h1 : 1 ≤ 1 / (16 * Creg * γ) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      rw [le_div_iff₀ (by positivity)] at hγexp
      linarith
    refine (Real.exp_le_exp.2 (neg_le_neg h1)).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  · calc 2 * psharp * h * γ = 2 * (psharp * h * γ) := by ring
      _ ≤ cloc := by rw [hphg, ← mul_assoc]; exact hloc
  · calc 2 * psharp * h * (Ct * γ * |Real.log γ| ^ 6)
        = 2 * Ct * (psharp * h * γ) * |Real.log γ| ^ 6 := by ring
      _ = 2 * Ct * csharp * (s * |Real.log γ| ^ 6) := by rw [hphg]; ring
      _ ≤ 1 := hCt
  · calc 2 * psharp * h * (4 * Creg * γ * Real.log 3)
        = 8 * Creg * Real.log 3 * (psharp * h * γ) := by ring
      _ = 8 * Creg * Real.log 3 * csharp * s := by rw [hphg]; ring
      _ ≤ 1 := hreg
  · calc 2 * cex * Cex * Ct * γ * |Real.log γ| ^ 6 * h
        = 2 * cex * Cex * Ct * (γ * h * |Real.log γ| ^ 6) := by ring
      _ ≤ 1 := hex

end LagrangianIntermittency.PathMoments
