module

public import IntermittentField.Inviscid.Selection.ChainAux
import IntermittentField.Inviscid.Cell.RegConst

/-!
# The dyadic chain bound (e.inv.chain) (07:106–109, Step 5)
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `‖u̇^t‖_{L¹(D)}` as a function of `(t, ω)` on `ℝ × shells`, extended by `0` to `t ≤ 0`. -/
private noncomputable def ivselA_F (e : Vec d) (t : ℝ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  if 0 < t then ENNReal.ofReal (ivderiv_L1 e ω t) else 0

private theorem ivselA_measurable_F (e : Vec d) : Measurable fun p : ℝ × (ℤ → ShellField d) ↦ ivselA_F e p.1 p.2 := by
  let S : Set (ℝ × (ℤ → ShellField d)) := {p | 0 < p.1}
  have hg0 : Measurable fun p : S ↦ ((⟨p.1.1, p.2⟩ : {v : ℝ // 0 < v}), p.1.2) :=
    (measurable_subtype_coe.fst.subtype_mk).prodMk measurable_subtype_coe.snd
  have hf : Measurable fun p : S ↦ ENNReal.ofReal (ivderiv_L1 e p.1.2 p.1.1) := by
    have h1 := (ivderiv_measurable_L1 e).comp hg0
    exact ENNReal.measurable_ofReal.comp h1
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_fst
  have h := Measurable.dite (s := S) hf (g := fun _ ↦ (0 : ℝ≥0∞)) measurable_const hS
  simpa only [dite_eq_ite, ivselA_F, S, Set.mem_ofPred_eq] using h

private theorem ivselA_ofReal_integral_Ioc (e : Vec d) (ω : ℤ → ShellField d) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ENNReal.ofReal (∫ τ in s..t, ivderiv_L1 e ω τ) ≤ ∫⁻ τ in Ioc s t, ivselA_F e τ ω := by
  have hc : ContinuousOn (ivderiv_L1 e ω) (Icc s t) :=
    (ivselA_continuousOn_L1 e ω).mono fun x hx ↦ hs.trans_le hx.1
  rw [intervalIntegral.integral_of_le hst, ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (Filter.Eventually.of_forall (ivderiv_L1_nonneg e ω))]
  exact (setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by simp [ivselA_F, hs.trans hτ.1]).le

/-- (e.inv.derivative.L2) for `t ∈ (b/2, b]`: `E ‖u̇^t‖_{L¹}² ≤ (2 C/b)²`. -/
private theorem ivselA_F_sq (e : Vec d) {μ : Measure (ℤ → ShellField d)} {Cm b t : ℝ} (hb : 0 < b)
    (ht : b / 2 < t) (hm : eLpNorm (fun ω ↦ t * ivderiv_L1 e ω t) 2 μ ≤ ENNReal.ofReal Cm) :
    ∫⁻ ω, ivselA_F e t ω ^ 2 ∂μ ≤ ENNReal.ofReal (2 * Cm / b) ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hf : AEStronglyMeasurable (fun ω ↦ t * ivderiv_L1 e ω t) μ :=
    (measurable_const.mul ((ivderiv_measurable_L1 e).comp
      (measurable_const.prodMk measurable_id (f := fun _ : ℤ → ShellField d ↦ (⟨t, ht0⟩ : {v : ℝ // 0 < v}))))).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf,
    show (2 : ℝ≥0∞).toReal = 2 from rfl] at hm
  have h2 : ∫⁻ ω, ENNReal.ofReal (t * ivderiv_L1 e ω t) ^ 2 ∂μ ≤ ENNReal.ofReal Cm ^ 2 := by
    have := ENNReal.rpow_le_rpow hm (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one, ENNReal.rpow_two] at this
    refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) this
    rw [Real.enorm_of_nonneg (mul_nonneg ht0.le (ivderiv_L1_nonneg e ω t)), ENNReal.rpow_two]
  calc ∫⁻ ω, ivselA_F e t ω ^ 2 ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (2 / b) ^ 2 * ENNReal.ofReal (t * ivderiv_L1 e ω t) ^ 2 ∂μ := lintegral_mono fun ω ↦ by
        rw [← mul_pow]
        refine pow_le_pow_left₀ zero_le ?_ 2
        simp only [ivselA_F, ht0, ite_true]
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 ≤ 2 / b * t := by rw [div_mul_eq_mul_div, le_div_iff₀ hb]; linarith
        nlinarith [ivderiv_L1_nonneg e ω t]
    _ = ENNReal.ofReal (2 / b) ^ 2 * ∫⁻ ω, ENNReal.ofReal (t * ivderiv_L1 e ω t) ^ 2 ∂μ :=
        lintegral_const_mul' _ _ (by simp)
    _ ≤ ENNReal.ofReal (2 / b) ^ 2 * ENNReal.ofReal Cm ^ 2 := mul_le_mul_right h2 _
    _ = _ := by
        rw [← mul_pow, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

private theorem ivselA_ofReal_prod {c A Y q r : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hY : 0 ≤ Y) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    ENNReal.ofReal (c * A ^ q * Y ^ r) = ENNReal.ofReal c * (ENNReal.ofReal A ^ q * ENNReal.ofReal Y ^ r) := by
  rw [mul_assoc, ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (Real.rpow_nonneg hA q),
    ENNReal.ofReal_rpow_of_nonneg hA hq, ENNReal.ofReal_rpow_of_nonneg hY hr]

/-- (e.inv.chain) (07:106–109): for the dyadic grid `t_i = (b/2)(1 + i 2^{-j})` of level `j`, the largest increment
`max_i ‖u^{t_{i+1}} - u^{t_i}‖_{L^∞(D)}` is bounded, almost surely, by a measurable `G` with
`E G ≤ C η_0(b)^κ 2^{-q j}` (`κ = κ₁ q₀/2`, `q = q₀/8`, `q₀ = 1/(2d+1)`), for `|e| ≤ 1`. -/
theorem ivselA_chain (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∃ κ q C : ℝ, 0 < κ ∧ 0 < q ∧ 0 < C ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s₀ : ℝ, Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 s₀) → ∀ b : ℝ, 0 < b → b ≤ s₀ → ∀ e : Vec d, vecNorm e ≤ 1 →
      ∀ j : ℕ, ∃ G : (ℤ → ShellField d) → ℝ≥0∞, Measurable G ∧
        (∀ᵐ ω ∂M.P.toMeasure, ∀ i : ℕ, i < 2 ^ j →
          ivselA_linf (ivderiv_w e ω (ivselA_tau b j (i + 1)) - ivderiv_w e ω (ivselA_tau b j i)) ≤ G ω) ∧
        ∫⁻ ω, G ω ∂M.P.toMeasure ≤ ENNReal.ofReal (C * (b / s₀) ^ κ * (2 : ℝ) ^ (-(q * j))) := by
  obtain ⟨CH, hCH, CtH, hCtH, hHM⟩ := ivselA_holder_moment d hd cstar hc
  obtain ⟨Ct1, hCt1, hL1⟩ := ivselA_L1 d hd cstar hc
  obtain ⟨Creg, hCreg, hreg⟩ := ivcell_exists_regConst d cstar hc (max Ct1 CtH)
  obtain ⟨κ₁, γ1, hκ₁, hγ1, hL1γ⟩ := hL1 Creg ((le_max_left _ _).trans hCreg) hreg
  obtain ⟨γ2, hγ2, -, hHMγ⟩ := hHM Creg ((le_max_right _ _).trans hCreg)
  obtain ⟨γ3, hγ3, hm3⟩ := ivderiv_L1_moment d hd cstar hc
  refine ⟨min (min γ1 γ2) γ3, lt_min (lt_min hγ1 hγ2) hγ3, fun γ hγ hle ↦ ?_⟩
  obtain ⟨-, B, hB, hmom⟩ := hHMγ γ hγ ((hle.trans (min_le_left _ _)).trans (min_le_right _ _))
  obtain ⟨CL, hCL, hL1M⟩ := hL1γ γ hγ ((hle.trans (min_le_left _ _)).trans (min_le_left _ _))
  obtain ⟨Cm, hCm, hmo⟩ := hm3 γ hγ (hle.trans (min_le_right _ _))
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set q₀ : ℝ := 1 / (2 * (d : ℝ) + 1) with hq₀
  have hq₀0 : 0 < q₀ := by positivity
  have hq₀1 : q₀ < 1 := by rw [hq₀, div_lt_one (by positivity)]; linarith [(Nat.one_le_cast.2 (by omega : 1 ≤ d) : (1 : ℝ) ≤ d)]
  set p : ℝ := 16 * d with hp
  have hp1 : 1 < p := by rw [hp]; linarith [(Nat.one_le_cast.2 (by omega : 1 ≤ d) : (1 : ℝ) ≤ d)]
  set C₃ : ℝ := Real.sqrt d + 2 * CH * (2 * B.toReal) ^ (1 / p) with hC₃
  have hC₃0 : 0 < C₃ := by
    have : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
    have : 0 ≤ 2 * CH * (2 * B.toReal) ^ (1 / p) := by positivity
    linarith
  refine ⟨κ₁ * q₀ / 2, q₀ / 8, 2 * (2 ^ d * d) * (CL * Cm) ^ (q₀ / 2) * C₃ ^ (1 - q₀), by positivity, by positivity,
    by positivity, fun M hM hrot s₀ hs₀ b hb hbs e he j ↦ ?_⟩
  set μ := M.P.toMeasure with hμ
  have hτ0 : ∀ i : ℕ, b / 2 ≤ ivselA_tau b j i := fun i ↦ by
    unfold ivselA_tau
    have : (0 : ℝ) ≤ (i : ℝ) / 2 ^ j := by positivity
    nlinarith
  have hτpos : ∀ i : ℕ, 0 < ivselA_tau b j i := fun i ↦ by linarith [hτ0 i]
  have hτ1 : ∀ i : ℕ, i ≤ 2 ^ j → ivselA_tau b j i ≤ b := fun i hi ↦ by
    unfold ivselA_tau
    have : (i : ℝ) / 2 ^ j ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hi)
    nlinarith
  let ν : Fin (2 ^ j + 1) → {v : ℝ // 0 < v} := fun i ↦ ⟨ivselA_tau b j i, hτpos i⟩
  choose Kα Kh hKαm hKhm hKα1 hKh1 hKα8 hKh16 hae using fun i ↦ hmom M hM hrot (ν i)
  have hnsq : vecNormSq e ≤ 1 := by
    rw [← vecNorm_sq_eq_vecNormSq]; nlinarith [vecNorm_nonneg e]
  have hs₀0 : 0 < s₀ := hb.trans_le hbs
  have hη0 : 0 < b / s₀ := div_pos hb hs₀0
  -- the `L¹` mass of the increments
  obtain ⟨-, hL1b⟩ := hL1M M hM hrot s₀ hs₀ ⟨b, hb⟩ hbs e
  have hX : ∫⁻ ω, (∫⁻ t in Ioc (b / 2) b, ivselA_F e t ω) ∂μ ≤ ENNReal.ofReal (CL * (b / s₀) ^ κ₁) := by
    refine (lintegral_mono fun ω ↦ ?_).trans (hL1b.trans (ENNReal.ofReal_le_ofReal ?_))
    · calc ∫⁻ t in Ioc (b / 2) b, ivselA_F e t ω = ∫⁻ t in Ioc (b / 2) b, ENNReal.ofReal (ivderiv_L1 e ω t) :=
          setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [ivselA_F, (show 0 < t by linarith [ht.1])]
        _ ≤ ∫⁻ t in Ioc 0 b, ENNReal.ofReal (ivderiv_L1 e ω t) :=
          lintegral_mono_set (Ioc_subset_Ioc_left (by linarith))
    · have : 0 ≤ CL * (b / s₀) ^ κ₁ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left he this]
  have hZ : ∀ t ∈ Ioc (b / 2) b, ∫⁻ ω, ivselA_F e t ω ^ 2 ∂μ ≤ ENNReal.ofReal (2 * Cm / b) ^ 2 := fun t ht ↦
    ivselA_F_sq e hb ht.1 (hmo M hM hrot ⟨t, by linarith [ht.1]⟩ e hnsq)
  obtain ⟨hA1', hA2⟩ := ivselA_chain_mass (μ := μ) (ivselA_measurable_F e) hb j hX hZ
  set Astar : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ⨆ i : Fin (2 ^ j),
    ∫⁻ t in Ioc (ivselA_tau b j i) (ivselA_tau b j (i + 1)), ivselA_F e t ω with hAstar
  set Kstar : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ⨆ i : Fin (2 ^ j + 1), ENNReal.ofReal (Kh i ω) with hKstar
  set Ystar : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (Real.sqrt d) + ENNReal.ofReal CH * (Kstar ω + Kstar ω) with hYstar
  have hAm : Measurable Astar := Measurable.iSup fun i ↦
    ((ivselA_measurable_F e).comp measurable_swap).lintegral_prod_right'
  have hKm : Measurable Kstar := Measurable.iSup fun i ↦ ENNReal.measurable_ofReal.comp (hKhm i)
  have hYm : Measurable Ystar := measurable_const.add (measurable_const.mul (hKm.add hKm))
  have hc1 : (0 : ℝ) ≤ 2 * (2 ^ d * d) := by positivity
  refine ⟨fun ω ↦ ENNReal.ofReal (2 * (2 ^ d * d)) * (Astar ω ^ q₀ * Ystar ω ^ (1 - q₀)),
    measurable_const.mul ((hAm.pow_const _).mul (hYm.pow_const _)), ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hae] with ω hω i hi
    have hi1 : i + 1 < 2 ^ j + 1 + 1 := by omega
    have hs := hτpos i
    have hst : ivselA_tau b j i ≤ ivselA_tau b j (i + 1) := by
      have := ivselA_tau_sub b j i; have : 0 < b / 2 ^ (j + 1) := by positivity
      linarith
    have h := ivselA_step (by omega : 0 < d) e ω hs hst he hCH (zero_le_one.trans (hKh1 ⟨i + 1, by omega⟩ ω))
      (zero_le_one.trans (hKh1 ⟨i, by omega⟩ ω)) (hω ⟨i + 1, by omega⟩ e).2 (hω ⟨i, by omega⟩ e).2
    refine h.trans ?_
    have hA0 : 0 ≤ ∫ τ in ivselA_tau b j i..ivselA_tau b j (i + 1), ivderiv_L1 e ω τ :=
      intervalIntegral.integral_nonneg hst fun x _ ↦ ivderiv_L1_nonneg e ω x
    have hK1 := zero_le_one.trans (hKh1 ⟨i + 1, by omega⟩ ω)
    have hK0 := zero_le_one.trans (hKh1 ⟨i, by omega⟩ ω)
    rw [ivselA_ofReal_prod hc1 hA0 (by positivity) hq₀0.le (by linarith)]
    refine mul_le_mul_right (mul_le_mul' (ENNReal.rpow_le_rpow ?_ hq₀0.le) (ENNReal.rpow_le_rpow ?_ (by linarith))) _
    · exact (ivselA_ofReal_integral_Ioc e ω hs hst).trans (le_iSup (fun i : Fin (2 ^ j) ↦
        ∫⁻ t in Ioc (ivselA_tau b j i) (ivselA_tau b j (i + 1)), ivselA_F e t ω) ⟨i, hi⟩)
    · rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hCH.le,
        ENNReal.ofReal_add hK1 hK0]
      refine add_le_add le_rfl (mul_le_mul_right (add_le_add ?_ ?_) _)
      · exact le_iSup (fun i : Fin (2 ^ j + 1) ↦ ENNReal.ofReal (Kh i ω)) ⟨i + 1, by omega⟩
      · exact le_iSup (fun i : Fin (2 ^ j + 1) ↦ ENNReal.ofReal (Kh i ω)) ⟨i, by omega⟩
  · set η := b / s₀ with hη
    have hz : (2 : ℝ) ^ j * ((b / 2 ^ (j + 1)) ^ 2 * (2 * Cm / b) ^ 2) = (Cm * (2 : ℝ) ^ (-(j : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(j : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num),
        show -(j : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(j : ℝ) by push_cast; ring, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      field_simp
      ring
    have hW : (2 ^ j * (ENNReal.ofReal (b / 2 ^ (j + 1)) ^ 2 * ENNReal.ofReal (2 * Cm / b) ^ 2) : ℝ≥0∞) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Cm * (2 : ℝ) ^ (-(j : ℝ) / 2)) := by
      have : (2 ^ j * (ENNReal.ofReal (b / 2 ^ (j + 1)) ^ 2 * ENNReal.ofReal (2 * Cm / b) ^ 2) : ℝ≥0∞) =
          ENNReal.ofReal ((2 : ℝ) ^ j * ((b / 2 ^ (j + 1)) ^ 2 * (2 * Cm / b) ^ 2)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]
        simp
      rw [this, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), hz, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (by positivity)]
    have hI : ∫⁻ ω, Astar ω ∂μ ≤ ENNReal.ofReal ((CL * η ^ κ₁) ^ (1 / 2 : ℝ) *
        (Cm * (2 : ℝ) ^ (-(j : ℝ) / 2)) ^ (1 / 2 : ℝ)) := by
      set I := ∫⁻ ω, Astar ω ∂μ
      calc I = I ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
        _ ≤ ENNReal.ofReal (CL * η ^ κ₁) ^ (1 / 2 : ℝ) * ENNReal.ofReal (Cm * (2 : ℝ) ^ (-(j : ℝ) / 2)) ^ (1 / 2 : ℝ) :=
            mul_le_mul' (ENNReal.rpow_le_rpow hA1' (by norm_num))
              (ENNReal.rpow_le_rpow (hA2.trans hW.le) (by norm_num))
        _ = _ := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    have hK : ∫⁻ ω, Kstar ω ∂μ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) / p) * (2 * B.toReal) ^ (1 / p)) := by
      refine (ivselA_lintegral_iSup_le (μ := μ) (x := fun (i : Fin (2 ^ j + 1)) ω ↦ ENNReal.ofReal (Kh i ω))
        (fun i ↦ ENNReal.measurable_ofReal.comp (hKhm i)) hp1 (B := B) hKh16).trans ?_
      have hBr : B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB.ne).symm
      have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have hle : (((2 ^ j + 1 : ℕ) : ℝ≥0∞) * B) ≤ ENNReal.ofReal ((2 : ℝ) ^ j * (2 * B.toReal)) := by
        rw [hBr, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        push_cast
        nlinarith [ENNReal.toReal_nonneg (a := B)]
      rw [Fintype.card_fin]
      refine (ENNReal.rpow_le_rpow hle (by positivity)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 3
      ring
    have hY : ∫⁻ ω, Ystar ω ∂μ ≤ ENNReal.ofReal (C₃ * (2 : ℝ) ^ ((j : ℝ) / p)) := by
      have h1 : ∫⁻ ω, Ystar ω ∂μ = ENNReal.ofReal (Real.sqrt d) +
          ENNReal.ofReal CH * (∫⁻ ω, Kstar ω ∂μ + ∫⁻ ω, Kstar ω ∂μ) := by
        simp only [hYstar]
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hKm]
      rw [h1]
      set T : ℝ := (2 : ℝ) ^ ((j : ℝ) / p) * (2 * B.toReal) ^ (1 / p) with hT
      have hT0 : 0 ≤ T := by positivity
      calc _ ≤ ENNReal.ofReal (Real.sqrt d) + ENNReal.ofReal CH * (ENNReal.ofReal T + ENNReal.ofReal T) := by
            gcongr
        _ = ENNReal.ofReal (Real.sqrt d + CH * (T + T)) := by
            rw [← ENNReal.ofReal_add hT0 hT0, ← ENNReal.ofReal_mul hCH.le,
              ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity)]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hu : (1 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / p) := Real.one_le_rpow (by norm_num) (by positivity)
            rw [hC₃, hT]
            nlinarith [mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg (d : ℝ))]
    have hη1 : 0 ≤ η ^ κ₁ := by positivity
    calc ∫⁻ ω, ENNReal.ofReal (2 * (2 ^ d * d)) * (Astar ω ^ q₀ * Ystar ω ^ (1 - q₀)) ∂μ
        = ENNReal.ofReal (2 * (2 ^ d * d)) * ∫⁻ ω, (Astar ω ^ q₀ * Ystar ω ^ (1 - q₀)) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 * (2 ^ d * d)) * ((∫⁻ ω, Astar ω ∂μ) ^ q₀ * (∫⁻ ω, Ystar ω ∂μ) ^ (1 - q₀)) :=
          mul_le_mul_right (ivselA_holder_pow hAm.aemeasurable hYm.aemeasurable hq₀0 hq₀1) _
      _ ≤ ENNReal.ofReal (2 * (2 ^ d * d)) * (ENNReal.ofReal ((CL * η ^ κ₁) ^ (1 / 2 : ℝ) *
            (Cm * (2 : ℝ) ^ (-(j : ℝ) / 2)) ^ (1 / 2 : ℝ)) ^ q₀ *
          ENNReal.ofReal (C₃ * (2 : ℝ) ^ ((j : ℝ) / p)) ^ (1 - q₀)) := by
          gcongr
      _ = ENNReal.ofReal (2 * (2 ^ d * d) * ((CL * η ^ κ₁) ^ (1 / 2 : ℝ) *
            (Cm * (2 : ℝ) ^ (-(j : ℝ) / 2)) ^ (1 / 2 : ℝ)) ^ q₀ * (C₃ * (2 : ℝ) ^ ((j : ℝ) / p)) ^ (1 - q₀)) :=
          (ivselA_ofReal_prod hc1 (by positivity) (by positivity) hq₀0.le (by linarith)).symm
      _ = _ := by
          rw [mul_assoc (2 * (2 ^ d * (d : ℝ))), hp, ivselA_real_assembly (by omega : 0 < d) hCL hCm hC₃0 hη0 j]
          congr 1
          ring
