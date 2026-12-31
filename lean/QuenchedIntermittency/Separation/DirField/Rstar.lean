module

public import QuenchedIntermittency.Separation.DirField.Strain
public import QuenchedIntermittency.Separation.DirField.Field
import QuenchedIntermittency.Separation.Direction.Moments
import AnomalousScaling.Fresh.Cov.Moments
import AnomalousScaling.Fresh.Fresh.SecondMoments
import AnomalousScaling.Prelim.CountGeo.Paths

/-! # The choice of `r_*` (`08-separation.tex:42-46`)

`‖X_{r₀} - Ψ(0)_{11}‖_{L²} ≤ C 3^{-d r₀/2}` (AZ Lemma 6.1(c) with `ρ = 3^{r₀}/2`) and
`‖Ψ(0)_{11}‖ = λ_G` give `‖X_{r₀}‖ ≥ λ_G/2` for `r₀ ≥ r_*`, and `E[Ψ(0) X_{r₀}]/‖X_{r₀}‖` is within
`C 3^{-d r₀/2}` of `D_str`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling AnomalousScaling.Fresh

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d]

/-- Second moments of the stationary matrix `Ψ(0)` and of `X_{r₀} - Ψ(0)_{11}` (AZ Lemma 6.1(c)). -/
theorem qidirB_stationary_bounds (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Mg : ABKModel d) (γ c : ℝ), IsShellModel Mg γ c →
      (∀ a b : Fin d, MemLp (fun ω : ℤ → ShellField d ↦ oneShellStationary 0 (ω 0) a b) 2
          Mg.P.toMeasure ∧
        ∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω 0) a b ^ 2 ∂Mg.P.toMeasure ≤ C) ∧
      ∀ r₀ : ℤ, MemLp (fun ω : ℤ → ShellField d ↦
          qidirB_X r₀ (ω 0) - oneShellStationary 0 (ω 0) 0 0) 2 Mg.P.toMeasure ∧
        ∫ ω : ℤ → ShellField d, (qidirB_X r₀ (ω 0) - oneShellStationary 0 (ω 0) 0 0) ^ 2
          ∂Mg.P.toMeasure ≤ C * ((3 : ℝ) ^ r₀)⁻¹ ^ d := by
  obtain ⟨C₀, hC₀, h⟩ := exists_oneShellStationary_bounds d
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  refine ⟨2 ^ d * C₀, by positivity, fun Mg γ c hM ↦ ⟨fun a b ↦ ?_, fun r₀ ↦ ?_⟩⟩
  · obtain ⟨-, h1, -⟩ := h Mg γ c hM 0 0
    have hm : Measurable fun ω : ℤ → ShellField d ↦ oneShellStationary 0 (ω 0) a b :=
      (measurable_oneShellStationary_apply 0 a b).comp (measurable_pi_apply 0)
    have h1' : ∫⁻ ω : ℤ → ShellField d, ENNReal.ofReal (oneShellStationary 0 (ω 0) a b ^ 2)
        ∂Mg.P.toMeasure ≤ ENNReal.ofReal ((Real.sqrt C₀) ^ 2) := by
      rw [Real.sq_sqrt hC₀.le]
      refine (lintegral_oneShellEntry_sq_le Mg.P.toMeasure
        (fun ω : ℤ → ShellField d ↦ oneShellStationary 0 (ω 0)) a b).trans ?_
      simpa using h1
    obtain ⟨h3, h4⟩ := memLp_two_and_integral_sq_le_of_lintegral hm h1'
    exact ⟨h3, h4.trans (by rw [Real.sq_sqrt hC₀.le]; exact le_mul_of_one_le_left hC₀.le h2)⟩
  · have hU := cube_isDomain (0 : Vec d) r₀
    have h0U : (0 : Vec d) ∈ cube (0 : Vec d) r₀ := by
      rw [mem_cube_iff_norm_sub_lt, sub_zero, norm_zero]
      positivity
    have h3 := (h Mg γ c hM 0 0).2.2 _ hU ((3 : ℝ) ^ r₀ / 2) (by positivity) (by
      intro y hy
      rw [mem_cube_iff_norm_sub_lt, sub_zero]
      refine (pi_norm_lt_iff (by positivity)).2 fun i ↦ ?_
      have h1 := sq_apply_le_vecNormSq y i
      have h2 : vecNormSq y < ((3 : ℝ) ^ r₀ / 2) ^ 2 := by simpa [euclideanBall, euclideanSqDist] using hy
      rw [Real.norm_eq_abs]
      exact abs_lt_of_sq_lt_sq (h1.trans_lt h2) (by positivity))
    have hB : 0 ≤ 2 ^ d * C₀ * ((3 : ℝ) ^ r₀)⁻¹ ^ d := by positivity
    have hm : Measurable fun ω : ℤ → ShellField d ↦
        qidirB_X r₀ (ω 0) - oneShellStationary 0 (ω 0) 0 0 :=
      ((measurable_oneShellMatrix hU h0U 0 0).comp (measurable_pi_apply 0)).sub
        ((measurable_oneShellStationary_apply 0 0 0).comp (measurable_pi_apply 0))
    have h1' : ∫⁻ ω : ℤ → ShellField d, ENNReal.ofReal
        ((qidirB_X r₀ (ω 0) - oneShellStationary 0 (ω 0) 0 0) ^ 2) ∂Mg.P.toMeasure ≤
        ENNReal.ofReal ((Real.sqrt (2 ^ d * C₀ * ((3 : ℝ) ^ r₀)⁻¹ ^ d)) ^ 2) := by
      rw [Real.sq_sqrt hB]
      refine (lintegral_oneShellEntry_sq_le Mg.P.toMeasure
        (fun ω : ℤ → ShellField d ↦ oneShellMatrix hU (ω 0) 0 - oneShellStationary 0 (ω 0)) 0 0).trans
        (h3.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
      simp only [Int.cast_zero, mul_zero, Real.rpow_zero, mul_one, zpow_zero]
      rw [one_div, inv_div]
      ring
    obtain ⟨h5, h6⟩ := memLp_two_and_integral_sq_le_of_lintegral hm h1'
    refine ⟨h5, h6.trans_eq ?_⟩
    rw [Real.sq_sqrt hB]

omit [NeZero d] in
/-- `(√(3^{-r₀ d}))` as a real power: `√(((3^{r₀})⁻¹)^d) = 3^{-d r₀/2}`. -/
theorem qidirB_sqrt_inv_pow (d : ℕ) (r₀ : ℤ) :
    Real.sqrt (((3 : ℝ) ^ r₀)⁻¹ ^ d) = (3 : ℝ) ^ (-((d : ℝ) * r₀ / 2)) := by
  have h : (((3 : ℝ) ^ r₀)⁻¹) ^ d = ((3 : ℝ) ^ (-((d : ℝ) * r₀ / 2))) ^ 2 := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (-((d : ℝ) * r₀ / 2))) 2,
      ← Real.rpow_mul (by norm_num)]
    have : (-((d : ℝ) * r₀ / 2) * ((2 : ℕ) : ℝ)) = (((-r₀) * (d : ℤ) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [this, Real.rpow_intCast, zpow_mul, zpow_neg, zpow_natCast]
  rw [h, Real.sqrt_sq (by positivity)]

omit [NeZero d] in
private theorem qidirB_norm_toLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ = Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
  rw [norm_eq_sqrt_real_inner, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with ω h
  simp [h, pow_two]

omit [NeZero d] in
private theorem qidirB_sqrt_le_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ ω, f ω ^ 2 ∂μ) ≤ Real.sqrt (∫ ω, g ω ^ 2 ∂μ) +
      Real.sqrt (∫ ω, (f ω - g ω) ^ 2 ∂μ) := by
  have h3 := qidirB_norm_toLp (hf.sub hg)
  simp only [Pi.sub_apply] at h3
  rw [← qidirB_norm_toLp hf, ← qidirB_norm_toLp hg, ← h3, MemLp.toLp_sub]
  exact norm_le_norm_add_norm_sub' _ _

omit [NeZero d] in
/-- The abstract `L²` estimate behind the choice of `r_*`: if `x` is `ε`-close to `ψ₀` in `L²`,
`‖ψ₀‖ = λ`, `E[ψ ψ₀] = m` and `ε ≤ λ/2`, then `‖x‖ ≥ λ/2` and `E[ψ x]/‖x‖` is within
`(2‖ψ‖/λ + 2) ε` of `m/λ` (for `|m| ≤ λ²`). -/
private theorem qidirB_close {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ψ ψ₀ x : Ω → ℝ}
    (hψ : MemLp ψ 2 P) (hψ₀ : MemLp ψ₀ 2 P) (hx : MemLp x 2 P) {K ε lam m : ℝ} (hlam : 0 < lam)
    (hK : Real.sqrt (∫ ω, ψ ω ^ 2 ∂P) ≤ K) (hε : Real.sqrt (∫ ω, (x ω - ψ₀ ω) ^ 2 ∂P) ≤ ε)
    (hε2 : ε ≤ lam / 2) (hn0 : Real.sqrt (∫ ω, ψ₀ ω ^ 2 ∂P) = lam)
    (hm : ∫ ω, ψ ω * ψ₀ ω ∂P = m) (hmb : |m| ≤ lam ^ 2) :
    lam / 2 ≤ Real.sqrt (∫ ω, x ω ^ 2 ∂P) ∧
    |(∫ ω, ψ ω * ((Real.sqrt (∫ ω, x ω ^ 2 ∂P))⁻¹ * x ω) ∂P) - m / lam| ≤
      (2 * K / lam + 2) * ε := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sqrt (∫ ω, x ω ^ 2 ∂P) := ⟨_, rfl⟩
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀, ε₀ = Real.sqrt (∫ ω, (x ω - ψ₀ ω) ^ 2 ∂P) := ⟨_, rfl⟩
  rw [← hσ]
  rw [← hε₀] at hε
  have hε₀0 : 0 ≤ ε₀ := hε₀ ▸ Real.sqrt_nonneg _
  have h1 : σ ≤ lam + ε₀ := by
    have := qidirB_sqrt_le_add hx hψ₀
    rwa [← hσ, hn0, ← hε₀] at this
  have h2 : lam ≤ σ + ε₀ := by
    have := qidirB_sqrt_le_add hψ₀ hx
    have e1 : (∫ ω, (ψ₀ ω - x ω) ^ 2 ∂P) = ∫ ω, (x ω - ψ₀ ω) ^ 2 ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by ring)
    rwa [e1, hn0, ← hσ, ← hε₀] at this
  have hσpos : lam / 2 ≤ σ := by linarith
  refine ⟨hσpos, ?_⟩
  have hσ0 : 0 < σ := by linarith
  have hI : |∫ ω, ψ ω * (x ω - ψ₀ ω) ∂P| ≤ K * ε := by
    have := qidir_abs_integral_mul_le (f := ψ) (g := fun ω ↦ x ω - ψ₀ ω) hψ (hx.sub hψ₀)
    rw [← hε₀] at this
    refine this.trans (mul_le_mul hK hε hε₀0 ?_)
    exact (Real.sqrt_nonneg _).trans hK
  have hsplit : (∫ ω, ψ ω * x ω ∂P) = m + ∫ ω, ψ ω * (x ω - ψ₀ ω) ∂P := by
    have i1 : Integrable (fun ω ↦ ψ ω * ψ₀ ω) P := hψ.integrable_mul hψ₀
    have i2 : Integrable (fun ω ↦ ψ ω * (x ω - ψ₀ ω)) P := hψ.integrable_mul (hx.sub hψ₀)
    rw [← hm, ← integral_add i1 i2]
    exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  have hmul : (∫ ω, ψ ω * (σ⁻¹ * x ω) ∂P) = σ⁻¹ * ∫ ω, ψ ω * x ω ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  rw [hmul, hsplit]
  obtain ⟨I, hIdef⟩ : ∃ I, I = ∫ ω, ψ ω * (x ω - ψ₀ ω) ∂P := ⟨_, rfl⟩
  rw [← hIdef] at hI ⊢
  have e : σ⁻¹ * (m + I) - m / lam = σ⁻¹ * I + m * (lam - σ) / (σ * lam) := by
    field_simp
    ring
  rw [e]
  have hK0 : 0 ≤ K := (Real.sqrt_nonneg _).trans hK
  have hε0 : 0 ≤ ε := hε₀0.trans hε
  have hinv : σ⁻¹ ≤ 2 / lam := by
    rw [inv_eq_one_div, div_le_div_iff₀ hσ0 hlam]
    linarith
  have t1 : |σ⁻¹ * I| ≤ 2 / lam * (K * ε) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hσ0)]
    exact mul_le_mul hinv hI (abs_nonneg _) (by positivity)
  have t2 : |m * (lam - σ) / (σ * lam)| ≤ 2 * ε := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hσ0 hlam), div_le_iff₀ (mul_pos hσ0 hlam)]
    have h3 : |lam - σ| ≤ ε := abs_le.2 ⟨by linarith, by linarith⟩
    calc |m| * |lam - σ| ≤ lam ^ 2 * ε := mul_le_mul hmb h3 (abs_nonneg _) (by positivity)
      _ ≤ 2 * ε * (σ * lam) := by nlinarith [mul_nonneg hε0 hlam.le, mul_nonneg hε0 (mul_nonneg hlam.le hlam.le)]
  calc _ ≤ |σ⁻¹ * I| + |m * (lam - σ) / (σ * lam)| := abs_add_le _ _
    _ ≤ 2 / lam * (K * ε) + 2 * ε := add_le_add t1 t2
    _ = (2 * K / lam + 2) * ε := by ring

omit [NeZero d] in
private theorem qidirB_abs_strain_le [NeZero d] (cG : ℝ) (hd : 2 ≤ d) (a b : Fin d) :
    |qidirB_strain d cG a b| ≤ qidirB_lambdaG d cG := by
  have hl : 0 ≤ qidirB_lambdaG d cG := Real.sqrt_nonneg _
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  simp only [qidirB_strain, Matrix.diagonal_apply]
  by_cases hab : a = b
  · simp only [hab, ite_true]
    by_cases hb : b = 0
    · simp [hb, abs_of_nonneg hl]
    · simp only [hb, ite_false]
      rw [abs_mul, abs_of_nonneg hl, abs_neg, abs_of_pos (by positivity)]
      refine mul_le_of_le_one_right hl ?_
      exact (div_le_one (by linarith)).2 hd1
  · simp [hab, hl]

/-- **The choice of `r_*`** (`08-separation.tex:46`). For `c_G > 0` there are a natural number `r_*`
and `C`, depending only on `d` and `c_G`, such that for every shell model of strength `c_G` and
every `r₀ ≥ r_*`: `√d ≤ 4·3^{r₀}` (so that `X_{r₀}` is independent of `g_0(x)` for `x ∉ □_{r₀+2}`),
`‖X_{r₀}‖ ≥ λ_G/2`, and `E[Ψ(0)_{ab} X_{r₀}]/‖X_{r₀}‖` is within `C 3^{-d r₀/2}` of `(D_str)_{ab}`. -/
theorem qidirB_exists_rstar (d : ℕ) [NeZero d] (cG : ℝ) (hcG : 0 < cG) :
    ∃ (rstar : ℕ) (C : ℝ), 0 < C ∧ ∀ (Mg : ABKModel d) (γ : ℝ), IsShellModel Mg γ cG →
      IsRotationInvariant Mg → ∀ r₀ : ℤ, (rstar : ℤ) ≤ r₀ →
      Real.sqrt d ≤ 4 * (3 : ℝ) ^ r₀ ∧ qidirB_lambdaG d cG / 2 ≤ qidirB_norm Mg r₀ ∧
      ∀ a b : Fin d, |(∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω 0) a b *
          ((qidirB_norm Mg r₀)⁻¹ * qidirB_X r₀ (ω 0)) ∂Mg.P.toMeasure) - qidirB_strain d cG a b| ≤
        C * (3 : ℝ) ^ (-((d : ℝ) * r₀ / 2)) := by
  obtain ⟨C₁, hC₁, hst⟩ := qidirB_stationary_bounds d
  have hlam : 0 < qidirB_lambdaG d cG := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    exact Real.sqrt_pos.2 (by positivity)
  set lam := qidirB_lambdaG d cG with hlamdef
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  set q : ℝ := (3 : ℝ) ^ (-((d : ℝ) / 2)) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsC : 0 < Real.sqrt C₁ := Real.sqrt_pos.2 hC₁
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (show 0 < lam / (2 * Real.sqrt C₁) by positivity) hq1
  refine ⟨n₁ + d, (2 * Real.sqrt C₁ / lam + 2) * Real.sqrt C₁, by positivity,
    fun Mg γ hM hI r₀ hr ↦ ?_⟩
  have hd : 2 ≤ d := Mg.shellPrefix.dimension
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r₀ = n := Int.eq_ofNat_of_zero_le (by omega)
  have hn : n₁ + d ≤ n := by exact_mod_cast hr
  have hcast : ((n : ℤ) : ℝ) = n := Int.cast_natCast n
  -- `√d ≤ 4·3^n`
  have h3n : (d : ℝ) ≤ (3 : ℝ) ^ n := by
    have : d < 3 ^ d := Nat.lt_pow_self (by norm_num)
    have h2 : (3 : ℝ) ^ d ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (d : ℝ) < 3 ^ d := by exact_mod_cast this
    linarith
  have h1 : Real.sqrt d ≤ 4 * (3 : ℝ) ^ (n : ℤ) := by
    rw [zpow_natCast]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [h3n, (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ n), one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := n)]
  -- the size of `3^{-d r₀/2}`
  set t : ℝ := (3 : ℝ) ^ (-((d : ℝ) * ((n : ℤ) : ℝ) / 2)) with ht
  have ht0 : 0 < t := by positivity
  have htq : t = q ^ n := by
    rw [ht, hq, hcast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hε2 : Real.sqrt C₁ * t ≤ lam / 2 := by
    have : q ^ n ≤ q ^ n₁ := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have h4 : t < lam / (2 * Real.sqrt C₁) := by rw [htq]; exact this.trans_lt hn₁
    rw [lt_div_iff₀ (by positivity)] at h4
    nlinarith only [h4]
  set P := Mg.P.toMeasure with hP
  have hψ0 := (hst Mg γ cG hM).1 0 0
  have hE := (hst Mg γ cG hM).2 (n : ℤ)
  have hx : MemLp (fun ω : ℤ → ShellField d ↦ qidirB_X (n : ℤ) (ω 0)) 2 P :=
    MemLp.ae_eq (.of_forall fun ω ↦ by simp) (hE.1.add hψ0.1)
  have hstr0 := qidirB_strain_identity Mg hcG hM hI 0 0
  have hD00 : qidirB_strain d cG 0 0 = lam := by
    simp [qidirB_strain]
    rfl
  have hn0 : Real.sqrt (∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω 0) 0 0 ^ 2 ∂P) = lam := by
    rw [← Real.sqrt_sq hlam.le]
    congr 1
    rw [hD00] at hstr0
    simp_rw [pow_two]
    rw [hstr0]
  have hε : Real.sqrt (∫ ω : ℤ → ShellField d,
      (qidirB_X (n : ℤ) (ω 0) - oneShellStationary 0 (ω 0) 0 0) ^ 2 ∂P) ≤ Real.sqrt C₁ * t := by
    refine (Real.sqrt_le_sqrt hE.2).trans_eq ?_
    rw [Real.sqrt_mul hC₁.le, qidirB_sqrt_inv_pow]
  have hσ : qidirB_norm Mg (n : ℤ) = Real.sqrt (∫ ω : ℤ → ShellField d, qidirB_X (n : ℤ) (ω 0) ^ 2 ∂P) := by
    have hmp : MeasurePreserving (fun ω : ℤ → ShellField d ↦ ω 0) P
        (ShellField.zeroShellLaw Mg.P).toMeasure := ⟨measurable_pi_apply 0, rfl⟩
    have hU := cube_isDomain (0 : Vec d) (n : ℤ)
    have h0U : (0 : Vec d) ∈ cube (0 : Vec d) (n : ℤ) := by
      rw [mem_cube_iff_norm_sub_lt, sub_zero, norm_zero]
      positivity
    have hm : Measurable fun j : ShellField d ↦ qidirB_X (d := d) (n : ℤ) j ^ 2 :=
      (measurable_oneShellMatrix hU h0U 0 0).pow_const 2
    rw [qidirB_norm]
    congr 1
    rw [← hmp.map_eq, integral_map hmp.aemeasurable hm.aestronglyMeasurable]
  have key : ∀ a b : Fin d, qidirB_lambdaG d cG / 2 ≤ qidirB_norm Mg (n : ℤ) ∧
      |(∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω 0) a b *
          ((qidirB_norm Mg (n : ℤ))⁻¹ * qidirB_X (n : ℤ) (ω 0)) ∂P) - qidirB_strain d cG a b| ≤
        (2 * Real.sqrt C₁ / lam + 2) * Real.sqrt C₁ * t := fun a b ↦ by
    have hab := qidirB_close (P := P)
      (ψ := fun ω : ℤ → ShellField d ↦ oneShellStationary 0 (ω 0) a b)
      (ψ₀ := fun ω : ℤ → ShellField d ↦ oneShellStationary 0 (ω 0) 0 0)
      (x := fun ω : ℤ → ShellField d ↦ qidirB_X (n : ℤ) (ω 0)) ((hst Mg γ cG hM).1 a b).1 hψ0.1 hx
      (K := Real.sqrt C₁) (ε := Real.sqrt C₁ * t) (lam := lam)
      (m := lam * qidirB_strain d cG a b) hlam (Real.sqrt_le_sqrt ((hst Mg γ cG hM).1 a b).2)
      hε hε2 hn0 (qidirB_strain_identity Mg hcG hM hI a b)
      (by
        rw [abs_mul, abs_of_pos hlam, sq]
        exact mul_le_mul_of_nonneg_left (qidirB_abs_strain_le cG hd a b) hlam.le)
    have h2 := hab.2
    rw [mul_div_cancel_left₀ _ hlam.ne'] at h2
    rw [hσ]
    exact ⟨hab.1, h2.trans_eq (by ring)⟩
  exact ⟨h1, (key 0 0).1, fun a b ↦ (key a b).2⟩

end QuenchedIntermittency.Separation
