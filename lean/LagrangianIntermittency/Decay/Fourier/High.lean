module

public import LagrangianIntermittency.Decay.Fourier.Plancherel
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
import LagrangianIntermittency.Decay.Semigroup.Times

/-!
# High frequencies (Proposition 4.8, Step 3)

`sections/12-decay.tex:35-38`: `e.decay.high`, from `μ² ŵ = −∫ e^{−iμt} ∂_t²(χu)`, with
`ρ(r) = τ⁻¹ ρ₀(r / τ)`, `τ = τ_{n−L}`, and `χ(t) = χ₀(t / t_*)`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity DivergenceFormProcess.Form
open scoped ENNReal NNReal Topology

namespace LagrangianIntermittency.Decay

open LagrangianIntermittency.Process

variable {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)

section Plancherel

variable (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) {U V : Set (Vec d)}
  {ρ χ₀ : ℝ → ℝ} {g : Vec d → ℝ} {C T : ℝ}

/-- **`e.decay.high` for a general scale `τ ≤ t_*`** (12:36): the frequencies `|μ| > Λ` carry at most
`C t_* |V| / (Λ τ)⁴`, since `μ² ŵ = −(∂_t²(χu))^`. -/
private theorem lldec1b_high_freq {ρ₀ : ℝ → ℝ} (hρs : ContDiff ℝ (⊤ : ℕ∞) ρ₀)
    (hρ₀ : tsupport ρ₀ ⊆ Set.Ioo 0 1) (hρnn : ∀ s, 0 ≤ ρ₀ s) (hρ1 : ∫ s, ρ₀ s = 1)
    (hs : ContDiff ℝ (⊤ : ℕ∞) χ₀) (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8))
    (h1 : ∀ t, |χ₀ t| ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (hd : 2 ≤ d) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
      (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) (U V : Set (Vec d))
      (g : Vec d → ℝ), IsOpen U → volume V ≠ ⊤ → Measurable g → (∀ y, ‖g y‖ ≤ 2) →
      ∀ τ T Λ : ℝ, 0 < τ → τ ≤ T → 0 < Λ →
        ∫ μ in {μ : ℝ | Λ < |μ|}, ∫ x in V, ‖lldec1b_wHat hd hγ ν m ω U
            (fun r ↦ τ⁻¹ * ρ₀ (r / τ)) g (fun t ↦ χ₀ (t / T)) μ x‖ ^ 2 ≤
          K * T * volume.real V / (Λ * τ) ^ 4 := by
  have hρ₀c : HasCompactSupport ρ₀ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (hρ₀.trans Set.Ioo_subset_Icc_self)
  have hχ₀c : HasCompactSupport χ₀ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h0
  have hρd : ContDiff ℝ (⊤ : ℕ∞) (deriv ρ₀) := (contDiff_infty_iff_deriv.1 hρs).2
  have hχd : ContDiff ℝ (⊤ : ℕ∞) (deriv χ₀) := (contDiff_infty_iff_deriv.1 hs).2
  obtain ⟨K₁, hK₁⟩ := hχ₀c.deriv.exists_bound_of_continuous hχd.continuous
  obtain ⟨K₂, hK₂⟩ := hχ₀c.deriv.deriv.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.1 hχd).2.continuous
  have hK₁0 : 0 ≤ K₁ := (norm_nonneg _).trans (hK₁ 0)
  have hK₂0 : 0 ≤ K₂ := (norm_nonneg _).trans (hK₂ 0)
  set A₁ := ∫ s, ‖deriv ρ₀ s‖ with hA₁
  set A₂ := ∫ s, ‖deriv (deriv ρ₀) s‖ with hA₂
  have hA₁0 : 0 ≤ A₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hA₂0 : 0 ≤ A₂ := integral_nonneg fun _ ↦ norm_nonneg _
  set B : ℝ := 2 * (K₂ + 2 * K₁ * A₁ + A₂) + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨2 * Real.pi * B ^ 2, by positivity,
    fun hd γ hγ ν m ω U V g hU hV hg hg2 τ T Λ hτ hτT hΛ ↦ ?_⟩
  have hT : 0 < T := hτ.trans_le hτT
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hV
  obtain ⟨hρ, hρc, -, hρnn', hρ1'⟩ := lldec1b_mollifier hρs hρ₀ hρnn hρ1 hτ
  obtain ⟨hχ, hχc, hχ0⟩ := lldec1b_cutoff hs h0 hT
  set ρ : ℝ → ℝ := fun r ↦ τ⁻¹ * ρ₀ (r / τ) with hρdef
  set χ : ℝ → ℝ := fun t ↦ χ₀ (t / T) with hχdef
  have hρ' : ContDiff ℝ (⊤ : ℕ∞) (deriv ρ) := (contDiff_infty_iff_deriv.1 hρ).2
  have hρ'' : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv ρ)) := (contDiff_infty_iff_deriv.1 hρ').2
  have hχ' : ContDiff ℝ (⊤ : ℕ∞) (deriv χ) := (contDiff_infty_iff_deriv.1 hχ).2
  have hχ'' : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv χ)) := (contDiff_infty_iff_deriv.1 hχ').2
  -- the derivatives of the weights
  have eρ (r : ℝ) : deriv ρ r = (τ ^ 2)⁻¹ * deriv ρ₀ (r / τ) := by
    have h : HasDerivAt ρ (τ⁻¹ * (deriv ρ₀ (r / τ) * (1 / τ))) r :=
      (((hρs.differentiable (by simp)) (r / τ)).hasDerivAt.comp r
        ((hasDerivAt_id r).div_const τ)).const_mul τ⁻¹
    rw [h.deriv]
    field_simp
  have eρ' (r : ℝ) : deriv (deriv ρ) r = (τ ^ 3)⁻¹ * deriv (deriv ρ₀) (r / τ) := by
    have h : HasDerivAt (deriv ρ) ((τ ^ 2)⁻¹ * (deriv (deriv ρ₀) (r / τ) * (1 / τ))) r := by
      rw [funext eρ]
      exact (((hρd.differentiable (by simp)) (r / τ)).hasDerivAt.comp r
        ((hasDerivAt_id r).div_const τ)).const_mul _
    rw [h.deriv]
    field_simp
  have eχ (t : ℝ) : deriv χ t = T⁻¹ * deriv χ₀ (t / T) := by
    rw [hχdef]
    simp only [div_eq_inv_mul]
    exact deriv_comp_mul_left T⁻¹ χ₀ t
  have eχ' (t : ℝ) : deriv (deriv χ) t = (T ^ 2)⁻¹ * deriv (deriv χ₀) (t / T) := by
    have h : HasDerivAt (deriv χ) (T⁻¹ * (deriv (deriv χ₀) (t / T) * (1 / T))) t := by
      rw [funext eχ]
      exact (((hχd.differentiable (by simp)) (t / T)).hasDerivAt.comp t
        ((hasDerivAt_id t).div_const T)).const_mul _
    rw [h.deriv]
    field_simp
  have nρ : ∫ s, ‖deriv ρ s‖ = A₁ / τ := by
    simp only [eρ, norm_mul, norm_inv, norm_pow, Real.norm_of_nonneg hτ.le]
    rw [integral_const_mul, Measure.integral_comp_div (fun s ↦ ‖deriv ρ₀ s‖) τ, abs_of_pos hτ,
      smul_eq_mul, ← hA₁]
    field_simp
  have nρ' : ∫ s, ‖deriv (deriv ρ) s‖ = A₂ / τ ^ 2 := by
    simp only [eρ', norm_mul, norm_inv, norm_pow, Real.norm_of_nonneg hτ.le]
    rw [integral_const_mul, Measure.integral_comp_div (fun s ↦ ‖deriv (deriv ρ₀) s‖) τ,
      abs_of_pos hτ, smul_eq_mul, ← hA₂]
    field_simp
  set u : (ℝ → ℝ) → ℝ → Vec d → ℝ := fun η t x ↦ lldec1a_avg hd hγ ν m ω U η g t x with hu
  have hum {η : ℝ → ℝ} (hη : Continuous η) : Measurable fun p : ℝ × Vec d ↦ u η p.1 p.2 :=
    lldec1a_measurable_avg hd hγ ν m ω hη.measurable hU hg
  -- `k = ∂_t²(χu)`
  set k : ℝ → Vec d → ℝ := fun t x ↦ deriv (deriv χ) t * u ρ t x -
    2 * (deriv χ t * u (deriv ρ) t x) + χ t * u (deriv (deriv ρ)) t x with hk
  have hhs (x : Vec d) : ContDiff ℝ (⊤ : ℕ∞) fun t ↦ χ t * u ρ t x :=
    hχ.mul (lldec1a_contDiff_avg hd hγ ν m ω hρ hρc hU hg hg2 x)
  have hder1 (x : Vec d) : deriv (fun t ↦ χ t * u ρ t x) =
      fun t ↦ deriv χ t * u ρ t x - χ t * u (deriv ρ) t x := by
    funext t
    have h : HasDerivAt (fun t ↦ χ t * u ρ t x)
        (deriv χ t * u ρ t x + χ t * -u (deriv ρ) t x) t :=
      ((hχ.differentiable (by simp)) t).hasDerivAt.mul
        (lldec1a_hasDerivAt_avg hd hγ ν m ω (hρ.of_le (by exact_mod_cast le_top)) hρc hU hg hg2 t x)
    rw [h.deriv]
    ring
  have hder2 (x : Vec d) : deriv (deriv fun t ↦ χ t * u ρ t x) = fun t ↦ k t x := by
    funext t
    have h : HasDerivAt (fun t ↦ deriv χ t * u ρ t x - χ t * u (deriv ρ) t x)
        (deriv (deriv χ) t * u ρ t x + deriv χ t * -u (deriv ρ) t x -
          (deriv χ t * u (deriv ρ) t x + χ t * -u (deriv (deriv ρ)) t x)) t :=
      (((hχ'.differentiable (by simp)) t).hasDerivAt.mul
        (lldec1a_hasDerivAt_avg hd hγ ν m ω (hρ.of_le (by exact_mod_cast le_top)) hρc hU hg hg2
          t x)).sub
        (((hχ.differentiable (by simp)) t).hasDerivAt.mul
          (lldec1a_hasDerivAt_avg hd hγ ν m ω (hρ'.of_le (by exact_mod_cast le_top)) hρc.deriv hU
            hg hg2 t x))
    rw [hder1 x, h.deriv, hk]
    ring
  have hkb (x : Vec d) : ∫ t, k t x ^ 2 ≤ (B / τ ^ 2) ^ 2 * T := by
    refine lldec1b_integral_sq_le hT (fun t ht ↦ ?_) fun t ↦ ?_
    · have h : χ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ ht (hχ0 h)
      have h' : deriv χ =ᶠ[𝓝 t] 0 := by simpa using h.deriv
      have h'' : deriv (deriv χ) =ᶠ[𝓝 t] 0 := by simpa using h'.deriv
      simp [hk, h.eq_of_nhds, h'.eq_of_nhds, h''.eq_of_nhds]
    · have b0 : |u ρ t x| ≤ 2 := lldec1b_abs_avg_le hd hγ ν m ω hρnn' hρ1' hg2 t x
      have b1 : |u (deriv ρ) t x| ≤ 2 * (A₁ / τ) := nρ ▸ lldec1a_norm_avg_le hd hγ ν m ω
        (hρ'.continuous.integrable_of_hasCompactSupport hρc.deriv) hg2 t x
      have b2 : |u (deriv (deriv ρ)) t x| ≤ 2 * (A₂ / τ ^ 2) := nρ' ▸ lldec1a_norm_avg_le hd hγ ν m
        ω (hρ''.continuous.integrable_of_hasCompactSupport hρc.deriv.deriv) hg2 t x
      have c1 : |deriv χ t| ≤ K₁ / τ := by
        rw [eχ, abs_mul, abs_of_pos (inv_pos.2 hT), inv_mul_eq_div]
        exact div_le_div₀ hK₁0 (hK₁ _) hτ hτT
      have c2 : |deriv (deriv χ) t| ≤ K₂ / τ ^ 2 := by
        rw [eχ', abs_mul, abs_of_pos (inv_pos.2 (pow_pos hT 2)), inv_mul_eq_div]
        exact div_le_div₀ hK₂0 (hK₂ _) (pow_pos hτ 2) (pow_le_pow_left₀ hτ.le hτT 2)
      have t1 : |deriv (deriv χ) t * u ρ t x| ≤ K₂ / τ ^ 2 * 2 := by
        rw [abs_mul]; exact mul_le_mul c2 b0 (abs_nonneg _) (by positivity)
      have t2 : |deriv χ t * u (deriv ρ) t x| ≤ K₁ / τ * (2 * (A₁ / τ)) := by
        rw [abs_mul]; exact mul_le_mul c1 b1 (abs_nonneg _) (by positivity)
      have t3 : |χ t * u (deriv (deriv ρ)) t x| ≤ 1 * (2 * (A₂ / τ ^ 2)) := by
        rw [abs_mul]; exact mul_le_mul (h1 _) b2 (abs_nonneg _) zero_le_one
      calc |k t x| ≤ |deriv (deriv χ) t * u ρ t x| + |2 * (deriv χ t * u (deriv ρ) t x)| +
            |χ t * u (deriv (deriv ρ)) t x| :=
            (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ ≤ K₂ / τ ^ 2 * 2 + 2 * (K₁ / τ * (2 * (A₁ / τ))) + 1 * (2 * (A₂ / τ ^ 2)) := by
            rw [abs_mul 2, abs_two]
            exact add_le_add (add_le_add t1 (mul_le_mul_of_nonneg_left t2 zero_le_two)) t3
        _ = (2 * (K₂ + 2 * K₁ * A₁ + A₂)) / τ ^ 2 := by ring
        _ ≤ B / τ ^ 2 := div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (pow_nonneg hτ.le 2)
  obtain ⟨hki, hke⟩ := lldec1b_plancherel_prod (volume.restrict V) (h := k)
    ((((hχ''.continuous.measurable.comp measurable_fst).mul (hum hρ.continuous)).sub
      (((hχ'.continuous.measurable.comp measurable_fst).mul (hum hρ'.continuous)).const_mul 2)).add
      ((hχ.continuous.measurable.comp measurable_fst).mul (hum hρ''.continuous)))
    (fun x ↦ hder2 x ▸ (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 (hhs x)).2).2)
    (fun x ↦ hder2 x ▸ (hχc.mul_right (f' := fun t ↦ u ρ t x)).deriv.deriv) hkb
  have hwk (μ : ℝ) (x : Vec d) : ‖lldec1b_hat (fun t ↦ k t x) μ‖ ^ 2 =
      μ ^ 4 * ‖lldec1b_wHat hd hγ ν m ω U ρ g χ μ x‖ ^ 2 := by
    have hc : HasCompactSupport fun t ↦ χ t * u ρ t x := hχc.mul_right
    rw [← hder2 x, lldec1b_hat_deriv (((contDiff_infty_iff_deriv.1 (hhs x)).2).of_le
        (by exact_mod_cast le_top)) hc.deriv,
      lldec1b_hat_deriv ((hhs x).of_le (by exact_mod_cast le_top)) hc]
    change _ = μ ^ 4 * ‖lldec1b_hat (fun t ↦ χ t * u ρ t x) μ‖ ^ 2
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, one_mul, Real.norm_eq_abs]
    rw [← mul_assoc, mul_pow, ← pow_two |μ|, sq_abs]
    ring
  have hw := (lldec1b_plancherel hd hγ ν m ω hU hg hg2 hρ hρc hρnn' hρ1' hs h0 h1 hT hV).1
  have hK : ∫ μ, ∫ x in V, ‖lldec1b_hat (fun t ↦ k t x) μ‖ ^ 2 ≤
      2 * Real.pi * ((B / τ ^ 2) ^ 2 * T * volume.real V) := by
    refine hke.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
      (norm_setIntegral_le_of_norm_le_const (C := (B / τ ^ 2) ^ 2 * T) hV.lt_top fun x _ ↦ ?_))
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hkb x
  have hmono : Λ ^ 4 * ∫ μ in {μ : ℝ | Λ < |μ|}, ∫ x in V,
      ‖lldec1b_wHat hd hγ ν m ω U ρ g χ μ x‖ ^ 2 ≤
      ∫ μ, ∫ x in V, ‖lldec1b_hat (fun t ↦ k t x) μ‖ ^ 2 := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on (hw.const_mul _).integrableOn hki.integral_prod_left.integrableOn
      (measurableSet_lt measurable_const (by fun_prop)) fun μ hμ ↦ ?_).trans
      (setIntegral_le_integral hki.integral_prod_left
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
    simp only [hwk]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
    refine (pow_le_pow_left₀ hΛ.le (le_of_lt hμ) 4).trans_eq ?_
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right (hmono.trans hK) (pow_nonneg hτ.le 4)).trans_eq (by field_simp))

end Plancherel

/-- **`e.decay.high`** (12:36-38): with `ρ(r) = τ_{n−L}⁻¹ ρ₀(r / τ_{n−L})`, `χ(t) = χ₀(t / t_*)`,
`τ_{n−L} ≤ t_*` and `δ > 0`,
`t_*⁻¹ ∫_{|μ| > δ/τ_{n−2L}} ‖ŵ(μ)‖² dμ ≤ C δ⁻⁴ 3^{−7L} |U|`. -/
theorem lldec1b_high (d : ℕ) (cstar : ℝ) (hc : 0 < cstar) (ρ₀ χ₀ : ℝ → ℝ)
    (hρs : ContDiff ℝ (⊤ : ℕ∞) ρ₀) (hρ₀ : tsupport ρ₀ ⊆ Set.Ioo 0 1) (hρnn : ∀ s, 0 ≤ ρ₀ s)
    (hρ1 : ∫ s, ρ₀ s = 1) (hs : ContDiff ℝ (⊤ : ℕ∞) χ₀)
    (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) (h1 : ∀ t, |χ₀ t| ≤ 1) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ (hd : 2 ≤ d) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d), IsShellModel M γ cstar →
      γ ≤ γ₀ → ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (ω : ℤ → ShellField d) (U : Set (Vec d))
        (g : Vec d → ℝ), IsOpen U → volume U ≠ ⊤ → Measurable g → (∀ y, ‖g y‖ ≤ 2) →
      ∀ (n : ℤ) (L : ℕ) (T δ : ℝ), diffusiveTime M (n - L) ≤ T → 0 < δ →
        T⁻¹ * ∫ μ in {μ : ℝ | δ / diffusiveTime M (n - 2 * L) < |μ|}, ∫ x in U,
            ‖lldec1b_wHat hd hγ ν m ω U (fun r ↦ (diffusiveTime M (n - L))⁻¹ *
              ρ₀ (r / diffusiveTime M (n - L))) g (fun t ↦ χ₀ (t / T)) μ x‖ ^ 2 ≤
          C * (δ ^ 4)⁻¹ * (3 : ℝ) ^ (-(7 * (L : ℤ))) * volume.real U := by
  obtain ⟨K, hK, hhigh⟩ := lldec1b_high_freq (d := d) hρs hρ₀ hρnn hρ1 hs h0 h1
  obtain ⟨_, γ₀, -, hγ₀, hγ₀', htimes⟩ := lldec1a_times d cstar hc
  refine ⟨16 * K, γ₀, by positivity, hγ₀, hγ₀',
    fun hd γ hγ M hM hle ν m ω U g hU hV hg hg2 n L T δ hτT hδ ↦ ?_⟩
  have hpos (k : ℤ) : 0 < diffusiveTime M k :=
    div_pos (zpow_pos (by norm_num) _) (Annealed.sigmaBar M k).2
  set τ := diffusiveTime M (n - L) with hτdef
  set τ' := diffusiveTime M (n - 2 * L) with hτ'def
  have hτ : 0 < τ := hpos _
  have hτ' : 0 < τ' := hpos _
  have hT : 0 < T := hτ.trans_le hτT
  -- `τ_{n−L} / τ_{n−2L} ≥ 3^{7L/4} / 2`
  have hratio : 1 / 2 * (3 : ℝ) ^ ((7 : ℝ) * L / 4) ≤ τ / τ' := by
    have h := (htimes γ M hM hle (n - 2 * L) (n - L) (by omega)).2.1.1
    have e : (((n - L : ℤ)) : ℝ) - ((n - 2 * L : ℤ) : ℝ) = L := by
      push_cast
      ring
    rwa [e] at h
  have h4 : (3 : ℝ) ^ (7 * (L : ℤ)) / 16 ≤ (τ / τ') ^ 4 := by
    have e : (1 / 2 * (3 : ℝ) ^ ((7 : ℝ) * L / 4)) ^ 4 = (3 : ℝ) ^ (7 * (L : ℤ)) / 16 := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_intCast]
      push_cast
      ring_nf
    rw [← e]
    exact pow_le_pow_left₀ (by positivity) hratio 4
  have h := hhigh hd γ hγ ν m ω U U g hU hV hg hg2 τ T (δ / τ') hτ hτT (div_pos hδ hτ')
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hT.le)).trans ?_
  have e1 : T⁻¹ * (K * T * volume.real U / (δ / τ' * τ) ^ 4) =
      K * volume.real U * (δ ^ 4)⁻¹ * ((τ / τ') ^ 4)⁻¹ := by
    field_simp
  have e2 : 16 * K * (δ ^ 4)⁻¹ * (3 : ℝ) ^ (-(7 * (L : ℤ))) * volume.real U =
      K * volume.real U * (δ ^ 4)⁻¹ * ((3 : ℝ) ^ (7 * (L : ℤ)) / 16)⁻¹ := by
    rw [zpow_neg]
    field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (div_pos (zpow_pos (by norm_num) _) (by norm_num)) h4)
    (mul_nonneg (mul_nonneg hK.le measureReal_nonneg) (inv_nonneg.2 (pow_nonneg hδ.le 4)))

end LagrangianIntermittency.Decay
