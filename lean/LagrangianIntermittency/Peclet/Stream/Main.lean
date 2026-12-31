module

public import LagrangianIntermittency.Peclet.Stream.Defs
import LagrangianIntermittency.Peclet.Stream.Shells
import LagrangianIntermittency.Peclet.Stream.Sum
import LagrangianIntermittency.Peclet.Stream.Minkowski
import AnomalousScaling.SecondOrder.Slopes.Conditional

/-!
# Hölder moments of the rescaled stream, Lemma 5.2 (`05:21-37`)

For every law as in AZ Definition 1.4 (`IsShellModel`), every `ν`, every cutoff `m`, every centre `z`
and every integer scale `l` with `ϱ_l ≥ 1` (the paper takes the largest such `l`, `n_ν`),
`E[θ_z^q]^{1/q} ≤ C γ⁻¹ √q` for all `q ≥ 1`, with `C = C(d, c*)`.
-/

public section

open MeasureTheory Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.SecondOrder
open scoped ENNReal

namespace LagrangianIntermittency

/-- **Lemma 5.2** (`05:23-33`): `E[θ_z^q]^{1/q} ≤ C γ⁻¹ √q` for `q ≥ 1`, in lower-integral form,
with `θ_z = ν⁻¹ 3^{γ l/2} [k_m]_{C^{0,γ/2}(z + □_{l+1})}` and `ϱ_l ≥ 1`. -/
theorem listream_holder_moment (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar →
      ∀ (l m : ℤ) (z : Vec d), 1 ≤ molecularRatio M.nu γ cstar l → ∀ q : ℝ, 1 ≤ q →
        (∫⁻ ω, streamTheta M l m z ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * γ⁻¹ * Real.sqrt q) := by
  obtain ⟨Cs, hCs, hshell⟩ := listream_shell_moment_le d
  have hCs0 : 0 < Cs := zero_lt_one.trans_le hCs
  set κ := listreamKappa d with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  set c₀ : ℝ := 3 * (d : ℝ) ^ 2 * Real.sqrt d with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hsc : 0 < Real.sqrt cstar := Real.sqrt_pos.2 hcstar
  set C : ℝ := 2 * c₀ * Cs * (4 + 11 * κ) / Real.sqrt cstar with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C + 1, by positivity, ?_⟩
  intro M γ hM l m z hϱ q hq
  obtain rfl : M.gamma = γ := hM.1
  have : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  have hγ := M.shellPrefix.gamma_pos
  have hγ4 := M.shellPrefix.gamma_le_quarter
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  -- the molecular scale
  set a : ℝ := Real.sqrt (M.gamma / cstar) with ha_def
  have ha : M.nu⁻¹ * (3 : ℝ) ^ (M.gamma * l) ≤ a := by
    have hν := M.nu_pos
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (M.gamma * l) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : ((3 : ℝ) ^ (M.gamma * l)) ^ 2 = (3 : ℝ) ^ (2 * M.gamma * l) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
    have hϱ' : cstar * (3 : ℝ) ^ (2 * M.gamma * l) ≤ M.nu ^ 2 * M.gamma := by
      unfold molecularRatio at hϱ
      rw [le_div_iff₀ (by positivity), one_mul] at hϱ
      exact hϱ
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, inv_pow, h2, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hcstar]
    nlinarith
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  -- pathwise bound by the shells
  set F : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun r ω ↦ ENNReal.ofReal (c₀ * a *
      (3 : ℝ) ^ (-(M.gamma / 2) * (((m - r - l).natAbs : ℕ) : ℝ))) *
        shellSize M.gamma (m - r) (cube z (l + 1)) (ω (m - r)) with hF
  have hFm : ∀ r, Measurable (F r) := fun r ↦
    ((measurable_shellSize _ _ _).comp (measurable_pi_apply (m - r))).const_mul _
  have hθ : ∀ ω, streamTheta M l m z ω ≤ ∑' r, F r ω := fun ω ↦ by
    have := listream_theta_le M hγ4 ha m z ω
    simpa only [hF, hc₀, mul_assoc] using this
  have hmeas : Measurable fun ω ↦ ∑' r, F r ω := by
    simp_rw [ENNReal.tsum_eq_iSup_sum]
    exact .iSup fun s ↦ s.measurable_fun_sum fun r _ ↦ hFm r
  calc (∫⁻ ω, streamTheta M l m z ω ^ q ∂M.P.toMeasure) ^ (1 / q)
      ≤ (∫⁻ ω, (∑' r, F r ω) ^ q ∂M.P.toMeasure) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hθ ω) hq0.le)
          (by positivity)
    _ = eLpNorm (fun ω ↦ ∑' r, F r ω) (ENNReal.ofReal q) M.P.toMeasure :=
        (so_eLpNorm_ofReal hmeas.aemeasurable hq0).symm
    _ ≤ ∑' r, eLpNorm (F r) (ENNReal.ofReal q) M.P.toMeasure := listream_eLpNorm_tsum_le hq hFm
    _ ≤ ∑' r : ℕ, (fun j : ℕ ↦ ENNReal.ofReal (c₀ * a * (3 : ℝ) ^ (-(M.gamma / 2) * (j : ℝ))) *
          ENNReal.ofReal (Cs * (Real.sqrt q + κ * Real.sqrt (1 + j)))) (m - l - r).natAbs := by
        refine ENNReal.tsum_le_tsum fun r ↦ ?_
        have h1 : eLpNorm (F r) (ENNReal.ofReal q) M.P.toMeasure = ENNReal.ofReal (c₀ * a *
            (3 : ℝ) ^ (-(M.gamma / 2) * (((m - r - l).natAbs : ℕ) : ℝ))) *
            eLpNorm (fun ω : ℤ → ShellField d ↦ shellSize M.gamma (m - r) (cube z (l + 1))
              (ω (m - r))) (ENNReal.ofReal q) M.P.toMeasure :=
          listream_eLpNorm_const_mul hq0 _ ((measurable_shellSize _ _ _).comp
            (measurable_pi_apply (m - r)))
        have e : (m - r - l).natAbs = (m - l - r).natAbs := by congr 1; ring
        have h2 := hshell M l (m - r) z q hq
        rw [e] at h2
        rw [h1, e]
        exact mul_le_mul_right h2 _
    _ ≤ 2 * ∑' j : ℕ, ENNReal.ofReal (c₀ * a * (3 : ℝ) ^ (-(M.gamma / 2) * (j : ℝ))) *
          ENNReal.ofReal (Cs * (Real.sqrt q + κ * Real.sqrt (1 + j))) :=
        listream_tsum_natAbs_le (m - l) fun j : ℕ ↦
          ENNReal.ofReal (c₀ * a * (3 : ℝ) ^ (-(M.gamma / 2) * (j : ℝ))) *
            ENNReal.ofReal (Cs * (Real.sqrt q + κ * Real.sqrt (1 + j)))
    _ ≤ 2 * ENNReal.ofReal (c₀ * a * Cs * (4 * Real.sqrt q / M.gamma +
          11 * κ / (M.gamma * Real.sqrt M.gamma))) :=
        mul_le_mul_right (listream_series_le hγ hγ4 hq (mul_nonneg hc₀0 ha0) hCs0.le hκ0) _
    _ ≤ ENNReal.ofReal ((C + 1) * M.gamma⁻¹ * Real.sqrt q) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        set t := Real.sqrt q with ht
        set s := Real.sqrt M.gamma with hs
        set r := Real.sqrt cstar with hr
        have ht1 : 1 ≤ t := Real.one_le_sqrt.2 hq
        have hs0 : 0 < s := Real.sqrt_pos.2 hγ
        have hss : s * s = M.gamma := Real.mul_self_sqrt hγ.le
        have hs1 : s ≤ 1 := by
          rw [hs]; exact Real.sqrt_le_one.2 (by linarith)
        have har : a = s / r := by rw [ha_def, Real.sqrt_div hγ.le]
        have hγs : M.gamma ≤ s := by nlinarith
        have h1 : a * (4 * t / M.gamma) ≤ 4 * t / (M.gamma * r) := by
          rw [har, show s / r * (4 * t / M.gamma) = 4 * t / (s * r) by
            rw [← hss]; field_simp]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hγs hsc.le)
        have h2 : a * (11 * κ / (M.gamma * s)) ≤ 11 * κ * t / (M.gamma * r) := by
          rw [har, show s / r * (11 * κ / (M.gamma * s)) = 11 * κ / (M.gamma * r) by
            field_simp]
          exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hκ0 (sub_nonneg.2 ht1)])
            (by positivity)
        have h3 : c₀ * a * Cs * (4 * t / M.gamma + 11 * κ / (M.gamma * s)) =
            c₀ * Cs * (a * (4 * t / M.gamma) + a * (11 * κ / (M.gamma * s))) := by ring
        have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg hc₀0 hCs0.le)
        have h5 : c₀ * Cs * (4 * t / (M.gamma * r) + 11 * κ * t / (M.gamma * r)) =
            C * M.gamma⁻¹ * t / 2 := by
          rw [hC]; field_simp
        have h6 : 0 ≤ M.gamma⁻¹ * t := by positivity
        rw [h3]
        nlinarith [h4, h5, h6]

end LagrangianIntermittency
