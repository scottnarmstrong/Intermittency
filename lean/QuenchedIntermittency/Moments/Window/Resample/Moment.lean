module

public import QuenchedIntermittency.Moments.Window.Resample.Gauss
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import QuenchedIntermittency.Moments.Window.Resample.Ineq
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.FirstOrder.Moments.Response

/-!
# Proposition 5.4(b), Step 2: `‖Z‖_{L^q} ≤ C`

`sections/03-moments.tex:100`: for the variables `Z` of *The intermittent field*, Lemma 11.2(a), with at most `N + 1`
cubes in a convex open set of diameter at most `C₀ 3^i`, `‖ℰ_Z‖_{L^r} ≤ C √(rγ)` (AZ Lemma 5.2(b) on each cube, at the
index `1/32 ≥ 8γ`), `E exp(c ψ_Z²) ≤ 2`, and `Z ≤ 1 + C(1 + ℰ_Z + √γ ψ_Z)³`, hence `‖Z‖_{L^q} ≤ B` for the orders `q`
with `C₁ q γ ≤ 1` (the paper's `q ≤ 40 p_w`, by Definition 5.1(iii) and `p_w γ ≤ 1`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Section3
open scoped ENNReal

namespace QuenchedIntermittency.Moments

variable {d : ℕ} [NeZero d]

/-- **Proposition 5.4(b), Step 2: `‖Z‖_{L^q} ≤ B`.** The constants `γ₀`, `C₁`, `B` depend only on `d`, `c_*`, `C₀` and
the number `N + 1` of cubes; for `1 ≤ q` and `C₁ q γ ≤ 1`, `∫ Z^q ≤ B^q`. -/
theorem qiresample_Z_lintegral_le (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (N : ℕ) :
    ∃ γ₀ C₁ B : ℝ, 0 < γ₀ ∧ 1 ≤ C₁ ∧ 1 ≤ B ∧
      ∀ γ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ {i m : ℤ}, i ≤ m → ∀ {U : Set (Vec d)}, IsOpen U → Convex ℝ U →
      (∀ y ∈ U, ∀ z ∈ U, vecNorm (y - z) ≤ C₀ * (3 : ℝ) ^ i) →
      ∀ x : Fin (N + 1) → Vec d, (∀ j, rotCube 1 (x j) i ⊆ U) →
      ∀ q : ℝ, 1 ≤ q → C₁ * q * γ ≤ 1 →
        ∫⁻ ω, ENNReal.ofReal (qiresampleZ M i m x ω) ^ q ∂M.P.toMeasure ≤ ENNReal.ofReal B ^ q := by
  obtain ⟨γd, Cd, hγd, hCd, Hd⟩ := qiresample_Z_le hd hcstar C₀
  obtain ⟨Ch, γh, hCh, hγh, Hh⟩ := AnomalousScaling.Prelim.homogErrorS_tail_and_moment d cstar hcstar
  obtain ⟨c, hc, hc1, Hψ⟩ := qiresample_psi_exp_le (d := d) (zero_le_one.trans hC₀)
  set n : ℝ := ((N + 1 : ℕ) : ℝ) with hn
  have hn1 : 1 ≤ n := Nat.one_le_cast.2 (Nat.succ_pos N)
  have hD : 1 ≤ 32 * Ch / c := by rw [le_div_iff₀ hc]; linarith
  refine ⟨min γd (min γh (1 / 256)), 3 * Ch,
    4 * ((1 + Cd) * 27) * n ^ 4 * (32 * Ch / c) ^ 3, lt_min hγd (lt_min hγh.1 (by norm_num)),
    by linarith, ?_, ?_⟩
  · have h1 : 1 ≤ (1 + Cd) * 27 := by nlinarith
    have := one_le_pow₀ (n := 4) hn1
    have := one_le_pow₀ (n := 3) hD
    have : 1 ≤ ((1 + Cd) * 27) * n ^ 4 * (32 * Ch / c) ^ 3 := by
      refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 ‹_›) ‹_›
    nlinarith
  intro γ M hM hrot hγ i m him U hU hconv hdiam x hx q hq hqγ
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγM : M.gamma = γ := hM.1
  have hγd' : γ ≤ γd := hγ.trans (min_le_left _ _)
  have hγh' : γ ≤ γh := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ256 : γ ≤ 1 / 256 := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  set r : ℝ := 3 * q with hr
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hr1 : 1 ≤ r := by linarith
  have hrγ : r * γ ≤ 1 := by nlinarith [mul_pos hγ0 hq0]
  have hrC : r ≤ (Ch * γ)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hσ : 0 < (Annealed.sigmaBar M i : ℝ) := (Annealed.sigmaBar M i).2
  -- the cube errors
  set e : Fin (N + 1) → (ℤ → ShellField d) → ℝ := fun j ω ↦
    homogErrorS (1 / 32) 1 (x j) i (coeffField M.nu i ω).toFun (Annealed.sigmaBar M i) with he
  have he0 (j) (ω) : 0 ≤ e j ω := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) ..
  have hem (j) : Measurable (e j) := FirstOrder.foMeasurable_homogErrorS M i (x j) i (by norm_num) hσ
  have hemom (j) : ∫⁻ ω, ENNReal.ofReal (e j ω) ^ r ∂M.P.toMeasure ≤ ENNReal.ofReal (32 * Ch) ^ r := by
    have := ((Hh γ M hM hrot hγh' i (1 / 32) ⟨by linarith, by norm_num⟩ 1 (one_mem _) (x j)).2 r hr1 hrC)
    refine this.trans ?_
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by linarith)
    have : Real.sqrt (r * γ) ≤ 1 := Real.sqrt_le_one.2 hrγ
    calc Ch * (1 / 32 : ℝ)⁻¹ * Real.sqrt (r * γ) ≤ Ch * (1 / 32 : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 32 * Ch := by norm_num; ring
  -- the shell sum
  have hψ0 := exproj_shellPsi_nonneg γ U i m
  have hψint : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * exprojShellPsi γ U i m ω ^ 2)) ∂M.P.toMeasure ≤ 2 := by
    have := Hψ M (by rw [hγM]; linarith) i m U hdiam
    rwa [hγM] at this
  have hw (ω : ℤ → ShellField d) : (Real.sqrt γ * exprojShellPsi γ U i m ω) ^ r ≤
      (1 / c) ^ r * Real.exp (c * exprojShellPsi γ U i m ω ^ 2) := by
    refine (qiresample_rpow_le_exp (c := c / γ) (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (hψ0 ω)) (by linarith)).trans ?_
    have e1 : c / γ * (Real.sqrt γ * exprojShellPsi γ U i m ω) ^ 2 = c * exprojShellPsi γ U i m ω ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hγ0.le]; field_simp
    have e2 : r / (2 * (c / γ)) ≤ 1 / c := by
      rw [show r / (2 * (c / γ)) = r * γ / (2 * c) by field_simp, div_le_div_iff₀ (by positivity) hc]
      nlinarith
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc (r / (2 * (c / γ))) ^ (r / 2) ≤ (1 / c) ^ (r / 2) :=
          Real.rpow_le_rpow (by positivity) e2 (by linarith)
      _ ≤ (1 / c) ^ r := Real.rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ hc]; linarith) (by linarith)
  -- the pointwise bound
  set A : ℝ := (1 + Cd) ^ q * 3 ^ r with hA
  have hA0 : 0 ≤ A := by positivity
  have hpt (ω : ℤ → ShellField d) : qiresampleZ M i m x ω ^ q ≤
      A * (1 + n ^ r * ∑ j, e j ω ^ r) + A * (1 / c) ^ r * Real.exp (c * exprojShellPsi γ U i m ω ^ 2) := by
    have hE := qiresample_sqrt_sum_sq_rpow_le (fun j ↦ e j ω) (fun j ↦ he0 j ω) hr1
    have hZ0 : 0 ≤ qiresampleZ M i m x ω :=
      add_nonneg zero_le_one (Real.iSup_nonneg fun j ↦ homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) ..)
    have := qiresample_pointwise (Z := qiresampleZ M i m x ω) (E := qiresampleE M i x ω)
      (w := Real.sqrt γ * exprojShellPsi γ U i m ω) (S := n ^ r * ∑ j, e j ω ^ r) (C := Cd) hq hCd.le hZ0
      (Hd γ M hM hγd' him hU hconv hdiam x hx ω) (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (hψ0 ω)) hE
    refine this.trans ?_
    have := mul_le_mul_of_nonneg_left (hw ω) hA0
    nlinarith
  clear_value A
  -- the integrals
  have hn0 : 0 ≤ n ^ r := Real.rpow_nonneg (by linarith) r
  have hsum0 (ω : ℤ → ShellField d) : 0 ≤ ∑ j, e j ω ^ r :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (he0 j ω) r
  have hI1 : ∫⁻ ω, ENNReal.ofReal (A * (1 + n ^ r * ∑ j, e j ω ^ r)) ∂M.P.toMeasure ≤
      ENNReal.ofReal (A + A * n ^ r * (n * (32 * Ch) ^ r)) := by
    have e1 (ω : ℤ → ShellField d) : ENNReal.ofReal (A * (1 + n ^ r * ∑ j, e j ω ^ r)) =
        ENNReal.ofReal A + ENNReal.ofReal (A * n ^ r) * ∑ j, ENNReal.ofReal (e j ω) ^ r := by
      rw [mul_add, mul_one, ENNReal.ofReal_add hA0 (by have := hsum0 ω; positivity),
        ← mul_assoc, ENNReal.ofReal_mul (p := A * n ^ r) (by positivity), ENNReal.ofReal_sum_of_nonneg
          (fun j _ ↦ Real.rpow_nonneg (he0 j ω) r)]
      simp only [ENNReal.ofReal_rpow_of_nonneg (he0 _ ω) (zero_le_one.trans hr1)]
    have hmj (j : Fin (N + 1)) : Measurable fun a ↦ ENNReal.ofReal (e j a) ^ r :=
      (ENNReal.measurable_ofReal.comp (hem j)).pow_const r
    simp only [e1]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun j _ ↦ hmj j]
    have h2 : ∑ j, ∫⁻ ω, ENNReal.ofReal (e j ω) ^ r ∂M.P.toMeasure ≤
        ENNReal.ofReal (n * (32 * Ch) ^ r) := by
      refine (Finset.sum_le_sum fun j _ ↦ hemom j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
        ENNReal.ofReal_mul (show 0 ≤ n by linarith), hn, ENNReal.ofReal_natCast]
    calc _ ≤ ENNReal.ofReal A + ENNReal.ofReal (A * n ^ r) * ENNReal.ofReal (n * (32 * Ch) ^ r) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hA0 (by positivity), mul_assoc]
  have hI2 : ∫⁻ ω, ENNReal.ofReal (A * (1 / c) ^ r * Real.exp (c * exprojShellPsi γ U i m ω ^ 2))
      ∂M.P.toMeasure ≤ ENNReal.ofReal (A * (1 / c) ^ r * 2) := by
    simp only [ENNReal.ofReal_mul (show 0 ≤ A * (1 / c) ^ r by positivity)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
    gcongr
    simpa using hψint
  have hmeas : Measurable fun ω ↦ ENNReal.ofReal (A * (1 + n ^ r * ∑ j, e j ω ^ r)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.add
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ (hem j).pow_const r))))
  calc ∫⁻ ω, ENNReal.ofReal (qiresampleZ M i m x ω) ^ q ∂M.P.toMeasure
      ≤ ∫⁻ ω, (ENNReal.ofReal (A * (1 + n ^ r * ∑ j, e j ω ^ r)) +
          ENNReal.ofReal (A * (1 / c) ^ r * Real.exp (c * exprojShellPsi γ U i m ω ^ 2))) ∂M.P.toMeasure := by
        refine lintegral_mono fun ω ↦ ?_
        have hZ0 : 0 ≤ qiresampleZ M i m x ω :=
          add_nonneg zero_le_one (Real.iSup_nonneg fun j ↦ homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) ..)
        rw [ENNReal.ofReal_rpow_of_nonneg hZ0 hq0.le, ← ENNReal.ofReal_add (by have := hsum0 ω; positivity)
          (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ = _ := lintegral_add_left hmeas _
    _ ≤ ENNReal.ofReal (A + A * n ^ r * (n * (32 * Ch) ^ r)) + ENNReal.ofReal (A * (1 / c) ^ r * 2) :=
        add_le_add hI1 hI2
    _ = ENNReal.ofReal (A + A * n ^ r * (n * (32 * Ch) ^ r) + A * (1 / c) ^ r * 2) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal ((4 * ((1 + Cd) * 27) * n ^ 4 * (32 * Ch / c) ^ 3) ^ q) :=
        ENNReal.ofReal_le_ofReal (by rw [hA]; exact qiresample_const_le hCd.le hc hc1 hCh hn1 hq)
    _ = _ := (ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le).symm

end QuenchedIntermittency.Moments
