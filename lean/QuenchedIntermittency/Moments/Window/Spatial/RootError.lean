module

public import QuenchedIntermittency.Moments.Window.Resample.Defs
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.ShellSums
import AnomalousScaling.Root.CountA.HomogCanonical
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Weighted.Defs.Window
import QuenchedIntermittency.Moments.Window.Resample.Ineq
import QuenchedIntermittency.Moments.Window.Spatial.Det

/-!
# The local error in Proposition 5.4(b)

The error at the window is controlled by the three canonical factors at the root and a
function of the shells above it (`sections/03-moments.tex:103`).
-/

public section

open MeasureTheory Homogenization
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Moments

/-- The window error to order `p` is bounded by the cubic canonical factor to order `p`
and an exponential of the discounted shell sum above the window. -/
theorem qiwinB3_root_error_of_one_le {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar a : ℝ} (hcstar : 0 < cstar) (ha : 0 < a) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
    ∀ (M : ABKModel d), IsShellModel M γ cstar →
    ∀ {p : ℝ}, 1 ≤ p → p * γ ≤ 1 →
    ∀ (w : Window d), w.rot = 1 → ∀ {m : ℤ}, w.scale ≤ m → ∀ (r : ℝ) (ω : ℤ → ShellField d),
      ENNReal.ofReal (qiresampleZ M w.scale m (fun _ : Fin 1 ↦ w.centre) ω) ^ p ≤
        ENNReal.ofReal C ^ p * (1 +
          canonicalError M.nu γ (sigmaBar M) w w.scale .cor (1 / 32) r ω ^ (3 * p) +
          ENNReal.ofReal (Real.exp (a * windowShellSum γ m w ω ^ 2))) := by
  let L : ℝ := (2 * (rhoC d + 3) + 1) * Real.sqrt d
  obtain ⟨γ₀, B, hγ₀, hB, hZ⟩ := qiresample_Z_le hd hcstar L
  let K : ℝ := 1 + 3 / (2 * a)
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hB1 : 1 ≤ (1 + B) * 27 := by nlinarith
  refine ⟨(1 + B) * 27 * K ^ 3, γ₀, one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hK),
    hγ₀, ?_⟩
  intro γ hγ hγle M hM p hp hpγ w hw m hm r ω
  let U := w.nbhd (rhoC d + 3)
  let ψ := windowShellSum γ m w ω
  let e := homogErrorS (1 / 32) 1 w.centre w.scale (coeffField M.nu w.scale ω) (sigmaBar M w.scale)
  let z := qiresampleZ M w.scale m (fun _ : Fin 1 ↦ w.centre) ω
  have he : 0 ≤ e := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) ..
  have hψ : 0 ≤ ψ := windowShellSum_nonneg ..
  have hz : 0 ≤ z := zero_le_one.trans (qiresampleZ_one_le M w.scale m _ ω)
  have hsub : rotCube (1 : Mat d) w.centre w.scale ⊆ U := by
    change rotCube (1 : Mat d) w.centre w.scale ⊆ w.nbhd (rhoC d + 3)
    rw [← show (w.rot : Mat d) = 1 from congrArg Subtype.val hw]
    exact subset_closure.trans ((closure_carrier_subset_nbhd_one w).trans
      (w.nbhd_mono (by
        have hρ : 0 ≤ rhoC d := by unfold rhoC rho2; positivity
        linarith)))
  have hψeq : exprojShellPsi γ U w.scale m ω = ψ := by
    dsimp only [ψ, exprojShellPsi, windowShellSum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Int.cast_sub, neg_mul]
    rfl
  have hEeq : qiresampleE M w.scale (fun _ : Fin 1 ↦ w.centre) ω = e := by
    simp [qiresampleE, Real.sqrt_sq_eq_abs]
    rw [← one_div]
    exact abs_of_nonneg he
  have hbound : z ≤ 1 + B * (1 + e + Real.sqrt γ * ψ) ^ 3 := by
    have hh := hZ γ M hM hγle hm (rootNear_isOpen_nbhd w _) (rootNear_convex_nbhd w _)
      (fun _ hy _ hz ↦ rootNear_vecNorm_sub_le_of_mem_nbhd w hy hz)
      (fun _ : Fin 1 ↦ w.centre) (fun _ ↦ hsub) ω
    rw [hEeq, hψeq] at hh
    exact hh
  have hy : ENNReal.ofReal e ≤ canonicalError M.nu γ (sigmaBar M) w w.scale .cor (1 / 32) r ω := by
    have hh := ofReal_homogErrorS_le_canonicalError_cor M.nu_pos γ (σbar := sigmaBar M) w (Annealed.sigmaBar M w.scale).2 w.scale r ω
    rwa [show (w.rot : Mat d) = 1 from congrArg Subtype.val hw] at hh
  have hwexp : (Real.sqrt γ * ψ) ^ (3 * p) ≤ K ^ (3 * p) * Real.exp (a * ψ ^ 2) := by
    have hpow := qiresample_rpow_le_exp (c := a / γ) (by positivity)
      (mul_nonneg (Real.sqrt_nonneg γ) hψ) (by positivity : 0 < 3 * p)
    have hbase : 3 * p / (2 * (a / γ)) ≤ K := by
      rw [show 3 * p / (2 * (a / γ)) = 3 * (p * γ) / (2 * a) by field_simp]
      exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans (le_add_of_nonneg_left zero_le_one)
    rw [mul_pow, Real.sq_sqrt hγ.le, show a / γ * (γ * ψ ^ 2) = a * ψ ^ 2 by field_simp] at hpow
    refine hpow.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact (Real.rpow_le_rpow (by positivity) hbase (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hK (by linarith))
  have hk : 1 ≤ K ^ (3 * p) := Real.one_le_rpow hK (by positivity)
  have hreal : z ^ p ≤ (((1 + B) * 27) * K ^ 3) ^ p *
      (1 + e ^ (3 * p) + Real.exp (a * ψ ^ 2)) := by
    have hh := qiresample_pointwise hp hB.le hz hbound he
      (mul_nonneg (Real.sqrt_nonneg _) hψ) (le_refl (e ^ (3 * p)))
    have hcoef : (((1 + B) * 27) * K ^ 3) ^ p = (1 + B) ^ p * 3 ^ (3 * p) * K ^ (3 * p) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by norm_num),
        ← Real.rpow_natCast K, ← Real.rpow_mul (by positivity),
        show (27 : ℝ) = 3 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [hcoef]
    have hsum : 1 + e ^ (3 * p) + (Real.sqrt γ * ψ) ^ (3 * p) ≤
        K ^ (3 * p) * (1 + e ^ (3 * p) + Real.exp (a * ψ ^ 2)) := by
      nlinarith only [hwexp, mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ 1 + e ^ (3 * p) by positivity)]
    exact hh.trans (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hsum (show 0 ≤ (1 + B) ^ p * 3 ^ (3 * p) by positivity))
  have hcast := ENNReal.ofReal_le_ofReal hreal
  rw [← ENNReal.ofReal_rpow_of_nonneg hz (by positivity), ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ (1 + B) * 27 * K ^ 3 by positivity) (show 0 ≤ p by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one, ← ENNReal.ofReal_rpow_of_nonneg he (by positivity)] at hcast
  exact hcast.trans (by gcongr)

/-- The window error to order `p` is bounded by the cubic canonical factor to order `p`
and an exponential of the discounted shell sum above the window. -/
theorem qiwinB3_root_error {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar a : ℝ} (hcstar : 0 < cstar) (ha : 0 < a) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
    ∀ (M : ABKModel d), IsShellModel M γ cstar →
    ∀ {p : ℝ}, 2 ≤ p → p * γ ≤ 1 →
    ∀ (w : Window d), w.rot = 1 → ∀ {m : ℤ}, w.scale ≤ m → ∀ (r : ℝ) (ω : ℤ → ShellField d),
      ENNReal.ofReal (qiresampleZ M w.scale m (fun _ : Fin 1 ↦ w.centre) ω) ^ p ≤
        ENNReal.ofReal C ^ p * (1 +
          canonicalError M.nu γ (sigmaBar M) w w.scale .cor (1 / 32) r ω ^ (3 * p) +
          ENNReal.ofReal (Real.exp (a * windowShellSum γ m w ω ^ 2))) := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := qiwinB3_root_error_of_one_le hd hcstar ha
  exact ⟨C, γ₀, hC, hγ₀, fun {γ} hγ hγle M hM {p} hp ↦ H (γ := γ) hγ hγle M hM (p := p) (one_le_two.trans hp)⟩

end QuenchedIntermittency.Moments
