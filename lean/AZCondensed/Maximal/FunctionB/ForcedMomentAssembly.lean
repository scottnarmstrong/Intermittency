module

public import AZCondensed.Maximal.FunctionB.ForcedMoments
public import Algsuperdiff.Section4.Support.Dirichlet

/-! # Local forced gradient moments under the local order range. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Maximal

/-- The order `4q` used for the normalized errors is in their allowed range. -/
theorem local_four_mul_order_le {γ p q A C₀ : ℝ} (hγ : 0 < γ) (hγ₄ : γ ≤ 1 / 4)
    (hC₀ : 1 ≤ C₀) (hA : 1 ≤ A) (hp : 2 ≤ p) (_hq : 1 ≤ q) (hqA : q ≤ A * p)
    (hpr : p ^ 2 * γ * blockLength γ ≤ C₀⁻¹) (hγA : γ ≤ (4 * A)⁻¹ ^ 2) :
    4 * q ≤ 3 * γ⁻¹ := by
  have hh : (1 : ℝ) ≤ blockLength γ := by
    exact_mod_cast (show (1 : ℤ) ≤ blockLength γ by
      have h : 0 < blockLength γ := Int.ceil_pos.2 (mul_pos (by norm_num)
        (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith : γ < 1)).ne))
      omega)
  have hpγ : p ^ 2 * γ ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) hh).trans
      (hpr.trans ((inv_le_one₀ (by positivity)).2 hC₀))
  have hs : p * Real.sqrt γ ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) zero_le_one).1
    rwa [mul_pow, Real.sq_sqrt hγ.le, one_pow]
  have hs' : Real.sqrt γ ≤ (4 * A)⁻¹ := (Real.sqrt_le_iff).2 ⟨by positivity, hγA⟩
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hγ).2
  calc
    _ ≤ 4 * (A * p) * γ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hqA (by norm_num)) hγ.le
    _ = (4 * A) * (p * Real.sqrt γ) * Real.sqrt γ := by
      conv_lhs => rw [← Real.sq_sqrt hγ.le]
      ring
    _ ≤ (4 * A) * 1 * (4 * A)⁻¹ := by gcongr
    _ = 1 := by field_simp
    _ ≤ 3 := by norm_num

/-- Equation (7.3). The interior gradient has moments of orders `4q/3` and `q` bounded by the
order-`2q` moment of the normalized size. -/
theorem local_forced_gradient_moments_le_of_inputs
    (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (_hJ : 64 ≤ J) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (e_errors_normalized :
      2 ≤ d → ∃ J : ℕ, 64 ≤ J ∧
      ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m L : ℤ) (q : ℝ), 1 ≤ q → q ≤ 3 * γ⁻¹ →
        AEMeasurable (fun ω ↦ homogenizationError z m (1 / 16)
          (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
          (sigmaBar M (min m L))) M.P.toMeasure ∧
        (∫⁻ ω, (ENNReal.ofReal
          (homogenizationError z m (1 / 16)
            (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
            (sigmaBar M (min m L)))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ) *
            ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)))
    (s_local_forced_pointwise :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ : Vec d) (m₀ : ℤ),
    let W := cube z₀ m₀
    ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ, Measurable D ∧
      (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ)) ∂M.P.toMeasure.completion) ≤ 2 ∧
      ∀ᵐ ω ∂M.P.toMeasure.completion, 1 ≤ D ω ∧
      ∀ (x : Vec d) (j : ℤ), x ∈ cube z₀ (m₀ - 2) →
      3 ≤ m₀ - j → ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
      ∀ (u : H1Function W) (G : VectorL2 W),
      IsDivFormWeakSolutionOn (coeffField M.nu m₀ ω) W u G →
      ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M j) *
        vectorNormalizedL2On (cube x j) u.grad) ≤
        ENNReal.ofReal (C * (1 + homogenizationError x (j + 2) (1 / 16)
          (fun y ↦ coeffField M.nu m₀ ω y - coarseShellAverage x (j + 2) m₀ ω)
          (sigmaBar M (j + 2))) ^ 4 * D ω) * normalizedSize M m₀ W u G) :
      ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
      ∀ A : ℝ, 1 ≤ A →
      ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧ δ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ δ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z₀ x : Vec d) (m₀ j : ℤ), x ∈ cube z₀ (m₀ - 2) →
      3 ≤ m₀ - j → ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
      ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
      let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
      let μ := M.P.toMeasure.completion
      let W := cube z₀ m₀
      ∀ (u : Ω → H1Function W) (G : Ω → VectorL2 W),
      let U := fun ω ↦ ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M j) *
        vectorNormalizedL2On (cube x j) (u ω).grad)
      let N := fun ω ↦ normalizedSize M m₀ W (u ω) (G ω)
      AEMeasurable U μ → AEMeasurable N μ →
      (∀ᵐ ω ∂μ, IsDivFormWeakSolutionOn (coeffField M.nu m₀ ω) W (u ω) (G ω)) →
      lintegralRootMoment μ (4 * q / 3) U ≤ ENNReal.ofReal K * lintegralRootMoment μ (2 * q) N ∧
      lintegralRootMoment μ q U ≤ ENNReal.ofReal K * lintegralRootMoment μ (2 * q) N := by
  obtain ⟨C₀, hC₀, C, δ, hC, hδ, hδC₀, Hpoint⟩ := s_local_forced_pointwise
  refine ⟨C₀, hC₀, ?_⟩
  intro A hA
  obtain ⟨K, δ', hK, hδ', _, Hmoment⟩ := local_forced_root_moments_of_gradient_bound
    d hd cstar hcstar e_errors_normalized C A hC hA
  refine ⟨K, min δ δ', hK, lt_min hδ hδ', (min_le_left _ _).trans hδC₀, ?_⟩
  intro γ hγ hsmall p hp hpr M hM hR z₀ x m₀ j hx hj hgap q hq hqA Ω μ W u G U N hU hN hsol
  have hc : 0 < C₀ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hC₀)
  have hc' : 1 ≤ C₀ := (by norm_num : (1 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hC₀)
  have hpr' : p ^ 2 * (γ * (blockLength γ : ℝ)) ≤ 1 := by
    rw [← mul_assoc]
    exact hpr.trans ((inv_le_one₀ hc).2 hc')
  have hh : 0 < γ * (blockLength γ : ℝ) := by
    by_contra! h
    have H := hsmall.trans ((min_le_left _ _).trans hδC₀)
    have hγ₁ : γ < 1 := H.trans_lt (inv_lt_one_of_one_lt₀
      (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 256) ((le_max_left _ _).trans hC₀)))
    have hh : (0 : ℤ) < blockLength γ := Int.ceil_pos.2 (mul_pos (by norm_num)
      (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγ₁).ne))
    exact (mul_pos hγ (by exact_mod_cast hh)).not_ge h
  have hpp : p ≤ (γ * (blockLength γ : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow, ← one_div]
    refine (le_div_iff₀ (Real.sqrt_pos.2 hh)).2 ?_
    apply (sq_le_sq₀ (by positivity) zero_le_one).1
    rwa [mul_pow, Real.sq_sqrt hh.le, one_pow]
  obtain ⟨D, hDm, hDm', hD⟩ := Hpoint γ hγ (hsmall.trans (min_le_left _ _)) p hp hpr M hM hR z₀ m₀
  refine Hmoment γ hγ (hsmall.trans (min_le_right _ _)) p hp hpp M hM hR z₀ x m₀ j hx hj hgap
    q hq hqA u G D hU hN hDm.aemeasurable hDm' ?_
  filter_upwards [hD, hsol] with ω ho hs
  exact ho.2 x j hx hj hgap (u ω) (G ω) hs

end AZCondensed.Maximal
