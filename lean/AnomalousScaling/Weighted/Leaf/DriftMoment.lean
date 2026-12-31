module

public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Model.Core.Model
import AnomalousScaling.Weighted.Shells.Measurability
import AnomalousScaling.Weighted.Shells.Tails
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Common.SubGaussian.Moments
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Moments of the outside drift coefficient

The rate-one factor is outside the coefficient. Its remaining moment is
controlled by the Gaussian shell-size estimate, as used in AZ 08:690.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

/-- The outside-measurable coefficient of the drift in AZ 08:676.
The deterministic factor (C) also absorbs the good-child oscillation bound. -/
@[expose] noncomputable def leafDriftCoeff {d : ℕ} (C Cδ γ cT cstar : ℝ) (h : ℕ)
    (v : Window d) (L : ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ENNReal.ofReal (C * Cδ * Real.sqrt γ *
    (windowShellSum γ L v ω + rStar cT cstar γ h))

/-- The coefficient of the child count exponential is measurable outside the child. -/
theorem measurable_leafDriftCoeff {d : ℕ} (M : ABKModel d) (C Cδ γ cT cstar : ℝ)
    (h : ℕ) (v : Window d) (L : ℤ) :
    Measurable[outsideSigma M v] (leafDriftCoeff C Cδ γ cT cstar h v L) :=
  ENNReal.measurable_ofReal.comp
    (((measurable_windowShellSum_outsideSigma M γ L v).add_const _).const_mul _)

/-- The outside coefficient has the Gaussian moment bound at every order (q\geq1). -/
theorem exists_eLpNorm_leafDriftCoeff_le (d : ℕ) :
    ∃ B ≥ (1 : ℝ), ∀ {κ γ cstar cT : ℝ},
      κ ∈ Set.Ioo (2 / 3) 1 → γ ∈ Set.Ioc 0 (1 / 256) →
      cstar ∈ Set.Ioc 0 (3 / 2) → cT ∈ Set.Ioc 0 1 →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
      ∀ {C Cδ q : ℝ}, 0 ≤ C → 0 ≤ Cδ → 1 ≤ q →
      ∀ (v : Window d) (L : ℤ),
      eLpNorm (leafDriftCoeff C Cδ γ cT cstar h v L) (ENNReal.ofReal q) (completedLaw M) ≤
        ENNReal.ofReal (B * C * Cδ * Real.sqrt (q * γ)) := by
  obtain ⟨c, hc, _, htail⟩ := windowShellSum_gaussian d
  let B₀ := (Real.sqrt c)⁻¹
  have hB₀ : 0 < B₀ := inv_pos.2 (Real.sqrt_pos.2 hc)
  let B := 2 * B₀ + 3
  refine ⟨B, by dsimp only [B]; linarith only [hB₀], ?_⟩
  intro κ γ cstar cT hκ hγ hcstar hcT M hM h hh C Cδ q hC hCδ hq v L
  let Z := windowShellSum γ L v
  let r := rStar cT cstar γ h
  have hZ (ω) : 0 ≤ Z ω := windowShellSum_nonneg ..
  have hr : 0 ≤ r := by
    have := hcT.1
    have := hcstar.1
    dsimp only [r, rStar]
    positivity
  have hr_le : r ≤ 3 := by
    have hg₁ : γ ≤ 1 := hγ.2.trans (by norm_num)
    have hexp : 0 ≤ 2 * κ * (1 - γ) - 1 :=
      sub_nonneg.2 (Range.one_lt_two_mul_kappa_mul_one_sub hγ.2 hκ.1).le
    have he := rStar_sq_le cT hγ.1 hg₁ hcstar.1.le hh
    have hx : γ ^ (2 * κ * (1 - γ) - 1) ≤ 1 := Real.rpow_le_one hγ.1.le hg₁ hexp
    have ht : cT ^ 2 ≤ 1 := pow_le_one₀ hcT.1.le hcT.2
    have H : r ^ 2 ≤ (3 : ℝ) ^ 2 := calc
      _ ≤ 4 * cT ^ 2 * cstar * γ ^ (2 * κ * (1 - γ) - 1) := he
      _ ≤ 4 * 1 * (3 / 2) * 1 :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) hcstar.2 hcstar.1.le
          (by norm_num)) hx (Real.rpow_nonneg hγ.1.le _) (by norm_num)
      _ ≤ _ := by norm_num
    exact le_of_sq_le_sq H (by norm_num)
  have hZpi : Measurable Z :=
    measurable_windowShellSum γ fun k _ ↦ (measurable_windowShellSize ..).comp (measurable_pi_apply k)
  have hψ : SubGaussian.psi2Norm Z M.P.toMeasure ≤ ENNReal.ofReal B₀ := by
    apply SubGaussian.psi2Norm_le_of_lintegral_le hB₀
    have H := ((htail M v).2 L).1
    rw [hM.1] at H
    refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) H
    rw [Real.norm_of_nonneg (hZ ω), show B₀ ^ 2 = c⁻¹ by
      dsimp only [B₀]
      rw [inv_pow, Real.sq_sqrt hc.le], div_inv_eq_mul, mul_comm]
  have hq₀ : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hq)).ne'
  have hn : eLpNorm Z (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (2 * B₀ * Real.sqrt q) := by
    rw [eLpNorm_eq_eLpNorm' hq₀ ENNReal.ofReal_ne_top hZpi.aestronglyMeasurable,
      ENNReal.toReal_ofReal (zero_le_one.trans hq)]
    refine (SubGaussian.eLpNorm'_le_psi2Norm hq).trans ((mul_le_mul_right hψ _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hZo : eLpNorm (fun ω ↦ ENNReal.ofReal (Z ω)) (ENNReal.ofReal q) (completedLaw M) ≤
      ENNReal.ofReal (2 * B₀ * Real.sqrt q) := by
    exact (eLpNorm_completedLaw M (ENNReal.measurable_ofReal.comp hZpi).aemeasurable _).le.trans
      ((eLpNorm_ofReal Z (Filter.Eventually.of_forall hZ)).le.trans hn)
  let a := C * Cδ * Real.sqrt γ
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  let W := (fun ω ↦ ENNReal.ofReal (Z ω)) + fun (_ : ℤ → ShellField d) ↦ ENNReal.ofReal r
  have hm := (measurable_leafDriftCoeff M C Cδ γ cT cstar h v L).mono
    (outsideSigma_le_completedSigma M v) le_rfl
  have hnF : eLpNorm (leafDriftCoeff C Cδ γ cT cstar h v L) (ENNReal.ofReal q) (completedLaw M) ≤
      ENNReal.ofReal a * eLpNorm W (ENNReal.ofReal q) (completedLaw M) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [enorm_eq_self, leafDriftCoeff, W, Pi.add_apply]
    rw [← ENNReal.ofReal_add (hZ ω) hr, ← ENNReal.ofReal_mul ha]
  have hnconst : eLpNorm (fun (_ : ℤ → ShellField d) ↦ ENNReal.ofReal r)
      (ENNReal.ofReal q) (completedLaw M) = ENNReal.ofReal r := by
    rw [eLpNorm_const _ hq₀ (NeZero.ne _)]
    simp only [enorm_eq_self, measure_univ, ENNReal.one_rpow, mul_one]
  have hW : eLpNorm W (ENNReal.ofReal q) (completedLaw M) ≤ ENNReal.ofReal (B * Real.sqrt q) := by
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hq)).trans ?_
    rw [hnconst]
    refine (add_le_add hZo (ENNReal.ofReal_le_ofReal hr_le)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have h3 := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.2 hq) (by norm_num : (0 : ℝ) ≤ 3)
    dsimp only [B]
    rw [add_mul]
    linarith only [h3]
  refine (hnF.trans (mul_le_mul_right hW _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul ha, Real.sqrt_mul (zero_le_one.trans hq)]
  congr 1
  dsimp only [a]
  ring

end AnomalousScaling.Weighted
