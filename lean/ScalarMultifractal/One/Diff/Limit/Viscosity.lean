module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import ScalarMultifractal.One.Diff.Core.Grid
import AnomalousScaling.Root.Defs.Sigma
import IntermittentField.Corollaries.LLN.Facts
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Heights.Sigma
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import QuenchedIntermittency.Zero.Limits.Lower
import ScalarMultifractal.One.Diff.Core.Weight

/-! # The conditions on the viscosity (Section 14.2, Steps 6-8)

Source: `sections/14b-one.tex:492`. For fixed `M`, `r` and `T` the molecular ratio at the smallest scale and the
ratios of the diffusivities at successive super-blocks satisfy the conditions of Steps 6 and 7 for all small `ν`. -/

public section

open Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.One.Diff.Core

namespace ScalarMultifractal.One.Diff.Limit

/-- The ratio of the profiles at two scales where the molecular ratio is at most one. -/
private theorem profile_le {ν γ c a : ℝ} {N : ℕ} {l : ℤ} (hγ : 0 < γ) (hc : 0 < c)
    (ha : a = (3 : ℝ) ^ (-(γ * N))) (h : molecularRatio ν γ c (l - N) ≤ 1) :
    IntermittentField.profile ν γ c (l - N : ℤ) ^ 2 ≤ 2 * a ^ 2 * IntermittentField.profile ν γ c l ^ 2 := by
  have h3 : (3 : ℝ) ^ (2 * γ * (l - N : ℤ)) = a ^ 2 * (3 : ℝ) ^ (2 * γ * l) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add three_pos]
    congr 1; push_cast; ring
  have hp : (0 : ℝ) < (3 : ℝ) ^ (2 * γ * l) := by positivity
  have ha0 : 0 < a := by rw [ha]; positivity
  rw [molecularRatio, h3, div_le_one (by positivity)] at h
  have h4 : ν ^ 2 ≤ c * γ⁻¹ * (a ^ 2 * (3 : ℝ) ^ (2 * γ * l)) := by
    rw [mul_comm c, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hγ]; exact h
  rw [IntermittentField.profile, IntermittentField.profile, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), h3]
  have h5 : 0 ≤ 2 * a ^ 2 * ν ^ 2 := by positivity
  linarith

/-- **The ratio of the diffusivities.** -/
theorem exists_sigmaBar_ratio_le (d : ℕ) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ (l : ℤ) (N : ℕ),
      molecularRatio M.nu γ cstar (l - N) ≤ 1 →
      sigmaBar M (l - N) ≤ 4 * (3 : ℝ) ^ (-(γ * N)) * sigmaBar M l := by
  obtain ⟨γ₁, C, hγ₁, H⟩ := exists_abs_sigmaBar_sub_profile_le d cstar hc
  have h1 : Tendsto (fun γ : ℝ ↦ |C| * |Real.log γ * γ ^ (1 / 2 : ℝ)|) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).abs).const_mul |C|
  obtain ⟨γ₂, hγ₂, h2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM l N hmol ↦ ?_⟩
  have hδ : C * Real.sqrt γ * |Real.log γ| ≤ 1 / 4 := by
    refine le_trans ?_ (h2 ⟨hγ, hle.trans (min_le_right _ _)⟩)
    rw [abs_mul, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg γ), mul_assoc, mul_comm |Real.log γ|]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hσ (m : ℤ) : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hb (m : ℤ) : 3 / 4 * sigmaBar M m ≤ IntermittentField.profile M.nu γ cstar m ∧
      IntermittentField.profile M.nu γ cstar m ≤ 5 / 4 * sigmaBar M m := by
    have h3 := abs_le.1 ((H γ hγ (hle.trans (min_le_left _ _)) M hM m).trans
      (mul_le_mul_of_nonneg_right hδ (hσ m).le))
    exact ⟨by linarith [h3.2], by linarith [h3.1]⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (3 : ℝ) ^ (-(γ * N)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have h4 := profile_le hγ hc ha hmol
  have h5 := pow_le_pow_left₀ (by have := hσ (l - N); positivity) (hb (l - N)).1 2
  have h6 : IntermittentField.profile M.nu γ cstar l ^ 2 ≤ (5 / 4 * sigmaBar M l) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb l).2 2
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * a ^ 2 by positivity)
  rw [← ha]
  refine le_of_sq_le_sq ?_ (by have := hσ l; positivity)
  have h8 : 0 ≤ a ^ 2 * sigmaBar M l ^ 2 := by positivity
  nlinarith

/-- **The conditions of Steps 6 and 7** hold for all small viscosities. -/
theorem exists_eventually_viscosity (d : ℕ) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      ∀ ν : ℕ → {v : ℝ // 0 < v}, Tendsto (fun n ↦ (ν n).1) atTop (𝓝[>] 0) → ∀ (G : BlockGrid) (T : ℕ), ∀ᶠ m in atTop,
      molecularRatio (ν m).1 γ cstar (-G.r - (2 * d + 1) * T * (G.M * G.H : ℕ)) ≤ (blockLength (3 / 4) γ : ℝ)⁻¹ ∧
      ∀ t, 1 ≤ t → t < T → sigmaBar { M with nu := (ν m).1, nu_pos := (ν m).2 } (G.top (t + 1)) ≤
        4 * (3 : ℝ) ^ (-(γ * (G.M * G.H : ℕ))) * sigmaBar { M with nu := (ν m).1, nu_pos := (ν m).2 } (G.top t) := by
  obtain ⟨γ₁, hγ₁, H⟩ := exists_sigmaBar_ratio_le d hc
  obtain ⟨γ₂, hγ₂, -, hh⟩ := exconv_blockLength_threshold (κ := 3 / 4) (by norm_num) 1 one_pos
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM ν hν G T ↦ ?_⟩
  have hb := (hh γ hγ (hle.trans (min_le_right _ _))).1
  have ht (s : ℤ) : Tendsto (fun m ↦ molecularRatio (ν m).1 γ cstar s) atTop (𝓝 0) :=
    (QuenchedIntermittency.Zero.qizero_tendsto_molecularRatio γ cstar s).comp (tendsto_comap_iff.2 hν)
  filter_upwards [(ht _).eventually_le_const (inv_pos.2 (zero_lt_one.trans_le hb)),
    (ht (G.top T)).eventually_le_const one_pos] with m h1 h2
  refine ⟨h1, fun t _ htT ↦ ?_⟩
  have h3 : G.top (t + 1) = G.top t - (G.M * G.H : ℕ) := by
    rw [BlockGrid.top, BlockGrid.top]; push_cast; ring
  rw [h3]
  refine H γ hγ (hle.trans (min_le_left _ _)) { M with nu := (ν m).1, nu_pos := (ν m).2 } hM _ _
    (le_trans (Corollaries.LLN.molecularRatio_anti hγ hc ?_) h2)
  rw [← h3, BlockGrid.top, BlockGrid.top]
  have h4 : ((t + 1 : ℕ) : ℤ) * (G.M * G.H) ≤ T * (G.M * G.H) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast htT) (by positivity)
  linarith

end ScalarMultifractal.One.Diff.Limit
