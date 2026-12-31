module

public import QuenchedIntermittency.Moments.Window.Resample.Defs
public import IntermittentField.Exponents.Joining.Chain.Event
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Common.Range.Arithmetic
import QuenchedIntermittency.Moments.Window.Resample.Moment
import IntermittentField.Exponents.Replacement.Cover.Index
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# Moments of the two replacement errors

The annulus is covered at scale `i - 2` inside the cube of scale `i + 2`.
On the copy, the error is the singleton error of the cube of scale `i + 4`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField Homogenization.Book.Ch02
open scoped ENNReal

namespace QuenchedIntermittency.Moments

/-- Step 2 for the two errors that appear together in every annular summand. -/
theorem qiwinB6_annular_moments {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₀ K B : ℝ, 0 < γ₀ ∧ 1 ≤ K ∧ 1 ≤ B ∧
    ∀ γ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
    ∀ (i m : ℤ), i + 4 ≤ m → ∀ x : Vec d, ∀ q : ℝ, 1 ≤ q → K * q * γ ≤ 1 →
      (∫⁻ ω, ENNReal.ofReal (qiresampleZ M (i - 2) m
        (fun j : Fin (exjN d + 1) ↦ exreplCentre x i (exjIdx j)) ω) ^ q ∂M.P.toMeasure) ≤
          ENNReal.ofReal B ^ q ∧
      (∫⁻ ω, ENNReal.ofReal (qiresampleZ M (i + 4) m (fun _ : Fin 1 ↦ x) ω) ^ q ∂M.P.toMeasure) ≤
          ENNReal.ofReal B ^ q := by
  let L : ℝ := max 1 (81 * Real.sqrt d)
  obtain ⟨γ₁, K₁, B₁, hγ₁, hK₁, hB₁, H₁⟩ :=
    qiresample_Z_lintegral_le hd hcstar (C₀ := L) (le_max_left ..) (exjN d)
  obtain ⟨γ₂, K₂, B₂, hγ₂, -, -, H₂⟩ :=
    qiresample_Z_lintegral_le hd hcstar (C₀ := L) (le_max_left ..) 0
  refine ⟨min γ₁ γ₂, max K₁ K₂, max B₁ B₂, lt_min hγ₁ hγ₂, hK₁.trans (le_max_left ..),
    hB₁.trans (le_max_left ..), fun γ M hM hrot hγ i m him x q hq hqγ ↦ ?_⟩
  have hγ₀ : 0 ≤ γ := hM.1 ▸ M.shellPrefix.gamma_pos.le
  have hK (k : ℝ) (hk : k ≤ max K₁ K₂) : k * q * γ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (zero_le_one.trans hq)) hγ₀).trans hqγ
  have hU := LocalStability.isOpenBoundedConvexDomain_cube x (i + 2)
  have hV := LocalStability.isOpenBoundedConvexDomain_cube x (i + 4)
  have hdiam y (hy : y ∈ cube x (i + 2)) z (hz : z ∈ cube x (i + 2)) :
      vecNorm (y - z) ≤ L * (3 : ℝ) ^ (i - 2) := by
    refine (vecNorm_sub_le_of_mem_cube _ _ hy hz).trans ?_
    rw [show i + 2 = (i - 2) + 4 by omega, zpow_add₀ (by norm_num)]
    calc _ = (81 * Real.sqrt d) * (3 : ℝ) ^ (i - 2) := by norm_num; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  have hcover (j : Fin (exjN d + 1)) :
      rotCube 1 (exreplCentre x i (exjIdx j)) (i - 2) ⊆ cube x (i + 2) := by
    rw [compare_rotCube_one]
    exact (exreplCube_subset_annulus _ _ (exjIdx_mem j)).trans (exreplAnnulus_subset _ _)
  constructor
  · exact (H₁ γ M hM hrot (hγ.trans (min_le_left ..)) (show i - 2 ≤ m by omega)
      hU.isOpen hU.convex hdiam _ hcover q hq (hK _ (le_max_left ..))).trans
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_left ..)) (zero_le_one.trans hq))
  · refine (H₂ γ M hM hrot (hγ.trans (min_le_right ..)) him hV.isOpen hV.convex
      (fun y hy z hz ↦ (vecNorm_sub_le_of_mem_cube _ _ hy hz).trans ?_)
      (fun _ ↦ x) (fun _ ↦ by rw [compare_rotCube_one]) q hq (hK _ (le_max_right ..))).trans
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_right ..)) (zero_le_one.trans hq))
    exact mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left (Real.sqrt_nonneg d) (by norm_num : (1 : ℝ) ≤ 81)).trans (le_max_right ..))
      (by positivity)

/-- By shrinking the disorder threshold, the allowed orders fit both the
root estimate and the annular moment estimate at order `20 r p`, for `r ≤ 2`. -/
theorem qiwinB6_annular_range_of_one_le {κ c K : ℝ} (hκ : 2 / 3 < κ) (hc : 0 < c ∧ c ≤ 1) (hK : 1 ≤ K) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
      p * γ ≤ 1 ∧ ∀ r : ℕ, 1 ≤ r → r ≤ 2 → K * (20 * ((r : ℝ) * p)) * γ ≤ 1 := by
  let L : ℝ := 40 * K
  have hL : 1 ≤ L := by dsimp [L]; linarith
  obtain ⟨γ₀, hγ₀, hγ₀max, H⟩ := Range.exists_block_length_threshold hκ 1
    (a := 1 / 2) (by norm_num) 0 (show 0 < L⁻¹ by positivity)
  refine ⟨γ₀, ⟨hγ₀, hγ₀max⟩, fun {γ p} hr ↦ ?_⟩
  have hγ : 0 < γ := hr.1
  have hp : 0 ≤ p := zero_le_one.trans hr.2.2.1
  have hh₀ : 0 ≤ blockLength κ γ := Int.ceil_nonneg (mul_nonneg (by linarith) (abs_nonneg _))
  obtain ⟨hh, hs⟩ := H γ hγ hr.2.1 (blockLength κ γ).toNat (Int.toNat_of_nonneg hh₀)
  have hcast : ((blockLength κ γ).toNat : ℝ) = (blockLength κ γ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hh₀
  rw [hcast] at hh
  have hu : p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := hr.2.2.2
  have hd' := Real.sqrt_pos.2 (mul_pos hγ (zero_lt_one.trans_le hh))
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ hd'] at hu
  have hb := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_mul_of_one_le_right hγ.le hh)) hp).trans
    (hu.trans hc.2)
  have hpg : p * γ ≤ Real.sqrt γ := by
    simpa only [mul_assoc, Real.mul_self_sqrt hγ.le, one_mul] using
      mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg γ)
  have hs' : Real.sqrt γ ≤ L⁻¹ := by simpa only [Real.sqrt_eq_rpow, Real.rpow_zero, mul_one] using hs
  have hLg : L * (p * γ) ≤ 1 := (mul_le_mul_of_nonneg_left (hpg.trans hs') (by positivity)).trans_eq
    (mul_inv_cancel₀ (by positivity))
  refine ⟨(le_mul_of_one_le_left (mul_nonneg hp hγ.le) hL).trans hLg, fun r _ hr ↦ ?_⟩
  have hle : (r : ℝ) ≤ 2 := by exact_mod_cast hr
  have hstep := mul_le_mul_of_nonneg_right hle (show 0 ≤ K * p * γ by positivity)
  exact (show K * (20 * ((r : ℝ) * p)) * γ ≤ L * (p * γ) by dsimp only [L]; nlinarith only [hstep]).trans hLg

/-- By shrinking the disorder threshold, the allowed orders fit both the
root estimate and the annular moment estimate at order `20 r p`, for `r ≤ 2`. -/
theorem qiwinB6_annular_range {κ c K : ℝ} (hκ : 2 / 3 < κ) (hc : 0 < c ∧ c ≤ 1) (hK : 1 ≤ K) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
      p * γ ≤ 1 ∧ ∀ r : ℕ, 1 ≤ r → r ≤ 2 → K * (20 * ((r : ℝ) * p)) * γ ≤ 1 := by
  obtain ⟨γ₀, hγ₀, H⟩ := qiwinB6_annular_range_of_one_le hκ hc hK
  exact ⟨γ₀, hγ₀, fun hr ↦ H (admissibleRange_subset_pressureRange κ c γ₀ hr)⟩

end QuenchedIntermittency.Moments
