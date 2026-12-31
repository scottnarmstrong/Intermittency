module

public import AnomalousScaling.Prelim.HomogModel.Ellipticity
import AnomalousScaling.Root.Defs.Sigma
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Localization

/-! # Inverse ellipticity moments before taking the far maximum

The per-cube bound of AZ §7, line 340, with the normalization at scale (l).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

/-- After subdivision, a cube at level (l) has scale (l) or (l+1).
In both cases the inverse ellipticity normalized by `σ̄_l` has a uniform moment. -/
theorem root_inverseEllipticity_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ γ₀ ∈ Set.Ioc 0 (1 / 8) ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → ∀ (l m L : ℤ), l ≤ m → m ≤ l + 1 → l + 1 ≤ L →
          ∀ q : ℝ, 1 ≤ q → q ≤ (C * γ)⁻¹ →
            ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ x : Vec d,
              ∫⁻ ω, (ENNReal.ofReal ((Annealed.sigmaBar M l : ℝ) *
                (lowerEllipticity (1 / 8) (.finite 2) R x m (coeffField M.nu L ω))⁻¹)) ^ q
                ∂M.P.toMeasure ≤ ENNReal.ofReal C ^ q := by
  obtain ⟨B, δ, hB, hδ, hmoment⟩ := Prelim.homog_lowerEllipticity_sup_moment d cstar hcstar
  obtain ⟨_, ε, _, hε, hsigma⟩ := sigmaBar_root_bounds d hcstar
  refine ⟨6 * B, min (1 / 8) (min δ ε), by linarith,
    ⟨lt_min (by norm_num) (lt_min hδ.1 hε), min_le_left _ _⟩, ?_⟩
  intro γ M hM hrot hγ l m L hlm hml hL q hq hqC R hR x
  have hγδε : γ ≤ min δ ε := hγ.trans (min_le_right _ _)
  have hγ₈ : γ ≤ 1 / 8 := hγ.trans (min_le_left _ _)
  have hγpos : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hsmall : M.gamma ≤ ε := hM.1.trans_le (hγδε.trans (min_le_right _ _))
  have hσ : (Annealed.sigmaBar M l : ℝ) ≤ 6 * (Annealed.sigmaBar M (m - 1) : ℝ) := by
    have hml' : m - 1 ≤ l := by omega
    obtain ⟨_, _, hs, _⟩ := hsigma M hM.2.1 hsmall (m - 1) l hml'
    have hgap : ((l : ℝ) - ((m - 1 : ℤ) : ℝ)) ≤ 1 := by
      exact_mod_cast (show l - (m - 1) ≤ 1 by omega)
    have hpow : (3 : ℝ) ^ (M.gamma * ((l : ℝ) - ((m - 1 : ℤ) : ℝ))) ≤ 3 := by
      conv_rhs => rw [← Real.rpow_one (3 : ℝ)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [hM.1]
      exact (mul_le_mul_of_nonneg_left hgap hγpos.le).trans (by linarith)
    have hsig := (Annealed.sigmaBar M (m - 1)).2.le
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
      (by norm_num : (0 : ℝ) ≤ 4)) hsig
    linarith only [hs, hmul]
  have hqB : q ≤ (B * γ)⁻¹ := hqC.trans
    (inv_anti₀ (mul_pos (zero_lt_one.trans_le hB) hγpos)
      (mul_le_mul_of_nonneg_right (by linarith) hγpos.le))
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hmain := hmoment γ M hM hrot (hγδε.trans (min_le_left _ _)) m (1 / 8)
    ⟨hγ₈, by norm_num⟩ q hq hqB R hR x
  let X := fun ω ↦ ⨆ j : {j : ℤ // m - 1 ≤ j},
    ENNReal.ofReal ((Annealed.sigmaBar M (m - 1) : ℝ) *
      (lowerEllipticity (1 / 8) (.finite 2) R x m (coeffField M.nu j ω))⁻¹)
  have hdom (ω) : ENNReal.ofReal ((Annealed.sigmaBar M l : ℝ) *
      (lowerEllipticity (1 / 8) (.finite 2) R x m (coeffField M.nu L ω))⁻¹) ≤ 6 * X ω := by
    let a : CoeffField d := coeffField M.nu L ω
    have ha : 0 ≤ lowerEllipticity (1 / 8) (.finite 2) R x m a := by
      unfold lowerEllipticity
      exact lambdaSq_nonneg _ _ (by norm_num) (by norm_num)
    calc
      _ ≤ ENNReal.ofReal (6 * ((Annealed.sigmaBar M (m - 1) : ℝ) *
          (lowerEllipticity (1 / 8) (.finite 2) R x m a)⁻¹)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hσ (inv_nonneg.mpr ha)
      _ ≤ 6 * X ω := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        exact mul_le_mul_right (le_iSup (fun j : {j : ℤ // m - 1 ≤ j} ↦
          ENNReal.ofReal ((Annealed.sigmaBar M (m - 1) : ℝ) *
            (lowerEllipticity (1 / 8) (.finite 2) R x m (coeffField M.nu j ω))⁻¹))
          ⟨L, by omega⟩) _
  calc
    _ ≤ ∫⁻ ω, (6 * X ω) ^ q ∂M.P.toMeasure :=
      lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hdom ω) hq₀
    _ ≤ ENNReal.ofReal (6 * B) ^ q := by
      rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 6 by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.mul_rpow_of_nonneg _ _ hq₀]
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq₀]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq₀ ENNReal.ofNat_ne_top)]
      exact mul_le_mul_right hmain _

end AnomalousScaling.Root
