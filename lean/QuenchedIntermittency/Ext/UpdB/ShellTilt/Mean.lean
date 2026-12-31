module

public import QuenchedIntermittency.Ext.UpdB.ShellTilt.Law
public import QuenchedIntermittency.Frozen.Defs.integratedCovariance
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Covariance
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Field
import QuenchedIntermittency.Separation.CameronMartin.Shells

/-! # The mean of the tilted shell over the cell of a site

The estimate (e.bsD.mean) of Step D2(d) of `sections/13-bshells.tex` (lines 189–203):
`|∫_{C_z} 𝐟 - β σ₀² A_z| ≤ C₁ β³` for the mean field `𝐟` of the tilted law. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency.ShellTilt

variable {d : ℕ}

theorem integrableOn_entry_siteCell (f : ShellField d) (z : Fin d → ℤ) (a b : Fin d) :
    IntegrableOn (fun x ↦ f x a b) (siteCell z) :=
  (((ShellField.contDiff_two f).continuous.matrix_elem a b).continuousOn.integrableOn_compact
    (isCompact_closedBall (site z) _)).mono_set (siteCell_subset_closedBall z)

/-- **The mean estimate (e.bsD.mean).** There is `C₁(d)` such that for every law as in
Definition 2.1, every finite set `Z` of sites, admitted matrices `A_z` and `β ≤ 1/2`, the mean field
of the tilted law satisfies `|∫_{C_z} 𝐟 - β σ₀² A_z| ≤ C₁ β³` entry by entry, for `z ∈ Z`. -/
theorem exists_mean_estimate (d : ℕ) (hd : 2 ≤ d) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2), ∀ γ : ℝ, 0 < γ →
      γ ≤ 1 / 4 → ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
      let ρ := ShellField.zeroShellLaw M.P
      have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
      ∀ (Z : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Mat d), (∀ z ∈ Z, IsTiltMatrix (A z)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → ∀ z ∈ Z, ∀ a b : Fin d,
        |(∫ x in siteCell z, ∫ j : ShellField d, j x a b ∂shellTilt M β Z A) -
          β * integratedCovariance ρ hρ * A z a b| ≤ C₁ * β ^ 3 := by
  have hK := momentConst_pos
  let c : ℝ := (1 + 2 * momentConst) * (2 * momentConst + 2 * momentConst)
  have hc : 0 < c := by positivity
  refine ⟨c * (spacing d : ℝ) ^ d + 1, by positivity, ?_⟩
  intro cstar hcstar γ hγ hγ₁ M hM hRot ρ hρ Z A hA β hβ hβ₁ z hz a b
  have hs : PointRangeDependence M := hM.2.2
  have hX := measurable_siteObs (A z) z
  have hXe := lintegral_exp_siteObs_sq_le M (hA z hz) z
  obtain ⟨_, -, hfield⟩ := exists_meanField
  obtain ⟨f, hf, -⟩ := hfield d M hs Z A hA β hβ hβ₁
  obtain ⟨_, -, hcov⟩ := Separation.qicm_exists_field
  obtain ⟨g, hg, -⟩ := hcov d M (siteObs (A z) z) (memLp_two_of_exp_sq hX hXe).1
  have hpt : ∀ x ∈ siteCell z, ‖f x a b - β * g x a b‖ ≤ c * β ^ 3 := fun x hx ↦ by
    obtain ⟨hY, hY₂⟩ := memLp_two_of_exp_sq (ShellField.measurable_eval_entry x a b)
      (lintegral_exp_entry_sq_le M x a b)
    have h := abs_tilted_mean_sub_le hX hXe (integral_siteObs M (A z) z) hY (integral_entry M x a b)
      (integral_entry_mul_siteObs_sq M (A z) z x a b) hβ hβ₁
    rw [Real.norm_eq_abs, hf, hg, integral_entry_shellTilt_of_near hs hA hβ hβ₁ hz
      (norm_sub_site_le_of_mem_siteCell hx)]
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity))
    linarith
  have hσ := setIntegral_covariance_siteObs hd hcstar hγ hγ₁ hM hRot (hA z hz).1 z a b
  simp only [← hg] at hσ
  simp only [← hf]
  rw [mul_assoc, ← hσ, ← integral_const_mul, ← integral_sub (integrableOn_entry_siteCell f z a b)
    ((integrableOn_entry_siteCell g z a b).const_mul β), ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (volume_siteCell_lt_top z) hpt).trans ?_
  have hβ₃ : 0 ≤ β ^ 3 := by positivity
  calc c * β ^ 3 * volume.real (siteCell z) ≤ c * β ^ 3 * (spacing d : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left (volumeReal_siteCell_le z) (by positivity)
    _ ≤ (c * (spacing d : ℝ) ^ d + 1) * β ^ 3 := by linarith

end QuenchedIntermittency.ShellTilt
