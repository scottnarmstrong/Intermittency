module

public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Root.Moments.Centre
public import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.Root.ExpB.Ellipticity
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Localization

/-! # Inverse ellipticity at and above the root (07:338) -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

/-- The square-root cost at level (l) is bounded by the shifted error on a cube
of scale (l+1), with the comparator at the cube's own scale. -/
theorem root_inverseEllipticity_sqrt_le_error {d : ℕ} [NeZero d] (M : ABKModel d)
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (l L : ℤ)
    (hσ : (Annealed.sigmaBar M l : ℝ) ≤ 2 * Annealed.sigmaBar M (l + 1))
    (ω : ℤ → ShellField d) :
    (ENNReal.ofReal ((Annealed.sigmaBar M l : ℝ) *
      (lowerEllipticity (1 / 8) (.finite 2) R x (l + 1) (coeffField M.nu L ω))⁻¹)) ^
        (1 / 2 : ℝ) ≤
      2 + 2 * ENNReal.ofReal (homogErrorS (1 / 8) R x (l + 1)
        (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu R x (l + 1) L ω)
        (Annealed.sigmaBar M (l + 1))) := by
  let a := coeffField M.nu L ω
  let H := rootCutoffShift M.nu R x (l + 1) L ω
  let σ : ℝ := Annealed.sigmaBar M (l + 1)
  let A := (lowerEllipticity (1 / 8) (.finite 2) R x (l + 1) a)⁻¹
  let e := homogErrorS (1 / 8) R x (l + 1) (fun z ↦ a z - H) σ
  have ha := coeffField_isUniformlyElliptic M.nu_pos L ω (rotCube_isDomain hR x (l + 1)).2.1
  have h := e_root_lambda hR ha (rootCutoffShift_isSkew M.nu R x (l + 1) L ω)
    (σ := σ) (Annealed.sigmaBar M (l + 1)).2
  have hA : 0 ≤ A := by
    apply inv_nonneg.mpr
    unfold lowerEllipticity
    exact lambdaSq_nonneg _ _ (by norm_num) (by norm_num)
  have he : 0 ≤ e := homogErrorS_nonneg (by norm_num) ..
  have hcost : (Annealed.sigmaBar M l : ℝ) * A ≤ (2 + 2 * e) ^ 2 := by
    have hmono := mul_le_mul_of_nonneg_right hσ hA
    have hbound : σ * A ≤ 2 * (1 + e) ^ 2 := h.1.le.trans h.2
    change (Annealed.sigmaBar M l : ℝ) * A ≤ 2 * σ * A at hmono
    nlinarith only [hmono, hbound]
  change ENNReal.ofReal ((Annealed.sigmaBar M l : ℝ) * A) ^ (1 / 2 : ℝ) ≤
    2 + 2 * ENNReal.ofReal e
  rw [ENNReal.ofReal_rpow_of_nonneg (p := (1 / 2 : ℝ)) (mul_nonneg (Annealed.sigmaBar M l).2.le hA)
    (by norm_num), ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left (by positivity)).2 hcost)

end AnomalousScaling.Root
