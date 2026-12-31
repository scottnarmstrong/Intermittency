module

public import AnomalousScaling.Exports.ABKInputsP3
public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Perturb.CubeSmooth
import AnomalousScaling.Prelim.Perturb.SmoothGauge
import AnomalousScaling.Prelim.Perturb.SmoothTransport
import AnomalousScaling.Prelim.Perturb.UnitTransport
import AnomalousScaling.Prelim.Perturb.SizeBounds
import AnomalousScaling.Prelim.Perturb.ScaleGauges
import AnomalousScaling.Prelim.Perturb.Centering
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Frozen.rotCube_isDomain

/-!
# Sensitivity of the coarse lower ellipticity to a smooth skew perturbation (Lemma 7.2)

ABK Lemma 2.20, (2.116), with both indices `1/4` (exponent one), in the form needed for Lemma 7.2:
on a cube `Q = x + □_n`, for a uniformly elliptic `a` and a smooth skew field `K` on `Q` of size
`H = σ ‖K‖_{(n)} = 3^n ‖∇K‖ + 3^{2n} ‖∇²K‖` (AZ `skewSize`),
`λ^{-1}(a + K) ≤ 6 (1 + C H λ^{-1}(a)) λ^{-1}(a)`, `λ^{-1} = λ^{-1}_{1/4,2}(Q; ·)`.  The
perturbation is centred by its mean on `Q` (a constant skew matrix does not change `λ`), the
fields are pulled back to the unit cube, and the sensitivity is applied there.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Section24
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem ivcoarse_lambda_perturb [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : Vec d} {n : ℤ} {a : CoeffField d},
      IsUniformlyElliptic (cube x n) a → ∀ {K : Vec d → Mat d}, IsSkewW2Infty (cube x n) K →
      ∀ {σ : ℝ}, 0 < σ → 0 < lowerEllipticity (1 / 4) (.finite 2) 1 x n a ∧
      (lowerEllipticity (1 / 4) (.finite 2) 1 x n (fun y ↦ a y + K y))⁻¹ ≤
        6 * (1 + C * (σ * (skewSize σ n (cube x n) K).toReal) *
          (lowerEllipticity (1 / 4) (.finite 2) 1 x n a)⁻¹) *
          (lowerEllipticity (1 / 4) (.finite 2) 1 x n a)⁻¹ := by
  obtain ⟨C, hC, hL⟩ := Algsuperdiff.Frozen.Section24.lambda_sensitivity_unconditional hd
  refine ⟨C, hC, ?_⟩
  intro x n a ha₀ K hK₀ σ hσ
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hQ1 : rotCube (1 : Mat d) x n = cube x n := compare_rotCube_one x n
  rw [← hQ1] at ha₀ hK₀ ⊢
  have hU := rotCube_isDomain hR x n
  obtain ⟨hfin, D, T, hD0, hT0, hD, hT, hsum⟩ := perturb_skewSize_bounds hU.1 hU.2.1 hK₀ hσ n
  have hvol : 0 < (volume (rotCube (1 : Mat d) x n)).toReal :=
    ENNReal.toReal_pos (hU.1.measure_pos volume hU.2.2).ne' hU.2.1.measure_lt_top.ne
  obtain ⟨hH, hM⟩ := perturb_center_matrixNorm_le (isOpenBoundedConvexDomain_rotCube hR x n).2.2
    hU.1.measurableSet hvol subset_rfl hK₀ (perturb_derivative_le_on hU.1 hK₀ hD)
    (fun _ hv _ hw ↦ perturb_rotCube_dist_le hR hv hw)
  obtain ⟨y₀, hy₀⟩ := hU.2.2
  have hM0 := (matrixNorm_nonneg _).trans (hM y₀ hy₀)
  obtain ⟨h, hh1, hg, -, -⟩ := exists_perturb_unit_gauges hU.1 hK₀ hR subset_rfl hH hD0 hT0 hM0 hD hT hM
  obtain ⟨b, hb1, -, hLam, -⟩ := exists_unitCube_coeffOn_rotCube hR ha₀
  have ha' := perturb_elliptic_add hU.1.measurableSet ha₀ hK₀ hH hM
  obtain ⟨b', hb1', -, hLam', -⟩ := exists_unitCube_coeffOn_rotCube hR ha'
  have hae : CoeffOn.AEEq b' (perturbCoeffOn _ b h.toLInfSkewMatrixFieldOn 1) :=
    hb1'.trans (perturb_unit_add_aeeq hb1 hh1).symm
  have hshift : lowerEllipticity (1 / 4) (.finite 2) 1 x n (fun y ↦ a y + K y) =
      lowerEllipticity (1 / 4) (.finite 2) 1 x n (fun y ↦ a y + (K y - volumeAverageMat (rotCube (1 : Mat d) x n) K)) := by
    rw [← lowerEllipticity_add_constant_skew hR ha' hH (1 / 4)]
    congr 1
    funext y
    abel
  have hadm : (Book.Ch02.MultiscaleExponent.finite 2).IsAdmissible := by
    norm_num [Book.Ch02.MultiscaleExponent.IsAdmissible]
  have key := hL b h (1 / 4) (1 / 4) (.finite 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hadm
  have hexp : 2 * (1 / 4 : ℝ) / (1 - 2 * (1 / 4)) = 1 := by norm_num
  rw [hexp, show ∀ y : ℝ, y.rpow 1 = y from Real.rpow_one, ← (hLam' _ _).trans (Algsuperdiff.Section24.Sensitivity.Provider.Lambda.unitCubeLambda_eq_of_aeeq _ _ hae), ← hLam] at key
  rw [hshift]
  have hpos : 0 < unitCubeLambda (1 / 4) (.finite 2) b :=
    Algsuperdiff.Section24.Sensitivity.Provider.Lambda.unitCubeLambda_pos b (by norm_num) hadm
  refine ⟨by rw [hLam]; exact hpos, key.trans ?_⟩
  rw [hLam] at *
  have hgrad : h.gradientW1Infinity ≤ σ * (skewSize σ n (rotCube (1 : Mat d) x n) K).toReal := by
    rw [← hsum]
    refine hg.trans (max_le ?_ ?_)
    · nlinarith [mul_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) n) hD0]
    · nlinarith [mul_nonneg (pow_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) n) 2) hT0,
        mul_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) n) hD0]
  gcongr
end IntermittentField
