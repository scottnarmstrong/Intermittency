module

public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import ScalarMultifractal.Dimension.Local.Setting.Objects
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Weighted.Shells.Tails
import IntermittentField.Exponents.Projections.ShellWeights
import ScalarMultifractal.Thin.Block.Shells

/-! # The shells above a window (Section 14.1, Step 2c, test (ii))

Source: `sections/14b-one.tex:76`. The shells above the scale `w = r - s₀` of a window of `Q` are
split at the scale `r + 2`. The `s₀ + 2` shells below it are read around the window, and the shells
above it on `9Q`, where they are the shell size of the exceptional cells of Section 5. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Weighted IntermittentField
open ScalarMultifractal.Dimension.Local
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ}

/-- The size on a smaller set at a smaller scale. -/
private theorem skewSize_le_of_subset {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') {w m : ℤ} (hwm : w ≤ m)
    {W V : Set (Vec d)} (hWV : W ⊆ V) (K : Vec d → Mat d) :
    skewSize σ w W K ≤ ENNReal.ofReal (σ⁻¹ * σ') * skewSize σ' m V K := by
  have hμ : volume.restrict W ≤ volume.restrict V := Measure.restrict_mono hWV le_rfl
  unfold skewSize
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel_right₀ hσ'.ne']
  gcongr ENNReal.ofReal σ⁻¹ * (ENNReal.ofReal ?_ * ?_ + ENNReal.ofReal ?_ * ?_)
  · exact zpow_le_zpow_right₀ (by norm_num) hwm
  · exact essSup_mono_measure' hμ
  · exact zpow_le_zpow_right₀ (by norm_num) (by lia)
  · exact essSup_mono_measure' hμ

/-- **The size of the shells above a window.** -/
theorem skewSize_window_le [NeZero d] (M : ABKModel d) {γ : ℝ} {q : Vec d} {r : ℤ} (hr : r + 2 ≤ 0)
    (V : Root.Window d) (hrot : V.rot = 1) (hV : V.scale ≤ r + 2)
    (hsub : cube V.centre V.scale ⊆ cube q (r + 2)) (ω : ℤ → ShellField d) :
    skewSize (sigmaBar M V.scale) V.scale (cube V.centre V.scale) (shellBand ω V.scale 0) ≤
      ENNReal.ofReal ((sigmaBar M V.scale : ℝ)⁻¹ * (3 : ℝ) ^ (γ * V.scale) *
        (windowShellSum γ (r + 2) V ω +
          (3 : ℝ) ^ (γ * ((r + 2 : ℤ) - V.scale)) * upperShellSize γ q r ω)) := by
  have hσ : 0 < sigmaBar M V.scale := (Annealed.sigmaBar M V.scale).2
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have hW := cube_isDomain V.centre V.scale
  have hQ := cube_isDomain q (r + 2)
  have hsplit : shellBand ω V.scale 0 = fun x ↦ shellBand ω V.scale (r + 2) x + shellBand ω (r + 2) 0 x :=
    funext fun x ↦ (sub_add_sub_cancel' _ _ _).symm
  have hlow : skewSize (sigmaBar M V.scale) V.scale (cube V.centre V.scale)
      (shellBand ω V.scale (r + 2)) ≤ ENNReal.ofReal ((sigmaBar M V.scale : ℝ)⁻¹ *
        (3 : ℝ) ^ (γ * V.scale) * windowShellSum γ (r + 2) V ω) := by
    refine (exproj_skewSize_discount_le hσ γ hV hW.1.measurableSet hW.2.1
      (compare_cube_domain V.centre V.scale).1.convex ω).trans (ENNReal.ofReal_le_ofReal ?_)
    have hnb : cube V.centre V.scale ⊆ V.nbhd (Root.rhoC d + 3) := fun y hy ↦ by
      refine ⟨y, ?_, ?_⟩
      · rw [Root.Window.carrier, hrot]
        exact compare_rotCube_one V.centre V.scale ▸ hy
      · have h0 : vecNorm (y - y) = 0 := by simp [vecNorm]
        have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d))
        have : (0 : ℝ) ≤ Root.rho2 d := by unfold Root.rho2; positivity
        have hr : (0 : ℝ) < Root.rhoC d + 3 := by unfold Root.rhoC; linarith only [this]
        rw [h0]
        positivity
    have hS (f : Vec d → ℝ) (hf : Continuous f) (h0 : ∀ y, 0 ≤ f y) :
        sSup (f '' cube V.centre V.scale) ≤ sSup (f '' V.nbhd (Root.rhoC d + 3)) :=
      Real.sSup_le (fun _ ⟨y, hy, h⟩ ↦ h ▸ le_csSup (bddAbove_image_nbhd hf _ _)
        (Set.mem_image_of_mem _ (hnb hy))) (Real.sSup_nonneg fun _ ⟨y, _, h⟩ ↦ h ▸ h0 y)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
    rw [neg_mul, Int.cast_sub]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hS _ ?_ (fun _ ↦ matrixDerivativeNorm_nonneg _)) (by positivity))
      (mul_le_mul_of_nonneg_left (hS _ ?_ (fun _ ↦ matrixSecondDerivativeNorm_nonneg _))
        (by positivity))) (by positivity)) (by positivity)
    · exact matrixDerivativeNorm_continuous.comp (ω k).deriv.continuous
    · exact matrixSecondDerivativeNorm_continuous.comp (ω k).secondDeriv.continuous
  have hfin : skewSize ((3 : ℝ) ^ (γ * ((r + 2 : ℤ) : ℝ))) (r + 2) (cube q (r + 2))
      (shellBand ω (r + 2) 0) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (exproj_skewSize_discount_le (by positivity) γ hr
      hQ.1.measurableSet hQ.2.1 (compare_cube_domain q (r + 2)).1.convex ω)
  have hhigh : skewSize (sigmaBar M V.scale) V.scale (cube V.centre V.scale)
      (shellBand ω (r + 2) 0) ≤ ENNReal.ofReal ((sigmaBar M V.scale : ℝ)⁻¹ *
        (3 : ℝ) ^ (γ * V.scale) * ((3 : ℝ) ^ (γ * ((r + 2 : ℤ) - V.scale)) * upperShellSize γ q r ω)) := by
    refine (skewSize_le_of_subset hσ (by positivity : 0 < (3 : ℝ) ^ (γ * ((r + 2 : ℤ) : ℝ))) hV hsub _).trans ?_
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (3 : ℝ) ^ (γ * ((r + 2 : ℤ) : ℝ)) =
        3 ^ (γ * V.scale) * 3 ^ (γ * ((r + 2 : ℤ) - V.scale)) := by
      rw [← Real.rpow_add three_pos]; congr 1; ring
    rw [upperShellSize, h1, mul_assoc _ (_ * _), mul_assoc _ (_ ^ (_ * (V.scale : ℝ))), mul_assoc, ← h1]
    gcongr
    exact le_mul_of_one_le_left ENNReal.toReal_nonneg (Real.one_le_rpow hd1 (by norm_num))
  rw [hsplit]
  refine (Thin.Block.skewSize_add_le (Thin.Block.contDiff_band ω _ _) (Thin.Block.contDiff_band ω _ _)).trans
    ((add_le_add hlow hhigh).trans_eq ?_)
  rw [← ENNReal.ofReal_add, ← mul_add]
  · exact mul_nonneg (by positivity) (windowShellSum_nonneg _ _ _ _)
  · have := upperShellSize_nonneg γ q r ω
    positivity

end ScalarMultifractal.One.Blocks
