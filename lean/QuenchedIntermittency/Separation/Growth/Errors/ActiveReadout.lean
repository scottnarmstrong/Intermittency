module

public import QuenchedIntermittency.Separation.Growth.Errors.InnerFit
public import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.Exports.LagrangianP2

/-! # The inner readout in Proposition 10.3, Step 2 -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.FirstOrder AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.Separation

private theorem qigrowA_volume_factor {d : ℕ} (l r : ℤ) :
    (volume (cube (0 : Vec d) l)).toReal / (volume (cube (0 : Vec d) r)).toReal =
      ((3 : ℝ) ^ (l - r)) ^ d := by
  rw [(compare_cube_domain (0 : Vec d) l).2.2.2,
    (compare_cube_domain (0 : Vec d) r).2.2.2, ← div_pow, zpow_sub₀ three_ne_zero]

/-- The harmonic contribution costs a dimensional multiple of the parent
excess, the active Poisson oscillation, and the comparison remainder.
Only the direct restriction of the remainder incurs the inner volume cost. -/
theorem qigrowA_active_readout (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (l r : ℤ) (hr : r ≤ l - 1),
      let U := cube (0 : Vec d) (l + 2)
      let W := cube (0 : Vec d) l
      let V := cube (0 : Vec d) r
      let subWU : W ⊆ U := compare_cube_mono 0 (by omega)
      let subVW : V ⊆ W := compare_cube_mono 0 (by omega)
      ∀ (u : H1Function U) (ell ψ h : H1Function W) (c : ℝ) (ξ b : Vec d),
        let v := u.restrict (cube_isDomain 0 l).1 subWU
        let restrictV (f : H1Function W) := f.restrict (cube_isDomain 0 r).1 subVW
        let fit (f : H1Function V) := affineSlope V (cube_isDomain 0 r) (f.memL2.toLp f.toFun)
        let R := v - ell - ψ - h
        let ε := (3 : ℝ) ^ (-l) * normalizedL2On W R.toFun
        ell.toFun = affineEval c ξ →
        IsAffineMinimizer W v.toFun c ξ →
        IsWeaklyHarmonicOn W h →
        vecNorm (fit (restrictV v) - (ξ + b)) + affineExcessScaled r V (restrictV v).toFun ≤
          (vecNorm (fit (restrictV ψ) - b) + affineExcessScaled r V (restrictV ψ).toFun) +
          C * (affineExcessScaled (l + 2) U u.toFun + cubeOscillation W l ψ.toFun) +
          (C + 15 * ((3 : ℝ) ^ (l - r) * Real.sqrt (((3 : ℝ) ^ (l - r)) ^ d))) * ε := by
  obtain ⟨H, hH, hread⟩ := qigrowA_harmonic_readout d
  let P := 9 * Real.sqrt ((9 : ℝ) ^ d)
  let C := 1 + H * (P + 1)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro l r hr U W V subWU subVW u ell ψ h c ξ b v restrictV fit R ε hell hmin hh
  have hV : 0 < (volume W).toReal := (isBox_cube (0 : Vec d) l).volume_toReal_pos
  have htop : volume W ≠ ⊤ := (cube_isDomain (0 : Vec d) l).2.1.measure_lt_top.ne
  have hvolpos : 0 < volume W := pos_iff_ne_zero.mpr fun hz ↦ hV.ne' (by rw [hz, ENNReal.toReal_zero])
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2 htop
  have hz : 0 ≤ (3 : ℝ) ^ (-l) := zpow_nonneg three_pos.le _
  have hosc (f : H1Function W) :
      cubeOscillation W l f.toFun ≤ (3 : ℝ) ^ (-l) * normalizedL2On W f.toFun := by
    apply mul_le_mul_of_nonneg_left _ hz
    simpa only [sub_zero] using normalizedL2On_sub_average_le_sub_const hvolpos htop
      (f.memL2.integrable one_le_two) f.memL2.integrable_sq 0
  have hvell : cubeOscillation W l (v - ell).toFun ≤ affineExcessScaled l W v.toFun := by
    refine (hosc (v - ell)).trans_eq ?_
    rw [H1Function.sub_toFun, hell]
    exact congrArg ((3 : ℝ) ^ (-l) * ·) hmin
  have hE := excess_le_of_subset_box (isBox_cube (0 : Vec d) (l + 2))
    (isBox_cube (0 : Vec d) l) subWU u.memL2
  rw [qigrowA_volume_factor, add_sub_cancel_left] at hE
  norm_num only [zpow_ofNat] at hE
  change affineExcessScaled l W v.toFun ≤ P * affineExcessScaled (l + 2) U u.toFun at hE
  have hfun : h.toFun = ((v - ell - ψ) - R).toFun := by
    rw [show v - ell - ψ - R = h by dsimp only [R]; abel]
  have hoscsub (f g : H1Function W) :
      cubeOscillation W l (f - g).toFun ≤ cubeOscillation W l f.toFun + cubeOscillation W l g.toFun :=
    by simpa only [H1Function.sub_toFun, Pi.sub_apply] using
      osa_cubeOscillation_sub_le 0 l f.memL2 g.memL2
  have hoscH : cubeOscillation W l h.toFun ≤
      P * affineExcessScaled (l + 2) U u.toFun + cubeOscillation W l ψ.toFun + ε := by
    rw [hfun]
    exact (hoscsub (v - ell - ψ) R).trans
      (add_le_add ((hoscsub (v - ell) ψ).trans (add_le_add (hvell.trans hE) le_rfl)) (hosc R))
  have hHfit := (hread 0 l r hr h hh).trans (mul_le_mul_of_nonneg_left hoscH hH)
  have hR := normalizedL2On_le_of_subset subVW hV
    (isBox_cube (0 : Vec d) r).volume_toReal_pos R.memL2.integrable_sq
  rw [qigrowA_volume_factor] at hR
  have hscale : (3 : ℝ) ^ (-r) = (3 : ℝ) ^ (l - r) * (3 : ℝ) ^ (-l) := by
    rw [← zpow_add₀ three_ne_zero, show l - r + -l = -r by omega]
  have hRV : (3 : ℝ) ^ (-r) * normalizedL2On V R.toFun ≤
      ((3 : ℝ) ^ (l - r) * Real.sqrt (((3 : ℝ) ^ (l - r)) ^ d)) * ε := by
    exact (mul_le_mul_of_nonneg_left hR (zpow_nonneg three_pos.le _)).trans_eq
      (by rw [hscale]; dsimp only [ε]; ring)
  have hf := qigrowA_inner_fit r (restrictV v) (restrictV ell) (restrictV ψ) (restrictV h) c ξ b hell
  change _ ≤ _ + _ + 15 * ((3 : ℝ) ^ (-r) * normalizedL2On V R.toFun) at hf
  have hE₀ : 0 ≤ affineExcessScaled (l + 2) U u.toFun :=
    mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)
  have hψ₀ : 0 ≤ cubeOscillation W l ψ.toFun := mul_nonneg hz (normalizedL2On_nonneg _ _)
  have hε₀ : 0 ≤ ε := mul_nonneg hz (normalizedL2On_nonneg _ _)
  have hC₁ : H * P ≤ C := by dsimp only [C]; linarith only [hH]
  have hC₂ : H ≤ C := by dsimp only [C]; linarith only [mul_nonneg hH hP]
  have hbudget := add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hC₁ hE₀) (mul_le_mul_of_nonneg_right hC₂ hψ₀))
    (mul_le_mul_of_nonneg_right hC₂ hε₀)
  exact hf.trans (by
    have hh := add_le_add hHfit (mul_le_mul_of_nonneg_left hRV (by norm_num : (0 : ℝ) ≤ 15))
    simp only [mul_add, ← mul_assoc] at hh hbudget ⊢
    linarith only [hh, hbudget])

end QuenchedIntermittency.Separation
