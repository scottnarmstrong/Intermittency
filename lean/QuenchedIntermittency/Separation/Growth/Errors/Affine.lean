module

public import QuenchedIntermittency.Separation.DirMain.Projection
public import AnomalousScaling.Exports.HarmonicP3
public import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import LagrangianIntermittency.Affine.Harmonic.Interior

/-!
# Affine fits for one step of the growth argument

The parent oscillation bound under (H_j) and the interior harmonic readout
in Step 2 of Proposition 10.3 (`08-separation.tex:97,101`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.Separation

/-- Under the slope cone and excess bounds of (H_j), the oscillation on
the enlarged observation cube is at most a dimensional multiple of the
longitudinal slope on the observation cube. -/
theorem qigrowA_parent_oscillation (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (l : ℤ)
      (u : H1Function (cube x (l + 2))) (e : Vec d), vecNorm e = 1 →
      let W := cube x l
      let V := cube x (l + 2)
      let v := u.restrict (cube_isDomain x l).1 (compare_cube_mono x (show l ≤ l + 2 by omega))
      let ξ := affineSlope W (cube_isDomain x l) (v.memL2.toLp v.toFun)
      let a := vecDot e ξ
      0 < a → vecNorm (ξ - a • e) ≤ a / 4 → affineExcessScaled (l + 2) V u.toFun ≤ a →
      cubeOscillation V (l + 2) u.toFun ≤ C * a := by
  let P := 126 * Real.sqrt ((9 : ℝ) ^ d)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  refine ⟨P + 3, by linarith only [hP], ?_⟩
  intro x l u e he W V v ξ a ha hcone hE
  let ζ := affineSlope V (cube_isDomain x (l + 2)) (u.memL2.toLp u.toFun)
  let E := affineExcessScaled (l + 2) V u.toFun
  have hE₀ : 0 ≤ E := mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)
  have hξ : vecNorm ξ ≤ (5 / 4 : ℝ) * a := by
    have hh := chain_vecNorm_add_le (ξ - a • e) (a • e)
    rw [sub_add_cancel, chain_vecNorm_smul, abs_of_pos ha, he, mul_one] at hh
    linarith only [hh, hcone]
  obtain ⟨c, hc⟩ := affineMinimizer_toLp (cube_isDomain x (l + 2)) u.memL2
  obtain ⟨c', hc'⟩ := affineMinimizer_toLp (cube_isDomain x l) v.memL2
  have hs := vecNorm_slope_sub_le_of_subset_box (isBox_cube x (l + 2)) (isBox_cube x l)
    (compare_cube_mono x (by omega)) u.memL2 hc hc'
  have hvol : (volume V).toReal / (volume W).toReal = (9 : ℝ) ^ d := by
    change (volume (cube x (l + 2))).toReal / (volume (cube x l)).toReal = _
    rw [(compare_cube_domain x (l + 2)).2.2.2, (compare_cube_domain x l).2.2.2,
      zpow_add₀ three_ne_zero, mul_pow, mul_div_cancel_left₀ _ (by positivity)]
    norm_num
  have hdiff : vecNorm (ξ - ζ) ≤ P * E := by
    change vecNorm (ξ - ζ) ≤ _ * ((3 : ℝ) ^ (l + 2 - l) *
      Real.sqrt ((volume V).toReal / (volume W).toReal) * E) at hs
    rw [add_sub_cancel_left, hvol] at hs
    exact hs.trans_eq (by dsimp only [P]; norm_num; ring)
  have hζ : vecNorm ζ ≤ P * a + (5 / 4 : ℝ) * a := by
    have hh := chain_vecNorm_add_le (ζ - ξ) ξ
    rw [sub_add_cancel, ← neg_sub, ← neg_one_smul ℝ (ξ - ζ), chain_vecNorm_smul,
      abs_neg, abs_one, one_mul] at hh
    exact hh.trans (add_le_add (hdiff.trans (mul_le_mul_of_nonneg_left hE hP)) hξ)
  have hpy := (two_pyth (isBox_cube x (l + 2)) u.memL2 hc).2
  rw [← vecNorm_sq_eq_vecNormSq] at hpy
  apply (sq_le_sq₀ (mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _))
    (mul_nonneg (by linarith only [hP] : 0 ≤ P + 3) ha.le)).mp
  calc
    _ ≤ E ^ 2 + vecNorm ζ ^ 2 / 12 := hpy
    _ ≤ a ^ 2 + (P * a + (5 / 4 : ℝ) * a) ^ 2 :=
      add_le_add (pow_le_pow_left₀ hE₀ hE 2) ((div_le_self (sq_nonneg _) (by norm_num)).trans
        (pow_le_pow_left₀ (vecNorm_nonneg _) hζ 2))
    _ ≤ _ := by
      have h := mul_nonneg hP ha.le
      nlinarith only [sq_nonneg a, mul_nonneg ha.le h]

/-- Restricting a harmonic remainder to a concentric interior cube bounds
its affine slope and excess by its oscillation on the original cube. -/
theorem qigrowA_harmonic_readout (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Vec d) (l r : ℤ) (hr : r ≤ l - 1)
      (u : H1Function (cube x l)),
      (∀ φ : H10Function (cube x l),
        ∫ p in cube x l, vecDot (u.grad p) (φ.toH1Function.grad p) = 0) →
      let V := cube x r
      let v := u.restrict (cube_isDomain x r).1 (compare_cube_mono x (show r ≤ l by omega))
      vecNorm (affineSlope V (cube_isDomain x r) (v.memL2.toLp v.toFun)) +
        affineExcessScaled r V v.toFun ≤ C * cubeOscillation (cube x l) l u.toFun := by
  obtain ⟨A, hA, hgrad⟩ := LagrangianIntermittency.Affine.affHarm_interior d
  obtain ⟨B, hB, hfit⟩ := qidirC_projection d
  refine ⟨B * A, mul_nonneg hB hA, ?_⟩
  intro x l r hr u hu V v
  obtain ⟨f, _, _, hEq, hbound, _⟩ := hgrad x l u hu
  have hsub : V ⊆ cube x (l - 1) := compare_cube_mono x hr
  have hg : ∀ᵐ p ∂volume.restrict V, ∀ k,
      |v.grad p k - (0 : Vec d) k| ≤ A * cubeOscillation (cube x l) l u.toFun := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hEq,
      ae_restrict_mem (cube_isDomain x r).1.measurableSet] with p hp hpV k
    change |u.grad p k - (0 : Vec d) k| ≤ _
    rw [Pi.zero_apply, sub_zero, ← hp k]
    exact hbound p (hsub hpV) k
  have hK := mul_nonneg hA (show 0 ≤ cubeOscillation (cube x l) l u.toFun from
    mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _))
  simpa only [sub_zero, mul_assoc] using hfit x r v 0 hK hg

end QuenchedIntermittency.Separation
