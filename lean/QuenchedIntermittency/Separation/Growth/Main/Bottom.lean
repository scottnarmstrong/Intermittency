module

public import QuenchedIntermittency.Separation.Growth.Errors.Coefficients
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Prelim.Compare.FaceGeometry
import QuenchedIntermittency.Separation.Growth.Main.AffineReadout
import QuenchedIntermittency.Separation.Growth.Errors.Active
import QuenchedIntermittency.Separation.Growth.Errors.Affine
import QuenchedIntermittency.Separation.Growth.Errors.Regularity
import IntermittentField.Exponents.Second.Step
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-! # The shifted solution at the bottom observation cube -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.TwoLevel
open scoped ENNReal

namespace QuenchedIntermittency.Separation

/-- Step 5 of Proposition 10.3. In the bottom cone, the small excess on the
parent cube and the two centered coefficient errors control the mean gradient
on the inner cell. -/
theorem qigrowC_bottom_readout (d : ℕ) [NeZero d] (D : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d)
      (γ K : ℝ) (f : ShellField d) (I : Finset ℤ) (m l n : ℤ)
      (hl : l + 2 ≤ m) (hD : l - D ≤ n) (hn : n < l)
      (u : H1Function (cube (0 : Vec d) m)),
      IsDivFormWeakSolutionOn (fun x ↦ coeffField M.nu m ω x + qigrowA_shiftSum γ f K I x)
        (cube 0 m) u 0 →
      sigmaBar M (l + 2) ≤ 2 * sigmaBar M l →
      qigrowA_error M ω m l γ f K I ≤ 1 / 4 →
      qigrowA_error M ω m (l + 2) γ f K I ≤ 1 / 4 →
      let v := u.restrict (cube_isDomain 0 l).1 (compare_cube_mono 0 (show l ≤ m by omega))
      let ξ := affineSlope (cube 0 l) (cube_isDomain 0 l) (v.memL2.toLp v.toFun)
      let a := ξ 0
      ∀ X : ℝ, 0 ≤ X → X ≤ 1 → 0 < a → vecNorm (ξ - a • basisVec 0) ≤ a / 4 →
      affineExcessScaled (l + 2) (cube 0 (l + 2)) u.toFun / a ≤ X →
      vecNorm (volumeAverageVec (cube 0 n) u.grad - ξ) ≤ C * X ^ (1 / 4 : ℝ) * a := by
  obtain ⟨C, hC, hread⟩ := qigrowC_affine_readout d D
  obtain ⟨A, hA, hosc⟩ := qigrowA_parent_oscillation d
  obtain ⟨F, hF, hfrac⟩ := qigrowA_fractional d (t := 2 / 3) (by norm_num) (by norm_num)
  let R := 9 * Real.sqrt ((9 : ℝ) ^ d)
  let B := max R (max (5 / 4 : ℝ) (F * A))
  have hB : 0 < B := (by norm_num : (0 : ℝ) < 5 / 4).trans_le
    ((le_max_left ..).trans (le_max_right ..))
  refine ⟨C * B, mul_pos hC hB, ?_⟩
  intro M ω γ K f I m l n hl hD hn u hu hratio he₁ he₂ v ξ a X hX₀ hX₁ ha hcone hE
  let U := cube (0 : Vec d) (l + 2)
  let W := cube (0 : Vec d) l
  let up := u.restrict (cube_isDomain 0 (l + 2)).1 (compare_cube_mono 0 hl)
  let Afield (x : Vec d) := qibTilde M.nu ω m l x + qigrowA_shiftSum γ f K I x
  let e : Vec d := basisVec 0
  have he : vecNorm e = 1 := IntermittentField.extwo_vecNorm_single 0
  obtain ⟨hell, hweak, hsym, hcent⟩ := qigrowA_active_fields M ω m l hl γ K f I u hu
  obtain ⟨H, hH, heH⟩ := hcent l (by omega)
  obtain ⟨H', hH', heH'⟩ := hcent (l + 2) hl
  have hElt : affineExcessScaled (l + 2) U up.toFun ≤ a * X :=
    ((div_le_iff₀ ha).mp hE).trans_eq (mul_comm ..)
  have hEone : affineExcessScaled (l + 2) U up.toFun ≤ a :=
    hElt.trans (mul_le_of_le_one_right ha.le hX₁)
  have hM : cubeOscillation U (l + 2) up.toFun ≤ A * a := by
    have hh := hosc (0 : Vec d) l up e he
    change 0 < vecDot e ξ → vecNorm (ξ - vecDot e ξ • e) ≤ vecDot e ξ / 4 →
      affineExcessScaled (l + 2) U up.toFun ≤ vecDot e ξ → _ at hh
    simp only [e, vecDot_basisVec_left] at hh
    exact hh ha hcone hEone
  have hErr₁ : homogErrorS (1 / 64) 1 0 l (fun x ↦ Afield x - H) (sigmaBar M l) ≤ 1 := by
    rw [heH]
    exact he₁.trans (by norm_num)
  have hErr₂ : homogErrorS (1 / 64) 1 0 (l + 2) (fun x ↦ Afield x - H') (sigmaBar M (l + 2)) ≤ 1 := by
    rw [heH']
    exact he₂.trans (by norm_num)
  have hlocal := hfrac (0 : Vec d) l Afield
  dsimp only at hlocal
  rw [compare_rotCube_one, compare_rotCube_one] at hlocal
  have hfrac' := hlocal hell M.nu M.nu_pos (.of_forall hsym) H H' hH hH'
    (sigmaBar M l) (sigmaBar M (l + 2)) (Annealed.sigmaBar M l).2
    (Annealed.sigmaBar M (l + 2)).2 hratio hErr₁ hErr₂ up hweak
  have hfrac'' : fracSeminorm (2 / 3) W (fun x ↦ Pi.single (0 : Fin d) (v.toFun x)) ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((1 / 3 : ℝ) * l) * (B * a)) := by
    change fracSeminorm (2 / 3) W (fun x ↦ Pi.single (0 : Fin d) (up.toFun x)) ≤ _
    refine hfrac'.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
    calc
      _ ≤ F * (3 : ℝ) ^ ((1 / 3 : ℝ) * l) * (A * a) := by
        exact mul_le_mul_of_nonneg_left hM (by positivity)
      _ = (3 : ℝ) ^ ((1 / 3 : ℝ) * l) * ((F * A) * a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) ha.le)
        (by positivity)
  have hsmall : affineExcessScaled l W v.toFun ≤ (B * a) * X := by
    have h := excess_le_of_subset_box (isBox_cube (0 : Vec d) (l + 2))
      (isBox_cube (0 : Vec d) l) (compare_cube_mono 0 (show l ≤ l + 2 by omega)) up.memL2
    have hvol : (volume U).toReal / (volume W).toReal = (9 : ℝ) ^ d := by
      change (volume (cube (0 : Vec d) (l + 2))).toReal / (volume (cube (0 : Vec d) l)).toReal = _
      rw [(compare_cube_domain 0 (l + 2)).2.2.2, (compare_cube_domain 0 l).2.2.2,
        zpow_add₀ three_ne_zero, mul_pow, mul_div_cancel_left₀ _ (by positivity)]
      norm_num
    change affineExcessScaled l W v.toFun ≤ _ at h
    change _ ≤ (3 : ℝ) ^ (l + 2 - l) * Real.sqrt ((volume U).toReal / (volume W).toReal) *
      affineExcessScaled (l + 2) U up.toFun at h
    rw [add_sub_cancel_left, hvol] at h
    have hmul := h.trans (mul_le_mul_of_nonneg_left hElt (by positivity))
    calc
      _ ≤ R * (a * X) := by simpa only [R, show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num] using hmul
      _ ≤ B * (a * X) := mul_le_mul_of_nonneg_right (le_max_left ..) (mul_nonneg ha.le hX₀)
      _ = _ := by ring
  have hξ : vecNorm ξ ≤ B * a := by
    have hh := chain_vecNorm_add_le (ξ - a • e) (a • e)
    rw [sub_add_cancel, chain_vecNorm_smul, abs_of_pos ha, he, mul_one] at hh
    have hle : vecNorm (ξ - a • e) ≤ a / 4 := hcone
    exact (show vecNorm ξ ≤ (5 / 4) * a by linarith only [hh, hle]).trans
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) ha.le)
  have h := hread l n hD hn v (B * a) X (mul_pos hB ha) hX₀ hX₁ hξ hsmall hfrac''
  exact h.trans_eq (by ring)

end QuenchedIntermittency.Separation
