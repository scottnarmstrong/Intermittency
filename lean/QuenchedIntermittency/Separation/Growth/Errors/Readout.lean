module

public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Model.Core.Cubes
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Fresh.Inner.Dilation
import QuenchedIntermittency.Separation.DirField.Limit
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import AnomalousScaling.Frozen.eq_affineSlope_iff

/-! # Transport of the readouts in Lemma 10.2 to the active-shell cube -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support AnomalousScaling
open scoped Pointwise

namespace QuenchedIntermittency.Separation

/-- Dilating the observation cube by (3^k) and its function by
(eta 3^k) multiplies the affine slope, scaled excess and scaled
oscillation by (eta). The functions are compared on the smaller cube
after composing the physical function with the dilation. -/
theorem qigrowA_scaled_readout {d : ℕ} (l k : ℤ) {η : ℝ} (hη : 0 < η) :
    let U := cube (0 : Vec d) l
    let V := cube (0 : Vec d) (l + k)
    ∀ {f g : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict V)),
      (∀ᵐ x ∂volume.restrict U, g ((3 : ℝ) ^ k • x) = (η * (3 : ℝ) ^ k) * f x) →
      affineSlope V (cube_isDomain (0 : Vec d) (l + k)) (hg.toLp g) =
        η • affineSlope U (cube_isDomain (0 : Vec d) l) (hf.toLp f) ∧
      affineExcessScaled (l + k) V g = η * affineExcessScaled l U f ∧
      cubeOscillation V (l + k) g = η * cubeOscillation U l f := by
  intro U V f g hf hg hfg
  let r := (3 : ℝ) ^ k
  let a := η * r
  have hr : 0 < r := zpow_pos three_pos _
  have ha : 0 < a := mul_pos hη hr
  have hV : V = r • U := Fresh.zero_cube_dilation l k
  have hnorm (p q : Vec d → ℝ) (hpq : ∀ᵐ x ∂volume.restrict U, q (r • x) = a * p x) :
      normalizedL2On V q = a * normalizedL2On U p := by
    have hh : normalizedL2On V q = normalizedL2On U (fun x ↦ a * p x) := by
      unfold normalizedL2On
      rw [hV, Book.Ch01.volumeAverage_smul_set_comp_smul_of_pos hr]
      congr 1
      unfold volumeAverage
      rw [integral_congr_ae (hpq.mono fun x hx ↦ congrArg (· ^ (2 : ℕ)) hx)]
    rw [hh, normalizedL2On_const_mul, abs_of_pos ha]
  have hscale : (3 : ℝ) ^ (-(l + k)) * a = η * (3 : ℝ) ^ (-l) := by
    rw [neg_add, zpow_add₀ three_ne_zero, show (3 : ℝ) ^ (-k) = r⁻¹ from zpow_neg _ _]
    change (3 : ℝ) ^ (-l) * r⁻¹ * (η * r) = _
    field_simp
  have hdist (p q : Vec d → ℝ) (hpq : ∀ᵐ x ∂volume.restrict U, q (r • x) = a * p x)
      (c : ℝ) (ξ : Vec d) :
      affineDistOn V q (a * c) (η • ξ) = a * affineDistOn U p c ξ := by
    apply hnorm
    filter_upwards [hpq] with x hx
    rw [hx, affineEval, affineEval, vecDot_smul_left, vecDot_smul_right]
    dsimp only [a]
    ring
  have hraw (p q : Vec d → ℝ) (hpq : ∀ᵐ x ∂volume.restrict U, q (r • x) = a * p x) :
      affineExcessRaw V q = a * affineExcessRaw U p := by
    refine le_antisymm ?_ ?_
    · rw [mul_comm a]
      apply (div_le_iff₀ ha).mp
      apply le_csInf (affineDistSet_nonempty U p)
      rintro z ⟨⟨c, ξ⟩, rfl⟩
      change affineExcessRaw V q / a ≤ affineDistOn U p c ξ
      rw [div_le_iff₀ ha, mul_comm _ a, ← hdist p q hpq]
      exact affineExcessRaw_le_affineDistOn V q _ _
    · apply le_csInf (affineDistSet_nonempty V q)
      rintro z ⟨⟨c, ξ⟩, rfl⟩
      change a * affineExcessRaw U p ≤ affineDistOn V q c ξ
      have hc : a * (a⁻¹ * c) = c := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
      have hξ : η • (η⁻¹ • ξ) = ξ := smul_inv_smul₀ hη.ne' ξ
      rw [← hc, ← hξ, hdist p q hpq]
      exact mul_le_mul_of_nonneg_left (affineExcessRaw_le_affineDistOn U p _ _) ha.le
  have hqmp : Measure.QuasiMeasurePreserving (fun x : Vec d ↦ r • x)
      (volume.restrict U) (volume.restrict V) :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) hr.ne').restrict
      (hV ▸ fun _ hx ↦ Set.smul_mem_smul_set hx)
  have hLp : ∀ᵐ x ∂volume.restrict U, (hg.toLp g) (r • x) = a * (hf.toLp f) x := by
    filter_upwards [hqmp.ae hg.coeFn_toLp, hf.coeFn_toLp, hfg] with x hx hy hz
    rw [hx, hy, hz]
  have hUdom := cube_isDomain (0 : Vec d) l
  have hVdom := cube_isDomain (0 : Vec d) (l + k)
  let ξ := affineSlope U hUdom (hf.toLp f)
  obtain ⟨c, hmin⟩ := (eq_affineSlope_iff U hUdom (hf.toLp f) ξ).mp rfl
  refine ⟨((eq_affineSlope_iff V hVdom (hg.toLp g) (η • ξ)).mpr
    ⟨a * c, ?_⟩).symm, ?_, ?_⟩
  · change affineDistOn V (hg.toLp g) (a * c) (η • ξ) = affineExcessRaw V (hg.toLp g)
    rw [hdist _ _ hLp, hraw _ _ hLp, hmin]
  · unfold affineExcessScaled
    rw [hraw f g hfg, ← mul_assoc, hscale, mul_assoc]
  · have hmean : volumeAverage V g = a * volumeAverage U f := by
      rw [hV, Book.Ch01.volumeAverage_smul_set_comp_smul_of_pos hr]
      unfold volumeAverage
      rw [integral_congr_ae hfg, integral_const_mul]
      ring
    unfold cubeOscillation
    rw [hnorm (fun x ↦ f x - volumeAverage U f) (fun x ↦ g x - volumeAverage V g) ?_,
      ← mul_assoc, hscale, mul_assoc]
    filter_upwards [hfg] with x hx
    rw [hmean, hx, mul_sub]

end QuenchedIntermittency.Separation
