module

public import AZCondensed.Frozen.Defs.cube
public import Homogenization.CoarseGraining.Definitions
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The polynomial weight of the affine fit -/

public section

open Homogenization MeasureTheory
open scoped ENNReal Pointwise

namespace AZCondensed.Slopes

variable {d : ℕ}

/-- The affine-fit weight on the coordinate `l` of the cube `z + □_c`. -/
@[expose] noncomputable def affineFitWeight (z : Vec d) (c : ℤ) (l : Fin d) (x : Vec d) : ℝ :=
  6 * (1 / 4 - (3 : ℝ) ^ (-2 * c) * (x l - z l) ^ 2)

/-- The weighted matrix average `[V]` in the affine slope representation (the proof of Proposition
8.2). -/
@[expose] noncomputable def affineFitAverage (z : Vec d) (c : ℤ) (V : Vec d → Mat d) : Mat d :=
  fun l i ↦ volumeAverage (cube z c) (fun x ↦ affineFitWeight z c l x * V x l i)

private theorem integral_weight_interval (a s : ℝ) (hs : 0 < s) :
    ∫ t in Set.Ioo (a - s / 2) (a + s / 2),
      6 * (1 / 4 - (s ^ 2)⁻¹ * (t - a) ^ 2) = s := by
  let f : ℝ → ℝ := fun t ↦ 6 * (1 / 4 - (s ^ 2)⁻¹ * (t - a) ^ 2)
  let F : ℝ → ℝ := fun t ↦ 6 * ((t - a) / 4 - (s ^ 2)⁻¹ * (t - a) ^ 3 / 3)
  have hF (t : ℝ) : HasDerivAt F (f t) t := by
    have H := (hasDerivAt_id t).sub_const a
    convert (((H.div_const 4).sub (((H.pow 3).const_mul ((s ^ 2)⁻¹)).div_const 3)).const_mul 6) using 1 <;>
      simp [f, F]
    ring
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hab : a - s / 2 ≤ a + s / 2 := by linarith
  change ∫ t in Set.Ioo (a - s / 2) (a + s / 2), f t = s
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t) (hf.intervalIntegrable _ _)]
  dsimp [F]
  field_simp
  ring

/-- Proposition 8.2 (affine weight). The coordinate weight defining `[V]` is nonnegative, bounded by
`3/2`, and has cube mean one. -/
theorem affineFitWeight_normalized (z : Vec d) (c : ℤ) (l : Fin d) :
    (∀ x ∈ cube z c, 0 ≤ affineFitWeight z c l x ∧ affineFitWeight z c l x ≤ 3 / 2) ∧
    IntegrableOn (affineFitWeight z c l) (cube z c) ∧
    volumeAverage (cube z c) (affineFitWeight z c l) = 1 := by
  let s : ℝ := (3 : ℝ) ^ c
  have hs : 0 < s := zpow_pos (by norm_num) _
  let I : Fin d → Set ℝ := fun i ↦ Set.Ioo (z i - s / 2) (z i + s / 2)
  have hcube : cube z c = Set.univ.pi I := by
    ext x
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff, Set.mem_univ_pi]
    refine forall_congr' fun i ↦ ?_
    simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, I, Set.mem_Ioo, ← show (3 : ℝ) ^ c = s from rfl]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  have hpow : (3 : ℝ) ^ (-2 * c) = (s ^ 2)⁻¹ := by
    rw [show -2 * c = -(c * 2) by ring, zpow_neg, zpow_mul, zpow_ofNat]
  let f : ℝ → ℝ := fun t ↦ 6 * (1 / 4 - (s ^ 2)⁻¹ * (t - z l) ^ 2)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hweight (x : Vec d) : affineFitWeight z c l x = f (x l) := by
    rw [affineFitWeight, hpow]
  let μ : Fin d → Measure ℝ := fun i ↦ volume.restrict (I i)
  have (i : Fin d) : IsFiniteMeasure (μ i) := by
    dsimp [μ, I]
    infer_instance
  have hrestrict : (volume : Measure (Vec d)).restrict (cube z c) = Measure.pi μ := by
    rw [hcube]
    exact Measure.restrict_pi_pi _ I
  have hμ (i : Fin d) : μ i Set.univ = ENNReal.ofReal s := by
    change (volume.restrict (I i)) Set.univ = ENNReal.ofReal s
    rw [Measure.restrict_apply_univ]
    change volume (Set.Ioo (z i - s / 2) (z i + s / 2)) = ENNReal.ofReal s
    rw [Real.volume_Ioo]
    congr 1
    ring
  have hfi : Integrable f (μ l) := by
    exact (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hvol : (volume (cube z c)).toReal = s ^ d := by
    have he := congrArg (fun m : Measure (Vec d) ↦ m Set.univ) hrestrict
    rw [Measure.restrict_apply_univ, Measure.pi_univ] at he
    rw [he]
    simp only [hμ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hs.le]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [hcube, Set.mem_univ_pi] at hx
    obtain ⟨h₁, h₂⟩ := hx l
    change z l - s / 2 < x l at h₁
    change x l < z l + s / 2 at h₂
    have hsq : (x l - z l) ^ 2 ≤ (s / 2) ^ 2 := by
      apply sq_le_sq' <;> linarith
    have hfrac : (s ^ 2)⁻¹ * (x l - z l) ^ 2 ≤ 1 / 4 := by
      rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith only [hsq]
    rw [hweight]
    dsimp [f]
    have hn : 0 ≤ (s ^ 2)⁻¹ * (x l - z l) ^ 2 := by positivity
    constructor <;> linarith only [hfrac, hn]
  · rw [IntegrableOn, hrestrict, funext hweight]
    exact integrable_comp_eval hfi
  · have hmap : ((volume : Measure (Vec d)).restrict (cube z c)).map (Function.eval l) =
        (∏ i ∈ Finset.univ.erase l, μ i Set.univ) • μ l := by
      rw [hrestrict, Measure.pi_map_eval]
    have hmass : (∏ i ∈ Finset.univ.erase l, μ i Set.univ).toReal * s =
        (volume (cube z c)).toReal := by
      have he := congrArg (fun m : Measure (Vec d) ↦ m Set.univ) hrestrict
      rw [Measure.restrict_apply_univ, Measure.pi_univ, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l)] at he
      have ht := congrArg ENNReal.toReal he.symm
      simpa only [ENNReal.toReal_mul, hμ l, ENNReal.toReal_ofReal hs.le] using ht
    have h1 : ∫ t, f t ∂μ l = s := integral_weight_interval _ _ hs
    rw [volumeAverage]
    simp_rw [hweight]
    rw [← integral_map_of_stronglyMeasurable (measurable_pi_apply l) hf.stronglyMeasurable,
      hmap, integral_smul_measure, h1, smul_eq_mul, hmass, hvol]
    exact inv_mul_cancel₀ (pow_pos hs _).ne'

end AZCondensed.Slopes
