module

public import AnomalousScaling.TwoLevel.Defs.Partition
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.TwoLevel.ChainB.Oscillation
import AnomalousScaling.TwoLevel.WindowCD.Clamped
import AnomalousScaling.Model.Core.Facts
import Homogenization.Sobolev.MatchedPair.ScaledPoincare
import Algsuperdiff.Section4.Provider.ExcessDecay.BoundaryWindowPoincare
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison

/-!
# Oscillations from an essentially bounded gradient

The gradient supremum in AZ 09:550 controls the averaged oscillations
even at boxes clipped by the boundary of the parent or child. Use the
mean-zero Poincaré estimate on the clamped cube containing each box.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem twoRem_normalizedL2_le_of_bound {V : Set (Vec d)} (hV : 0 < (volume V).toReal)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict V)) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ᵐ x ∂volume.restrict V, |f x| ≤ K) :
    normalizedL2On V f ≤ K := by
  apply normalizedL2On_le_of_sq_le hK
  unfold volumeAverage
  have : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 (ENNReal.toReal_ne_zero.1 hV.ne').2
  have hsq : ∀ᵐ x ∂volume.restrict V, f x ^ 2 ≤ K ^ 2 := h.mono fun x hx ↦ by
    rw [← sq_abs (f x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  refine (mul_le_mul_of_nonneg_left (integral_mono_ae hf.integrable_sq (integrable_const _) hsq)
    (inv_nonneg.2 hV.le)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, measureReal_def, inv_mul_cancel_left₀ hV.ne']

private theorem twoRem_cube_oscillation_of_grad (d : ℕ) [NeZero d] (x : Vec d) (i : ℤ)
    (u : H1Function (cube x i)) {K : ℝ} (hK : 0 ≤ K)
    (hgrad : ∀ᵐ p ∂volume.restrict (cube x i), ∀ k, |u.grad p k| ≤ K) :
    cubeOscillation (cube x i) i u.toFun ≤ unitMeanZeroPoincareConst d * d * K := by
  let V := cube x i
  have hV := (isBox_cube x i).volume_toReal_pos
  have haxis : V = axisCube (fun k ↦ x k - (1 / 2 : ℝ) * (3 : ℝ) ^ i) ((3 : ℝ) ^ i) := by
    rw [show V = (fun y' ↦ x + y') '' openCubeSet (originCube d i) from rfl]
    exact image_add_openCubeSet_eq_axisCube x i
  let P (W : Set (Vec d)) := ∀ f : H1Function W,
    (eLpNorm (fun p ↦ f.toFun p - volumeAverage W f.toFun) 2 (volume.restrict W)).toReal ≤
      unitMeanZeroPoincareConst d * (3 : ℝ) ^ i *
        ∑ k : Fin d, (eLpNorm (fun p ↦ f.grad p k) 2 (volume.restrict W)).toReal
  have hP : P V := haxis ▸ (show P _ from scaled_meanZero_poincare _ (zpow_pos three_pos _))
  have hpo := hP u
  change (eLpNorm (fun p ↦ u.toFun p - volumeAverage V u.toFun) 2 (volume.restrict V)).toReal ≤
    unitMeanZeroPoincareConst d * (3 : ℝ) ^ i *
      ∑ k : Fin d, (eLpNorm (fun p ↦ u.grad p k) 2 (volume.restrict V)).toReal at hpo
  have hfin : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 (volume_cube_lt_top x i).ne
  have hmem : MemLp (fun p ↦ u.toFun p - volumeAverage V u.toFun) 2 (volume.restrict V) :=
    u.memL2.sub (memLp_const _)
  have hgradmem (k : Fin d) : MemLp (fun p ↦ u.grad p k) 2 (volume.restrict V) := u.grad_memL2 k
  have hn : (∑ k : Fin d, (eLpNorm (fun p ↦ u.grad p k) 2 (volume.restrict V)).toReal) =
      Real.sqrt (volume V).toReal * ∑ k : Fin d, normalizedL2On V (fun p ↦ u.grad p k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      toReal_eLpNorm_eq_sqrt_volume_mul_normalizedL2On hV (hgradmem k)
  rw [toReal_eLpNorm_eq_sqrt_volume_mul_normalizedL2On hV hmem, hn] at hpo
  have hp : normalizedL2On V (fun p ↦ u.toFun p - volumeAverage V u.toFun) ≤
      unitMeanZeroPoincareConst d * (3 : ℝ) ^ i *
        ∑ k : Fin d, normalizedL2On V (fun p ↦ u.grad p k) := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.2 hV)
    convert hpo using 1
    ring
  have hsum : ∑ k : Fin d, normalizedL2On V (fun p ↦ u.grad p k) ≤ (d : ℝ) * K :=
    (Finset.sum_le_sum fun k _ ↦ twoRem_normalizedL2_le_of_bound hV (hgradmem k) hK
      (hgrad.mono fun p hp ↦ hp k)).trans_eq (by simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul])
  have hC := unitMeanZeroPoincareConst_nonneg d
  unfold cubeOscillation
  refine (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hsum (by positivity)))
    (zpow_nonneg zero_le_three _)).trans_eq ?_
  rw [← mul_assoc, mul_comm ((3 : ℝ) ^ (-i)), mul_assoc (unitMeanZeroPoincareConst d),
    ← zpow_add₀ three_ne_zero, add_neg_cancel, zpow_zero, mul_one]
  ring

/-- A uniform scale-normalized oscillation bound for an H¹ function on a
cube whose gradient coordinates are essentially bounded. -/
theorem exists_twoRem_averagedOscillation_le_of_grad (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (m : ℤ) (u : H1Function (cube z m)) {K : ℝ}, 0 ≤ K →
      (∀ᵐ p ∂volume.restrict (cube z m), ∀ k, |u.grad p k| ≤ K) →
      ∀ {V : Set (Vec d)}, MeasurableSet V → V ⊆ cube z m → ∀ l : ℤ,
        averagedOscillation z m l u.toFun V ≤ C * K := by
  let C := 3 * Real.sqrt ((12 : ℝ) ^ d) * unitMeanZeroPoincareConst d * (d : ℝ)
  have hC₀ := unitMeanZeroPoincareConst_nonneg d
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro z m u K hK hgrad V hV hsub l
  let Ξ := cube z m
  have hμ : AEMeasurable u.toFun (volume.restrict Ξ) := u.memL2.aemeasurable
  have hosc : AEMeasurable (chainOsc z m u.toFun l) (volume.restrict V) :=
    ((chain_measurable_osc z m l hμ.measurable_mk).aemeasurable).congr
      (Filter.EventuallyEq.of_eq (congrFun (chain_osc_congr hμ.ae_eq_mk) l).symm)
  by_cases hv : 0 < (volume V).toReal
  · have H : ∀ x ∈ V, chainOsc z m u.toFun l x ≤ C * K := by
      intro x hx
      let U := cube x l ∩ Ξ
      let i := min l m
      have hbox : IsBox U i := isBox_cube_inter (hsub hx) l
      obtain ⟨y, j, hij, hj, hUY, hY⟩ :
          ∃ (y : Vec d) (j : ℤ), i ≤ j ∧ j ≤ i + 1 ∧ U ⊆ cube y j ∧ cube y j ⊆ Ξ := by
        rcases lt_or_ge l m with h | h
        · obtain ⟨y, hy, h₁, _⟩ := twoCD_exists_centre h (hsub hx)
          refine ⟨y, l + 1, ?_, ?_, h₁, (twoCD_mem_centres.1 hy).2⟩
          · simp only [i, min_eq_left h.le]; omega
          · simp only [i, min_eq_left h.le]; omega
        · refine ⟨z, m, ?_, ?_, Set.inter_subset_right, subset_rfl⟩
          · simp only [i, min_eq_right h, le_rfl]
          · simp only [i, min_eq_right h]; omega
      let Y := cube y j
      let uY := u.restrict (cube_isDomain y j).1 hY
      have hYgrad : ∀ᵐ p ∂volume.restrict Y, ∀ k, |uY.grad p k| ≤ K :=
        ae_restrict_of_ae_restrict_of_subset hY hgrad
      have hYosc := twoRem_cube_oscillation_of_grad d y j uY hK hYgrad
      have hYmem : MemLp u.toFun 2 (volume.restrict Y) := uY.memL2
      have hUm := hYmem.mono_measure (Measure.restrict_mono hUY le_rfl)
      have : IsFiniteMeasure (volume.restrict Y) := isFiniteMeasure_restrict.2 (volume_cube_lt_top y j).ne
      have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hbox.isBounded.measure_lt_top.ne
      have hUfin : volume U ≠ ⊤ := hbox.isBounded.measure_lt_top.ne
      have hUnz : volume U ≠ 0 := (ENNReal.toReal_ne_zero.1 hbox.volume_toReal_pos.ne').1
      have hM := normalizedL2On_sub_average_le_sub_const (pos_iff_ne_zero.2 hUnz)
        hUfin (hUm.integrable one_le_two) hUm.integrable_sq (volumeAverage Y u.toFun)
      have hcmp := normalizedL2On_le_of_subset hUY (isBox_cube y j).volume_toReal_pos
        hbox.volume_toReal_pos (hYmem.sub (memLp_const (volumeAverage Y u.toFun))).integrable_sq
      have hvU : ((3 : ℝ) ^ i / 4) ^ d ≤ (volume U).toReal := by
        obtain ⟨a, b, hU, hab⟩ := hbox
        have hi : 0 < (3 : ℝ) ^ i := zpow_pos three_pos _
        have hI : ∀ k, a k ≤ b k := fun k ↦ by linarith only [(hab k).1, hi]
        rw [hU, Real.volume_pi_Ioo_toReal hI]
        have hprod : ((3 : ℝ) ^ i / 4) ^ d = ∏ _k : Fin d, (3 : ℝ) ^ i / 4 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hprod]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun k _ ↦ (hab k).1)
      have hscale : (3 : ℝ) ^ j ≤ 3 * (3 : ℝ) ^ i := by
        rw [← zpow_one_add₀ three_ne_zero]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hratio : Real.sqrt ((volume Y).toReal / (volume U).toReal) ≤ Real.sqrt ((12 : ℝ) ^ d) := by
        apply Real.sqrt_le_sqrt
        rw [chain_volume_cube, div_le_iff₀ (isBox_cube_inter (hsub hx) l).volume_toReal_pos]
        refine (pow_le_pow_left₀ (zpow_nonneg zero_le_three _) hscale d).trans ?_
        rw [show (3 * (3 : ℝ) ^ i) ^ d = 12 ^ d * ((3 : ℝ) ^ i / 4) ^ d by rw [← mul_pow]; congr 1; ring]
        exact mul_le_mul_of_nonneg_left hvU (by positivity)
      have he : normalizedL2On Y (fun p ↦ u.toFun p - volumeAverage Y u.toFun) ≤
          (3 : ℝ) ^ j * (unitMeanZeroPoincareConst d * d * K) := by
        have h := mul_le_mul_of_nonneg_left hYosc (zpow_nonneg zero_le_three j)
        change (3 : ℝ) ^ j * ((3 : ℝ) ^ (-j) * _) ≤ _ at h
        rwa [← mul_assoc, ← zpow_add₀ three_ne_zero, add_neg_cancel, zpow_zero, one_mul] at h
      change (3 : ℝ) ^ (-i) * normalizedL2On U (fun p ↦ u.toFun p - volumeAverage U u.toFun) ≤ _
      refine (mul_le_mul_of_nonneg_left
        (hM.trans (hcmp.trans (mul_le_mul hratio (he.trans (mul_le_mul_of_nonneg_right hscale (by positivity)))
          (normalizedL2On_nonneg ..) (Real.sqrt_nonneg _)))) (zpow_nonneg zero_le_three _)).trans_eq ?_
      dsimp only [C]
      rw [show (3 : ℝ) ^ (-i) * (Real.sqrt ((12 : ℝ) ^ d) *
          ((3 * (3 : ℝ) ^ i) * (unitMeanZeroPoincareConst d * d * K))) =
          (3 : ℝ) ^ (-i) * (3 : ℝ) ^ i *
            (3 * Real.sqrt ((12 : ℝ) ^ d) * unitMeanZeroPoincareConst d * d * K) by ring,
        ← zpow_add₀ three_ne_zero, neg_add_cancel, zpow_zero, one_mul]
    have hmem : MemLp (chainOsc z m u.toFun l) 2 (volume.restrict V) := by
      have : IsFiniteMeasure (volume.restrict V) :=
        isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top (volume_cube_lt_top z m).ne (measure_mono hsub))
      refine (memLp_const (C * K)).mono hosc.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hV] with x hx
      simpa only [Real.norm_eq_abs, abs_of_nonneg (chainOsc_nonneg ..),
        abs_of_nonneg (show 0 ≤ C * K by dsimp only [C]; positivity)] using H x hx
    apply twoRem_normalizedL2_le_of_bound hv hmem (by dsimp only [C]; positivity)
    filter_upwards [ae_restrict_mem hV] with x hx
    simpa only [abs_of_nonneg (chainOsc_nonneg ..)] using H x hx
  · have hv' : (volume V).toReal = 0 := le_antisymm (le_of_not_gt hv) ENNReal.toReal_nonneg
    unfold averagedOscillation volumeAverage
    rw [hv', inv_zero, zero_mul, Real.sqrt_zero]
    dsimp only [C]
    positivity

end AnomalousScaling.TwoLevel
