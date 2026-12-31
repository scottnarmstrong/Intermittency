module

public import Mathlib.Probability.Independence.Basic
public import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.WhitneyTail
public import QuenchedIntermittency.Separation.Background.Errors.Defs
import AnomalousScaling.Exports.ABKTheoremBP3
import AnomalousScaling.Prelim.Count.AnnularColumns
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Responses
import QuenchedIntermittency.Separation.Background.Errors.Meas

/-! # Independence of the columns of the block Whitney estimate

Step 5f(e) of Section 11 (`sections/12-order.tex:250–258`). The column of the annulus
`3^{ι-1} ≤ |y - x| < 3^ι` observes the shells below `ι - N`, `3^N ≥ 100 d`, on a neighbourhood of
the annulus. The columns with the indices of one class modulo three are therefore independent.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open QuenchedIntermittency.Separation
open scoped ENNReal

namespace QuenchedIntermittency.OrderMoment

variable {d : ℕ}

/-- The open neighbourhood of the annulus with the index `i` about `x`. -/
private def nbhd (x : Vec d) (i : ℤ) : Set (Vec d) :=
  {z | 9 / 10 * (3 : ℝ) ^ (i - 1) < ‖z - x‖ ∧ ‖z - x‖ < 11 / 10 * (3 : ℝ) ^ i}

/-- Observables of the shells below `i - N` near the `i`-th annulus are independent within each
class modulo three. -/
private theorem iIndepFun_of_annular (M : ABKModel d) {N : ℕ} (hN : Real.sqrt d ≤ (3 : ℝ) ^ N)
    (x : Vec d) (b : ℤ) {f : ℤ → (ℤ → ShellField d) → ℝ≥0∞}
    (hf : ∀ i, Measurable[Cutoff.lowerShellLocalCompletion M (i - N) (nbhd x i)] (f i)) :
    iIndepFun (fun i ↦ f (i * 3 + b)) M.P.toMeasure := by
  have hgap {i j : ℤ} (hij : i + 3 ≤ j) {z w : Vec d} (hz : z ∈ nbhd x i) (hw : w ∈ nbhd x j) :
      Real.sqrt d * (3 : ℝ) ^ (i - N) ≤ ‖z - w‖ := by
    refine le_trans ?_ (count_annulus_separation x hij hz.2 hw.1)
    rw [zpow_sub₀ three_ne_zero, zpow_natCast, mul_div_left_comm]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 hN)
  have hsep : Pairwise fun i j : ℤ ↦ Algsuperdiff.Section4.Probability.SeparatedBy
      (Real.sqrt d * (3 : ℝ) ^ min (i * 3 + b - N) (j * 3 + b - N))
        (nbhd x (i * 3 + b)) (nbhd x (j * 3 + b)) := by
    intro i j hij z w hz hw
    refine le_trans ?_ (ShellField.norm_vec_le_vecNorm _)
    rcases lt_or_gt_of_ne hij with h | h
    · rw [min_eq_left (by lia)]
      exact hgap (by lia) hz hw
    · rw [min_eq_right (by lia), norm_sub_rev]
      exact hgap (by lia) hw hz
  exact iIndep_of_iIndep_of_le
    (Algsuperdiff.Section4.Probability.iIndep_lowerShellLocalCompletion_of_iIndep M _ _
      (Algsuperdiff.Section4.Probability.iIndep_lowerShellLocalSigma_of_varyingLevel M
        (fun i ↦ i * 3 + b - N) (fun i ↦ (count_annulus_open x (i * 3 + b)).measurableSet) hsep))
    fun i ↦ (hf (i * 3 + b)).comap_le

variable [NeZero d]

private theorem sqrt_le_three_pow_qibN : Real.sqrt d ≤ (3 : ℝ) ^ qibN d := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have h2 : 100 * (d : ℝ) ≤ qibCd d := qibCd_ge d
  refine (Real.sqrt_le_self_iff.2 (.inr h1)).trans ?_
  have h3 : qibCd d = (3 : ℝ) ^ qibN d := rfl
  rw [← h3]
  linarith only [h1, h2]

omit [NeZero d] in
private theorem scale_lt {x y : Vec d} {i j : ℤ} (hy : y ∈ whitneyCentres (qibCd d) ∅ x i j) :
    j + qibN d < i := by
  have h1 := hy.2.2.2 y (mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity))
  have h2 : (3 : ℝ) ^ (j + qibN d) = qibCd d * (3 : ℝ) ^ j := by
    rw [zpow_add₀ three_ne_zero, mul_comm, zpow_natCast]
    rfl
  exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 (h2.trans_lt (h1.trans_lt hy.2.2.1))

private theorem measurable_responseColumn_annular (M : ABKModel d) {J : ℤ → Set ℤ}
    (hJ : ∀ a, ∀ b ∈ J a, b ≤ a) (x : Vec d) (i : ℤ) :
    Measurable[Cutoff.lowerShellLocalCompletion M (i - qibN d) (nbhd x i)] fun ω ↦
      whitneyResponseColumn (1 / 1024) (qibCd d) M.nu (sigmaBar M) J ω x i := by
  let : MeasurableSpace (ℤ → ShellField d) :=
    Cutoff.lowerShellLocalCompletion M (i - qibN d) (nbhd x i)
  refine Measurable.tsum fun n ↦ Measurable.const_mul (Measurable.biSup _
    (ncard_whitneyCentres_le qibCd_ge_hundred ∅ x i (i - 1 - n)).1.countable fun y hy ↦
      Measurable.biSup _ (Set.to_countable _) fun b hb ↦
        (OrderTiltEvent.measurable_coarseJ_coeffField M b _ y fun z hz k m ↦ ?_).ennreal_ofReal) _
  have h1 := scale_lt hy
  have h2 := hJ _ b hb
  exact count_local_entry M (count_annulus_open x i)
    (closure_cube_subset_of_mem_whitneyCentres qibCd_ge_hundred hy hz) (by lia) k m

theorem iIndepFun_mainColumn (M : ABKModel d) (Lh : ℤ) (x : Vec d) (b : ℤ) :
    iIndepFun (fun i ↦ mainColumn M (qibCd d) Lh x (i * 3 + b)) M.P.toMeasure :=
  iIndepFun_of_annular M sqrt_le_three_pow_qibN x b fun i ↦ by
    have h1 : Measurable[Cutoff.lowerShellLocalCompletion M (i - qibN d) (nbhd x i)] fun ω ↦
        countZS (1 / 1024) (qibCd d) M.nu (sigmaBar M) ∅ ω x i :=
      measurable_countZ_annulus_s M (by norm_num) qibCd_ge_hundred le_rfl ∅ x i
    have h2 := measurable_responseColumn_annular M (J := fun a ↦ Set.Ioc (a - Lh) (a - 2))
      (fun _ _ hb ↦ hb.2.trans (by lia)) x i
    let : MeasurableSpace (ℤ → ShellField d) :=
      Cutoff.lowerShellLocalCompletion M (i - qibN d) (nbhd x i)
    exact h1.add h2

theorem iIndepFun_homColumn (M : ABKModel d) {Lh : ℤ} (hLh : 0 ≤ Lh) (x : Vec d) (b : ℤ) :
    iIndepFun (fun i ↦ homColumn M (qibCd d) Lh x (i * 3 + b)) M.P.toMeasure :=
  iIndepFun_of_annular M sqrt_le_three_pow_qibN x b fun i ↦
    measurable_responseColumn_annular M (fun a b hb ↦ (show b ≤ a - Lh from hb).trans (by lia)) x i

end QuenchedIntermittency.OrderMoment
