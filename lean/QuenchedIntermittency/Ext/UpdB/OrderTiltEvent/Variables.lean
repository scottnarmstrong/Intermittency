module

public import AnomalousScaling.Frozen.Defs.completion
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Columns
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Locality
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Responses
public import QuenchedIntermittency.Separation.Background.Errors.Read
import AnomalousScaling.Prelim.Count.AnnularColumns
import AnomalousScaling.Prelim.CountGeo.ShellLocal
import QuenchedIntermittency.Separation.Background.Errors.Meas

/-! # The variables of the event of the local lemma

Section 11, Step 6c (`12-order.tex:292–296`), centred at `0`:
`Y_i = Y_i^{(10)} + Z_i^{mid}/γ + Z_i^{hom}/(ε γ)`, where `Y_i^{(10)}` is the variable `qibY` of the
proof of Lemma 10.1, and `Z^{mid}` and `Z^{hom}` are the columns of the responses below the cutoffs
`j - 2` and `j - L`. The Whitney families are those of Lemma 10.1. The variable `Y_i` observes the
shells `k ≤ i - N` on the annulus `R_i` and the shell `i - D_*` also on the cube `□_i`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling QuenchedIntermittency.OrderTilt QuenchedIntermittency.Separation
open scoped ENNReal

namespace QuenchedIntermittency.OrderTiltEvent

variable {d : ℕ}

/-- Almost sure limits of local observations are measurable for the completion. -/
theorem lowerShellLocalCompletion_le_completion (M : ABKModel d) {L : ℤ} {U : Set (Vec d)}
    (hU : MeasurableSet U) {A : ℤ → Set (Vec d)} (hA : ∀ k ≤ L, U ⊆ A k) :
    Cutoff.lowerShellLocalCompletion M L U ≤ completion M.P.toMeasure (shellObs A) := by
  have hle : Cutoff.lowerShellLocalSigma L U ≤ shellObs A := iSup_le fun n ↦
    (MeasurableSpace.comap_mono ((lihLocalSigma_le_shellValues hU).trans
      (shellValues_mono (hA _ (by lia))))).trans (comap_le_shellObs A (L - n))
  rintro s ⟨t, ht, hst⟩
  have hnull {u : Set (ℤ → ShellField d)} (hu : M.P.toMeasure u = 0) :
      MeasurableSet[completion M.P.toMeasure (shellObs A)] u :=
    (show MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0} ≤ _ from le_sup_right) _
      (MeasurableSpace.measurableSet_generateFrom hu)
  have ht' : MeasurableSet[completion M.P.toMeasure (shellObs A)] t :=
    (show shellObs A ≤ _ from le_sup_left) _ (hle _ ht)
  obtain ⟨h1, h2⟩ := ae_eq_set.1 hst
  have h3 : s = (t \ (t \ s)) ∪ (s \ t) := by
    rw [Set.sdiff_sdiff_right_self, Set.inter_comm, Set.inter_union_sdiff]
  rw [h3]
  exact (ht'.diff (hnull h2)).union (hnull h1)

variable [NeZero d]

/-- The variable `Y_i` of Step 6c, for the parameter `ε = ε_hom` and the cutoff `L = L_cut`. -/
@[expose] noncomputable def tiltY (M : ABKModel d) (ε : ℝ) (L : ℤ) (ω : ℤ → ShellField d) (i : ℤ) :
    ℝ≥0∞ :=
  qibY M ω i + annularColumn (cutoffResponse M 2) i ω / ENNReal.ofReal M.gamma +
    annularColumn (cutoffResponse M L) i ω / ENNReal.ofReal (ε * M.gamma)

theorem measurable_tiltY (M : ABKModel d) (ε : ℝ) (L i : ℤ) :
    Measurable fun ω ↦ tiltY M ε L ω i :=
  ((qibY_measurable M i).add ((measurable_annularColumn i fun j _ y _ ↦
    measurable_cutoffResponse M 2 j y).div_const _)).add
      ((measurable_annularColumn i fun j _ y _ ↦ measurable_cutoffResponse M L j y).div_const _)

omit [NeZero d] in
/-- The cubes of the scale `j` of the Whitney family of the annulus `R_i` have `j + N < i`. -/
private theorem add_qibN_lt {i j : ℤ} {y : Vec d} (hy : y ∈ whitneyCentres (qibCd d) ∅ 0 i j) :
    j + qibN d < i := by
  have h1 := hy.2.2.2 y (mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity))
  refine (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 (lt_of_le_of_lt ?_
    (h1.trans_lt hy.2.2.1))
  rw [zpow_add₀ three_ne_zero, zpow_natCast, mul_comm, qibCd]

/-- The column of the responses observes the shells `k ≤ i - N` on the annulus `R_i`. -/
theorem measurable_annularColumn_cutoffResponse (M : ABKModel d) {L : ℤ} (hL : 0 ≤ L) (i : ℤ) :
    Measurable[Cutoff.lowerShellLocalCompletion M (i - qibN d) (qibAnn d i)]
      (annularColumn (cutoffResponse M L) i) := by
  refine measurable_annularColumn i fun j _ y hy ↦ measurable_cutoffResponse_of M L j y
    fun b hb x hx k m ↦ ?_
  have hj := add_qibN_lt hy
  refine count_local_entry M (qibAnn_isOpen i) ?_ (by lia) k m
  simpa only [sub_zero, qibAnn] using closure_cube_subset_of_mem_whitneyCentres qibCd_ge_hundred hy hx

/-- The variable `Y_i` is a function of the shells on the sets `qibRead d i k`, up to null sets of
the model law. -/
theorem measurable_tiltY_shellObs (M : ABKModel d) (ε : ℝ) {L : ℤ} (hL : 0 ≤ L) (i : ℤ) :
    Measurable[completion M.P.toMeasure (shellObs (qibRead d i))] fun ω ↦ tiltY M ε L ω i := by
  have hAnn : ∀ k ≤ i - qibN d, qibAnn d i ⊆ qibRead d i k := fun k hk _ hz ↦ Or.inl ⟨hk, hz⟩
  have hle := lowerShellLocalCompletion_le_completion M (qibAnn_isOpen (d := d) i).measurableSet hAnn
  have hcol {L : ℤ} (hL : 0 ≤ L) :=
    (measurable_annularColumn_cutoffResponse M hL i).mono hle le_rfl
  have hZ : Measurable[completion M.P.toMeasure (shellObs (qibRead d i))] fun ω ↦
      countZS qibS (qibCd d) M.nu (sigmaBar M) ∅ ω 0 i :=
    measurable_countZ_of_s qibCd_ge_hundred _ _ ∅ 0 i fun n y hy ↦ by
      have hj := add_qibN_lt hy
      refine (count_local_error_s M (L := i - qibN d) (by norm_num [qibS]) (qibAnn_isOpen i) ?_
        (by lia)).mono hle le_rfl
      simpa only [sub_zero, qibAnn] using closure_cube_subset_of_mem_whitneyCentres qibCd_ge_hundred hy
  have hS (k : ℤ) {V : Set (Vec d)} (hV : IsOpen V) (hVk : V ⊆ qibRead d i k) :
      Measurable[completion M.P.toMeasure (shellObs (qibRead d i))] fun ω : ℤ → ShellField d ↦
        countShellSup M.gamma k V (ω k) :=
    ((countShellSup_measurable_lihLocalSigma M.gamma k hV).mono
      ((lihLocalSigma_le_shellValues hV.measurableSet).trans (shellValues_mono hVk)) le_rfl).comp
        (measurable_iff_comap_le.2 ((comap_le_shellObs _ k).trans le_sup_left))
  have h1 := hS _ (cube_isDomain 0 i).1 fun _ hz ↦ Or.inr ⟨rfl, hz⟩
  have h2 (n : ℕ) := hS (i - qibDs d - n) (qibAnn_isOpen i) (hAnn _ (by unfold qibDs; lia))
  have h3 := hcol zero_le_two
  have h4 := hcol hL
  let : MeasurableSpace (ℤ → ShellField d) := completion M.P.toMeasure (shellObs (qibRead d i))
  exact ((((hZ.div_const _).add (h1.pow_const 2)).add (Measurable.tsum fun n ↦
    measurable_const.mul ((h2 n).pow_const 2))).add (h3.div_const _)).add (h4.div_const _)

end QuenchedIntermittency.OrderTiltEvent
