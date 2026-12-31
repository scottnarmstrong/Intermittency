module

public import QuenchedIntermittency.Separation.Background.Errors.Defs
public import QuenchedIntermittency.Separation.Background.Errors.Read
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Prelim.CountGeo.ShellLocal
import QuenchedIntermittency.Separation.Background.Errors.Meas
import AnomalousScaling.Prelim.Count.AnnularColumns
import AnomalousScaling.Prelim.Pullback.Independence

/-!
# Independence of the variables `Y_i` of Lemma 10.1 (`l.sep.background`)

`sections/08-separation.tex:25`. The regions a distant pair observes on each common shell are separated by its
dependence range. Join across independent shells and complete by ambient null sets. The argument is stated for
every probability measure `P ≪ M.P` under which the shells are independent and each of them has the range of
dependence of the model (Section 12 applies it to a law which is not the law of a model); the law of the model
itself is the case `P = M.P`.
-/

public section
open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal symmDiff

namespace QuenchedIntermittency.Separation

variable {d : ℕ}
/-- The part of shell `k` that the variable `Y_i` reads. -/
abbrev qibFine (d : ℕ) (i k : ℤ) : MeasurableSpace (ℤ → ShellField d) :=
  (ShellField.lihLocalSigma (qibRead d i k)).comap (fun ω ↦ ω k)

/-- Everything the variable `Y_i` reads, over all shells. -/
abbrev qibObs (d : ℕ) (i : ℤ) : MeasurableSpace (ℤ → ShellField d) := ⨆ k, qibFine d i k

private theorem qibRead_ann {i k : ℤ} (hk : k ≤ i - qibN d) : qibAnn d i ⊆ qibRead d i k :=
  fun _ hz ↦ Or.inl ⟨hk, hz⟩

private theorem qibRead_cube (i : ℤ) : cube (0 : Vec d) i ⊆ qibRead d i (i - qibDs d) :=
  fun _ hz ↦ Or.inr ⟨rfl, hz⟩

/-- The shells of a model have range of dependence `√d 3^k`, for the distance `|·|_∞`. -/
theorem qib_shell_range (M : ABKModel d) (k : ℤ) (U V : Set (Vec d)) (hU : MeasurableSet U)
    (hV : MeasurableSet V) (hUV : ∀ x ∈ U, ∀ y ∈ V, Real.sqrt d * (3 : ℝ) ^ k ≤ ‖x - y‖) :
    Indep ((ShellField.lihLocalSigma U).comap fun ω : ℤ → ShellField d ↦ ω k)
      ((ShellField.lihLocalSigma V).comap fun ω : ℤ → ShellField d ↦ ω k) M.P.toMeasure :=
  Cutoff.indep_shellLocal_of_cutoff_separation M k k le_rfl _ _ hU hV fun x y hx hy ↦
    (hUV x hx y hy).trans (ShellField.norm_vec_le_vecNorm _)

/-- If the shells are independent under `P`, each with range of dependence `√d 3^k`, then the background
observation of shell `i` is independent under `P` of the observations of all shells at distance at least
three from `i`. -/
theorem qibObs_indep_of_law [NeZero d] {P : Measure (ℤ → ShellField d)} [IsProbabilityMeasure P]
    (hind : iIndepFun (fun (k : ℤ) (ω : ℤ → ShellField d) ↦ ω k) P)
    (hrange : ∀ (k : ℤ) (U V : Set (Vec d)), MeasurableSet U → MeasurableSet V →
      (∀ x ∈ U, ∀ y ∈ V, Real.sqrt d * (3 : ℝ) ^ k ≤ ‖x - y‖) →
      Indep ((ShellField.lihLocalSigma U).comap fun ω : ℤ → ShellField d ↦ ω k)
        ((ShellField.lihLocalSigma V).comap fun ω : ℤ → ShellField d ↦ ω k) P) (i : ℤ) :
    Indep (qibObs d i) (⨆ j ∈ {j : ℤ | 3 ≤ |j - i|}, qibObs d j) P := by
  let J : Set ℤ := {j : ℤ | 3 ≤ |j - i|}
  let W : ℤ → Set (Vec d) := fun k ↦ ⋃ j ∈ J, qibRead d j k
  have hWm : ∀ k, MeasurableSet (W k) := fun k ↦
    MeasurableSet.biUnion (Set.to_countable J) fun j _ ↦ qibRead_measurable j k
  have hle : ∀ k, (MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance) ≤
      (inferInstance : MeasurableSpace (ℤ → ShellField d)) := fun k ↦
    (ShellField.measurable_shellCoordinate k).comap_le
  have hab : ∀ k, Indep (qibFine d i k)
      ((ShellField.lihLocalSigma (W k)).comap (fun ω : ℤ → ShellField d ↦ ω k)) P := by
    intro k
    refine hrange k _ _ (qibRead_measurable i k) (hWm k) fun x hx y hy ↦ ?_
    obtain ⟨j, hj, hy'⟩ := Set.mem_iUnion₂.1 hy
    have hj3 : 3 ≤ |j - i| := hj
    rcases le_abs'.1 hj3 with h | h
    · rw [norm_sub_rev]; exact qibRead_sep (by lia) hy' hx
    · exact qibRead_sep (by lia) hx hy'
  have h := Algsuperdiff.Probability.indep_iSup_of_indep_of_iIndep
    (κ := fun k ↦ MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance)
    (a := fun k ↦ qibFine d i k)
    (b := fun k ↦ (ShellField.lihLocalSigma (W k)).comap (fun ω : ℤ → ShellField d ↦ ω k))
    hind.iIndep hle
    (fun k ↦ MeasurableSpace.comap_mono (ShellField.lihLocalSigma_le_borel _))
    (fun k ↦ MeasurableSpace.comap_mono (ShellField.lihLocalSigma_le_borel _)) hab
  refine indep_of_indep_of_le_right h ?_
  refine iSup₂_le fun j hj ↦ iSup_le fun k ↦ ?_
  have hsub : qibRead d j k ⊆ W k := Set.subset_biUnion_of_mem (u := fun j ↦ qibRead d j k) hj
  exact (MeasurableSpace.comap_mono (MeasurableSpace.comap_mono (localSigmaR_mono hsub))).trans
    (le_iSup (fun k ↦ (ShellField.lihLocalSigma (W k)).comap (fun ω : ℤ → ShellField d ↦ ω k)) k)

/-- The background observation of shell `i` is independent of the observations of all shells at
distance at least three from `i`. -/
theorem qibObs_indep (M : ABKModel d) [NeZero d] (i : ℤ) :
    Indep (qibObs d i) (⨆ j ∈ {j : ℤ | 3 ≤ |j - i|}, qibObs d j) M.P.toMeasure :=
  qibObs_indep_of_law M.shellPrefix.independent (qib_shell_range M) i

private theorem qibY_measurable_obs [NeZero d] (M : ABKModel d) {P : Measure (ℤ → ShellField d)}
    (hP : P ≪ M.P.toMeasure) (i : ℤ) :
    Measurable[completion P (qibObs d i)]
      (fun ω : ℤ → ShellField d ↦ qibY M ω i) := by
  let 𝒞 : MeasurableSpace (ℤ → ShellField d) := completion P (qibObs d i)
  let : MeasurableSpace (ℤ → ShellField d) := 𝒞
  have hZ : Measurable fun ω : ℤ → ShellField d ↦
      countZS qibS (qibCd d) M.nu (sigmaBar M) ∅ ω 0 i := by
    have h := measurable_countZ_annulus_s M (s := qibS) (by norm_num [qibS]) qibCd_ge_hundred
      (N := qibN d) le_rfl ∅ (0 : Vec d) i
    have hset : {z : Vec d | 9 / 10 * (3 : ℝ) ^ (i - 1) < ‖z - 0‖ ∧ ‖z - 0‖ < 11 / 10 * (3 : ℝ) ^ i} =
        qibAnn d i := by simp [qibAnn]
    rw [hset] at h
    refine h.mono (fun u hu ↦ ?_) le_rfl
    obtain ⟨t, ht, hut⟩ := hu
    have hle : Cutoff.lowerShellLocalSigma (i - qibN d) (qibAnn d i) ≤ qibObs d i := by
      refine iSup_le fun n ↦ ?_
      have hsub := qibRead_ann (d := d) (i := i) (k := i - qibN d - n) (by lia)
      exact (MeasurableSpace.comap_mono (MeasurableSpace.comap_mono (localSigmaR_mono hsub))).trans
        (le_iSup (qibFine d i) (i - qibN d - n))
    have hnull : P (u ∆ t) = 0 := hP (measure_symmDiff_eq_zero_iff.2 hut)
    have hd : MeasurableSet[𝒞] (u ∆ t) :=
      (show MeasurableSpace.generateFrom {s | P s = 0} ≤ 𝒞 from le_sup_right) _
        (MeasurableSpace.measurableSet_generateFrom hnull)
    have ht' : MeasurableSet[𝒞] t := (show qibObs d i ≤ 𝒞 from le_sup_left) _ (hle _ ht)
    simpa only [symmDiff_assoc, symmDiff_self, symmDiff_bot] using hd.symmDiff ht'
  have hS : ∀ (k : ℤ) (V : Set (Vec d)), IsOpen V → V ⊆ qibRead d i k →
      Measurable fun ω : ℤ → ShellField d ↦ countShellSup M.gamma k V (ω k) := by
    intro k V hV hVk
    have h1 := (countShellSup_measurable_lihLocalSigma M.gamma k hV).mono
      (MeasurableSpace.comap_mono (localSigmaR_mono hVk)) le_rfl
    have h2 : @Measurable _ _ (qibFine d i k) (ShellField.lihLocalSigma (qibRead d i k))
        (fun ω : ℤ → ShellField d ↦ ω k) := comap_measurable _
    exact (h1.comp h2).mono (le_sup_of_le_left (le_iSup (qibFine d i) k)) le_rfl
  refine ((hZ.div_const _).add ((hS _ _ (cube_isDomain 0 i).1 (qibRead_cube i)).pow_const 2)).add
    (Measurable.tsum fun n ↦ measurable_const.mul
      ((hS _ _ (qibAnn_isOpen i) (qibRead_ann (by unfold qibDs; lia))).pow_const 2))

/-- `Y_i` is independent of the family `(Y_j)_{|j-i| ≥ 3}` (08:25) under every probability measure
`P ≪ M.P` under which the shells are independent, each with range of dependence `√d 3^k`. -/
theorem qibY_indep_of_law [NeZero d] (M : ABKModel d) {P : Measure (ℤ → ShellField d)}
    [IsProbabilityMeasure P] (hP : P ≪ M.P.toMeasure)
    (hind : iIndepFun (fun (k : ℤ) (ω : ℤ → ShellField d) ↦ ω k) P)
    (hrange : ∀ (k : ℤ) (U V : Set (Vec d)), MeasurableSet U → MeasurableSet V →
      (∀ x ∈ U, ∀ y ∈ V, Real.sqrt d * (3 : ℝ) ^ k ≤ ‖x - y‖) →
      Indep ((ShellField.lihLocalSigma U).comap fun ω : ℤ → ShellField d ↦ ω k)
        ((ShellField.lihLocalSigma V).comap fun ω : ℤ → ShellField d ↦ ω k) P) (i : ℤ) :
    Indep (MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ qibY M ω i) inferInstance)
      (⨆ j ∈ {j : ℤ | 3 ≤ |j - i|},
        MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ qibY M ω j) inferInstance) P := by
  refine indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (indep_completion (qibObs_indep_of_law hind hrange i))
      (qibY_measurable_obs M hP i).comap_le) ?_
  refine iSup₂_le fun j hj ↦ (qibY_measurable_obs M hP j).comap_le.trans ?_
  exact sup_le_sup_right ((le_iSup₂ (f := fun j (_ : 3 ≤ |j - i|) ↦ qibObs d j) j hj)) _

/-- In Lemma 10.1, `Y_i` is independent of the family `(Y_j)_{|j-i| ≥ 3}` (08:25). -/
theorem qibY_indep [NeZero d] (M : ABKModel d) (i : ℤ) :
    Indep (MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ qibY M ω i) inferInstance)
      (⨆ j ∈ {j : ℤ | 3 ≤ |j - i|},
        MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ qibY M ω j) inferInstance)
      M.P.toMeasure :=
  qibY_indep_of_law M Measure.AbsolutelyContinuous.rfl M.shellPrefix.independent (qib_shell_range M) i

end QuenchedIntermittency.Separation
