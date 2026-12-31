module

public import MatrixChaos.Composition.L2.Limit
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.compSigma
import MatrixChaos.Composition.Driver.Measurable

/-! A common reversal horizon lets backward schemes on adjacent physical time intervals
be concatenated as partitions for a single driver. -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : ℝ≥0 → ℝ} {s r t T : ℝ≥0}

/-- The right endpoint of a reversed step is the left endpoint in physical time. -/
theorem compEulerBack_eq_flowEuler_horizon (hst : s ≤ t) (ht : t ≤ T) {N : ℕ} (hN : 0 < N) :
    compEulerBack W g s t N =
      flowEuler (revNoise W T) (fun _ v => Real.sqrt (g (T - v))) (gridOn (T - t) (T - s) N) := by
  rw [compEulerBack_eq_flowEuler W g hst N hN]
  have hsub : T - s - (T - t) = t - s := tsub_tsub_tsub_cancel_left ht
  have E : gridOn (T - t) (T - s) N = (gridOn 0 (t - s) N).map ((T - t) + ·) := by
    simp only [gridOn, List.map_map, hsub, tsub_zero, zero_add, Function.comp_def]
  rw [E]
  have hshift (v : ℝ≥0) : T - (T - t + v) = t - v := by
    rw [← tsub_tsub, tsub_tsub_cancel_of_le ht]
  funext ω
  generalize gridOn 0 (t - s) N = π
  induction π using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b l _ ih =>
    simp only [List.map_cons, flowEuler_cons_cons]
    rw [ih b]
    have he : flowStep (revNoise W t) (fun _ v => Real.sqrt (g (t - v))) a b ω =
        flowStep (revNoise W T) (fun _ v => Real.sqrt (g (T - v))) (T - t + a) (T - t + b) ω := by
      funext y
      simp only [flowStep, revNoise, hshift, sub_sub_sub_cancel_left]
    rw [he, List.map_cons]

/-- Concatenating two partitions with the same boundary retains the endpoints
and takes the maximum of the two meshes. -/
theorem backFlow_partition_append {a b c : ℝ≥0} {π ρ : List ℝ≥0}
    (hπ : IsFlowPartition a b π) (hρ : IsFlowPartition b c ρ) :
    IsFlowPartition a c (π ++ ρ.tail) ∧ mesh (π ++ ρ.tail) = max (mesh π) (mesh ρ) := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 hπ.2.1
  obtain ⟨hρhead, hρlast, hρsort⟩ := hρ
  have eρ := List.cons_head?_tail hρhead
  rw [← eρ] at hρsort hρlast ⊢
  simp only [List.tail_cons]
  rw [List.append_assoc, List.singleton_append]
  refine ⟨⟨?_, ?_, ?_⟩, mesh_append_cons _ _ _⟩
  · rcases l with _ | ⟨v, l⟩
    · exact hπ.1
    · exact hπ.1
  · rw [List.getLast?_append, hρlast]
    rfl
  · have hl := List.pairwise_append.1 hπ.2.2
    exact List.pairwise_append.2 ⟨hl.1, hρsort, fun v hv w hw => by
      have hvb := hl.2.2 v hv b (List.mem_singleton_self b)
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hvb
      · exact hvb.trans ((List.pairwise_cons.1 hρsort).1 w hw)⟩

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The anchored evaluations that generate the interval σ-algebra. -/
theorem backFlow_measurable_anchored (hu : r ∈ Icc s t) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable[compSigma P W s t] fun ω => W r ω x - W s ω x :=
  (comap_measurable _).mono (le_sup_of_le_left
    (le_iSup_of_le r (le_iSup_of_le hu (le_iSup_of_le x le_rfl)))) le_rfl

/-- Each backward scheme and its derivative at a fixed point see only
the increments on the interval being traversed. -/
theorem backFlow_measurable_euler (hW : IsCompNoise P W Q) (hst : s ≤ t)
    {N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable[compSigma P W s t] (fun ω => compEulerBack W g s t N ω x) ∧
    Measurable[compSigma P W s t] (fun ω => fderiv ℝ (compEulerBack W g s t N ω) x) := by
  have hsmooth (v : ℝ≥0) (ω : Ω) : ContDiff ℝ 1 (revNoise W t v ω) :=
    ((hW.smooth t ω).sub (hW.smooth (t - v) ω)).of_le (by simp)
  rw [compEulerBack_eq_flowEuler W g hst N hN]
  have hm := measurable_flowEuler (m := compSigma P W s t) (b := fun _ v => Real.sqrt (g (t - v)))
    (π := gridOn 0 (t - s) N) (fun v ω => (hsmooth v ω).continuous) (fun p hp y => by
      have hp₁ := (mem_Icc_of_mem_gridOn zero_le (List.of_mem_zip (show (p.1, p.2) ∈ _ from hp)).1).2
      have hp₂ := (mem_Icc_of_mem_gridOn zero_le (List.mem_of_mem_tail (List.of_mem_zip (show (p.1, p.2) ∈ _ from hp)).2)).2
      have hr (v : ℝ≥0) (hv : v ≤ t - s) : t - v ∈ Icc s t :=
        ⟨by rw [← tsub_tsub_cancel_of_le hst]; exact tsub_le_tsub_left hv _, tsub_le_self⟩
      simpa only [revNoise, Pi.sub_def, sub_sub_sub_cancel_left, sub_sub_sub_cancel_right] using
        (backFlow_measurable_anchored (P := P) (W := W) (hr _ hp₁) y).sub
          (backFlow_measurable_anchored (P := P) (W := W) (hr _ hp₂) y))
  have hm' (y : EuclideanSpace ℝ (Fin d)) := hm.comp (measurable_id.prodMk (measurable_const (a := y)))
  exact ⟨hm' x, (measurable_fderiv_comp
    (fun ω => contDiff_flowEuler hsmooth _ ω) (fun y => (hm' y).stronglyMeasurable)
    (measurable_const (a := x))).measurable⟩

end MatrixChaos
