module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Real

/-! Finite-coordinate approximation for recurrence along deterministic sequences of shell shifts. -/

public section

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal symmDiff Topology

namespace QuenchedIntermittency

variable {X : Type*} [MeasurableSpace X]

private def coordSigma (i : ℤ) : MeasurableSpace (ℤ → X) :=
  MeasurableSpace.comap (Function.eval i) ‹MeasurableSpace X›

private theorem coordSigma_le (i : ℤ) :
    coordSigma (X := X) i ≤ (inferInstance : MeasurableSpace (ℤ → X)) :=
  (measurable_pi_apply i).comap_le

private theorem exists_window_approx (P : Measure (ℤ → X)) [IsFiniteMeasure P]
    {A : Set (ℤ → X)} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (I : Finset ℤ) (B : Set (ℤ → X)), MeasurableSet[⨆ i ∈ (I : Set ℤ), coordSigma i] B ∧
      P (B ∆ A) < ε := by
  classical
  let C : Set (Set (ℤ → X)) :=
    {B | ∃ I : Finset ℤ, MeasurableSet[⨆ i ∈ (I : Set ℤ), coordSigma i] B}
  have hw {I J : Finset ℤ} (h : I ⊆ J) :
      (⨆ i ∈ (I : Set ℤ), coordSigma (X := X) i) ≤ ⨆ i ∈ (J : Set ℤ), coordSigma i :=
    iSup_le fun i ↦ iSup_le fun hi ↦ le_iSup_of_le i (le_iSup_of_le (h hi) le_rfl)
  have hC : IsSetRing C := by
    refine ⟨⟨∅, @MeasurableSet.empty _ (⨆ i ∈ ((∅ : Finset ℤ) : Set ℤ), coordSigma i)⟩, ?_, ?_⟩
    · rintro B D ⟨I, hI⟩ ⟨J, hJ⟩
      exact ⟨I ∪ J, (hw (I := I) (J := I ∪ J) Finset.subset_union_left _ hI).union
        (hw (I := J) (J := I ∪ J) Finset.subset_union_right _ hJ)⟩
    · rintro B D ⟨I, hI⟩ ⟨J, hJ⟩
      exact ⟨I ∪ J, (hw (I := I) (J := I ∪ J) Finset.subset_union_left _ hI).diff
        (hw (I := J) (J := I ∪ J) Finset.subset_union_right _ hJ)⟩
  have hgen : (inferInstance : MeasurableSpace (ℤ → X)) = generateFrom C := by
    refine le_antisymm ?_ (generateFrom_le ?_)
    · rw [show (inferInstance : MeasurableSpace (ℤ → X)) = MeasurableSpace.pi from rfl, MeasurableSpace.pi_eq_generateFrom_projections]
      apply generateFrom_le
      rintro _ ⟨i, D, hD, rfl⟩
      have hi : coordSigma (X := X) i ≤ ⨆ j ∈ (({i} : Finset ℤ) : Set ℤ), coordSigma j :=
        le_iSup_of_le i (le_iSup_of_le (by simp : i ∈ (({i} : Finset ℤ) : Set ℤ)) le_rfl)
      exact measurableSet_generateFrom ⟨{i}, hi _ ⟨D, hD, rfl⟩⟩
    · rintro _ ⟨I, hI⟩
      exact (iSup_le fun i ↦ iSup_le fun _ ↦ coordSigma_le i) _ hI
  obtain ⟨B, ⟨I, hI⟩, hB⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := P) hC
      ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr ⟨∅, @MeasurableSet.univ _ (⨆ i ∈ ((∅ : Finset ℤ) : Set ℤ), coordSigma i)⟩, by simp⟩
      hgen hA hε
  exact ⟨I, B, hI, hB⟩

private theorem window_measurable {I : Finset ℤ} {B : Set (ℤ → X)}
    (hB : MeasurableSet[⨆ i ∈ (I : Set ℤ), coordSigma i] B) : MeasurableSet B :=
  (iSup_le fun i ↦ iSup_le fun _ ↦ coordSigma_le i) _ hB

private theorem indep_window_shift (P : Measure (ℤ → X))
    (hind : iIndepFun (fun i (ω : ℤ → X) ↦ ω i) P)
    {τ : ℤ → X → X} (hτ : ∀ l, Measurable (τ l)) {I J : Finset ℤ}
    {B D : Set (ℤ → X)} (hB : MeasurableSet[⨆ i ∈ (I : Set ℤ), coordSigma i] B)
    (hD : MeasurableSet[⨆ i ∈ (J : Set ℤ), coordSigma i] D) :
    ∀ᶠ l : ℤ in atTop, let T : (ℤ → X) → (ℤ → X) := fun ω i ↦ τ l (ω (i + l))
      P (B ∩ T ⁻¹' D) = P B * P (T ⁻¹' D) := by
  have hfar : ∀ᶠ l : ℤ in atTop, ∀ i ∈ I, ∀ j ∈ J, i - j < l :=
    (eventually_all_finset I).2 fun i _ ↦
      (eventually_all_finset J).2 fun j _ ↦ eventually_gt_atTop (i - j)
  filter_upwards [hfar] with l hl
  dsimp only
  let T : (ℤ → X) → (ℤ → X) := fun ω i ↦ τ l (ω (i + l))
  let K := (fun j : ℤ ↦ j + l) '' (J : Set ℤ)
  have hdis : Disjoint (I : Set ℤ) K := by
    refine Set.disjoint_left.2 fun i hi ⟨j, hj, hj'⟩ ↦ ?_
    change j + l = i at hj'
    have := hl i hi j hj
    omega
  have hind' : iIndep (coordSigma (X := X)) P := hind
  have h := indep_iSup_of_disjoint coordSigma_le hind' hdis
  refine (Indep_iff _ _ _).1 h B (T ⁻¹' D) hB ?_
  have hle : (⨆ i ∈ (J : Set ℤ), coordSigma (X := X) i).comap T ≤ ⨆ i ∈ K, coordSigma i := by
    simp only [MeasurableSpace.comap_iSup]
    refine iSup_le fun j ↦ iSup_le fun hj ↦ le_iSup_of_le (j + l)
      (le_iSup_of_le (show j + l ∈ K from ⟨j, hj, rfl⟩) ?_)
    unfold coordSigma
    rw [comap_comp]
    change MeasurableSpace.comap (τ l ∘ (fun ω : ℤ → X ↦ ω (j + l)))
      ‹MeasurableSpace X› ≤ _
    rw [← comap_comp]
    exact comap_mono (hτ l).comap_le
  exact hle _ ⟨D, hD, rfl⟩

private theorem window_approx_real (P : Measure (ℤ → X)) [IsFiniteMeasure P]
    {A : Set (ℤ → X)} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset ℤ) (B : Set (ℤ → X)), MeasurableSet[⨆ i ∈ (I : Set ℤ), coordSigma i] B ∧
      P.real (B ∆ A) < ε := by
  obtain ⟨I, B, hB, happrox⟩ := exists_window_approx P hA (ENNReal.ofReal_pos.2 hε)
  exact ⟨I, B, hB, by simpa only [measureReal_def, ENNReal.toReal_ofReal hε.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).2 happrox⟩

/-- A positive-probability event recurs along any deterministic sequence of shifts tending to
infinity, even if each shifted event loses a set of probability tending to zero. -/
theorem qmix_ae_frequently_shift (P : Measure (ℤ → X)) [IsProbabilityMeasure P]
    (hind : iIndepFun (fun i (ω : ℤ → X) ↦ ω i) P)
    (τ : ℤ → X → X) (hτ : ∀ l, Measurable (τ l))
    (hpres : ∀ l, MeasurePreserving (fun (ω : ℤ → X) i ↦ τ l (ω (i + l))) P P)
    (m : ℕ → ℤ) (hm : Tendsto m atTop atTop)
    {F : Set (ℤ → X)} (hF : MeasurableSet F) (hFpos : 0 < P.real F)
    {E : ℕ → Set (ℤ → X)} (hE : ∀ j, MeasurableSet (E j))
    (herr : Tendsto (fun j ↦ P.real ((fun (ω : ℤ → X) i ↦ τ (m j) (ω (i + m j))) ⁻¹' F \ E j))
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∃ᶠ j in atTop, ω ∈ E j := by
  classical
  let T (l : ℤ) : (ℤ → X) → (ℤ → X) := fun ω i ↦ τ l (ω (i + l))
  suffices hnull : ∀ N : ℕ, P (⋂ j ∈ Ici N, (E j)ᶜ) = 0 by
    have hae : ∀ N : ℕ, ∀ᵐ ω ∂P, ω ∉ ⋂ j ∈ Ici N, (E j)ᶜ := fun N ↦
      ae_iff.2 (by simpa only [not_not, ofPred_mem_eq] using hnull N)
    filter_upwards [ae_all_iff.2 hae] with ω hω
    apply frequently_atTop.2
    intro N
    simpa only [mem_iInter, mem_Ici, mem_compl_iff, not_forall, not_not, exists_prop] using hω N
  intro N
  let A := ⋂ j ∈ Ici N, (E j)ᶜ
  have hA : MeasurableSet A := MeasurableSet.biInter (to_countable _) fun j _ ↦ (hE j).compl
  by_contra hAne
  have hApos : 0 < P.real A := lt_of_le_of_ne measureReal_nonneg
    (fun h ↦ hAne ((measureReal_eq_zero_iff (measure_ne_top P _)).1 h.symm))
  let ε := P.real A * P.real F / 16
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨I, B, hB, hBA⟩ := window_approx_real P hA hε
  obtain ⟨J, D, hD, hDF⟩ := window_approx_real P hF hε
  have hBm := window_measurable hB
  have hDm := window_measurable hD
  have hBclose := (abs_measureReal_sub_le_measureReal_symmDiff hBm.nullMeasurableSet
    hA.nullMeasurableSet).trans_lt hBA
  have hDclose := (abs_measureReal_sub_le_measureReal_symmDiff hDm.nullMeasurableSet
    hF.nullMeasurableSet).trans_lt hDF
  have hBhalf : P.real A / 2 ≤ P.real B := by
    have hεA : ε ≤ P.real A / 16 := by
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hApos.le measureReal_le_one) (by norm_num)
    linarith only [(abs_lt.1 hBclose).1, hεA, hApos]
  have hDhalf : P.real F / 2 ≤ P.real D := by
    have hεF : ε ≤ P.real F / 16 := by
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left hFpos.le measureReal_le_one) (by norm_num)
    linarith only [(abs_lt.1 hDclose).1, hεF, hFpos]
  have hInd := hm.eventually (indep_window_shift P hind hτ hB hD)
  obtain ⟨j, ⟨hj, hjN⟩, hjerr⟩ :=
    ((hInd.and (eventually_ge_atTop N)).and (herr.eventually (gt_mem_nhds hε))).exists
  have hreal : P.real (B ∩ T (m j) ⁻¹' D) = P.real B * P.real D := by
    change P (B ∩ T (m j) ⁻¹' D) = _ at hj
    rw [measureReal_def, hj, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      (hpres (m j)).measureReal_preimage hDm.nullMeasurableSet]
  have hsub : B ∩ T (m j) ⁻¹' D ⊆
      (B ∆ A) ∪ (T (m j) ⁻¹' (D ∆ F)) ∪ (T (m j) ⁻¹' F \ E j) := by
    rintro ω ⟨hωB, hωD⟩
    change T (m j) ω ∈ D at hωD
    have hnot : ω ∈ A → ω ∉ E j :=
      fun ha ↦ mem_iInter.1 (mem_iInter.1 ha j) hjN
    rw [mem_union, mem_union, mem_preimage]
    simp only [mem_symmDiff, Set.mem_sdiff, mem_preimage]
    tauto
  have hupper := (measureReal_mono (μ := P) hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  rw [(hpres (m j)).measureReal_preimage (hDm.symmDiff hF).nullMeasurableSet, hreal] at hupper
  have hlower : (P.real A / 2) * (P.real F / 2) ≤ P.real B * P.real D :=
    mul_le_mul hBhalf hDhalf (by positivity) measureReal_nonneg
  change P.real (T (m j) ⁻¹' F \ E j) < ε at hjerr
  linarith only [hupper, hBA, hDF, hjerr, hlower, hε, show
    (P.real A / 2) * (P.real F / 2) = 4 * ε by unfold ε; ring]

end QuenchedIntermittency
