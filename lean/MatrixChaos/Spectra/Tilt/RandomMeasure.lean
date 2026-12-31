module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.UrysohnsLemma

/-! Measurability of locally finite random measures from their continuous test integrals. -/

public section

open MeasureTheory Set TopologicalSpace
open scoped CompactlySupported ENNReal

namespace MatrixChaos.Spectra

variable {V Ω : Type*} [MetricSpace V] [ProperSpace V] [SecondCountableTopology V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω]

/-- On an open set, countably many nonnegative compactly supported tests determine the mass,
uniformly for all locally finite measures. -/
private theorem exists_open_mass_tests {U : Set V} (hU : IsOpen U) :
    ∃ f : ℕ → C_c(V, ℝ), (∀ n, 0 ≤ f n) ∧
      ∀ μ : Measure V, IsLocallyFiniteMeasure μ →
        μ U = ⨆ n, ENNReal.ofReal (∫ x, f n x ∂μ) := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let K (n : ℕ) : Set V := Subtype.val '' compactCovering U n
  have hc (n : ℕ) : IsCompact (K n) :=
    (isCompact_compactCovering (X := U) n).image continuous_subtype_val
  have hKU (n : ℕ) : K n ⊆ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hcover : ⋃ n, K n = U := by
    ext x
    constructor
    · exact fun hx => let ⟨n, hn⟩ := Set.mem_iUnion.mp hx; hKU n hn
    · intro hx
      obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨x, hx⟩ : U)
      exact Set.mem_iUnion.mpr ⟨n, ⟨⟨x, hx⟩, hn, rfl⟩⟩
  have htest (n : ℕ) := exists_continuousMap_one_of_isCompact_subset_isOpen (hc n) hU (hKU n)
  choose f h1 hcomp hsub hb using htest
  let F (n : ℕ) : C_c(V, ℝ) := ⟨f n, hcomp n⟩
  refine ⟨F, fun n x => (hb n x).1, fun μ hμ => ?_⟩
  have hF (n : ℕ) :
      ENNReal.ofReal (∫ x, F n x ∂μ) = ∫⁻ x, ENNReal.ofReal (F n x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (F n).integrable (.of_forall fun x => (hb n x).1)
  have hle (n : ℕ) (x : V) :
      (K n).indicator 1 x ≤ ENNReal.ofReal (F n x) ∧
        ENNReal.ofReal (F n x) ≤ U.indicator 1 x := by
    change (K n).indicator 1 x ≤ ENNReal.ofReal (f n x) ∧
      ENNReal.ofReal (f n x) ≤ U.indicator 1 x
    constructor
    · by_cases hx : x ∈ K n
      · simp [hx, h1 n hx]
      · simp [hx]
    · by_cases hx : x ∈ U
      · simpa only [Set.indicator_of_mem hx, Pi.one_apply, ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal (hb n x).2
      · have hz := image_eq_zero_of_notMem_tsupport (fun h => hx (hsub n h))
        simp [hx, hz]
  refine le_antisymm ?_ (iSup_le fun n => ?_)
  · have hm : Monotone K := fun _ _ hnm => image_mono (compactCovering_subset U hnm)
    rw [← hcover, hm.measure_iUnion]
    exact iSup_le fun n => (calc
        μ (K n) = ∫⁻ x, (K n).indicator 1 x ∂μ := by rw [lintegral_indicator_one (hc n).measurableSet]
        _ ≤ _ := lintegral_mono fun x => (hle n x).1
        _ = _ := (hF n).symm).trans (le_iSup (fun j => ENNReal.ofReal (∫ x, F j x ∂μ)) n)
  · rw [hF, ← lintegral_indicator_one hU.measurableSet]
    exact lintegral_mono fun x => (hle n x).2

/-- A locally finite measure-valued map is measurable for the evaluation σ-algebra if all its
compactly supported continuous test integrals are measurable. -/
theorem measurable_locallyFiniteMeasure_of_tests {σ : Ω → Measure V}
    (hfin : ∀ ω, IsLocallyFiniteMeasure (σ ω))
    (hT : ∀ f : C_c(V, ℝ), Measurable (fun ω => ∫ x, f x ∂σ ω)) :
    Measurable σ := by
  have hopen (U : Set V) (hU : IsOpen U) : Measurable (fun ω => σ ω U) := by
    obtain ⟨f, _, hf⟩ := exists_open_mass_tests hU
    simpa only [hf _ (hfin _), Function.comp_def] using
      (Measurable.iSup fun n => ENNReal.measurable_ofReal.comp (hT (f n)))
  refine Measure.measurable_of_measurable_coe σ fun A hA => ?_
  let K := compactCovering V
  have hcover : ⋃ n, K n = univ := iUnion_compactCovering V
  have hb (n : ℕ) (A : Set V) (hA : MeasurableSet A) : Measurable (fun ω => σ ω (A ∩ K n)) := by
    have hc : IsCompact (K n) := isCompact_compactCovering V n
    have hK : MeasurableSet (K n) := hc.measurableSet
    have hclosed (U : Set V) (hU : IsOpen U) : Measurable (fun ω => σ ω (U ∩ K n)) := by
      -- Use a bounded open neighborhood of K in the complement calculation.
      obtain ⟨B, hB, hKB, _, hBc⟩ := exists_open_between_and_isCompact_closure hc isOpen_univ
        (Set.subset_univ (K n))
      let O := U ∩ B
      have hO : IsOpen O := hU.inter hB
      have hOK : IsOpen (O \ K n) := hO.sdiff hc.isClosed
      have heq (ω : Ω) : σ ω (U ∩ K n) = σ ω O - σ ω (O \ K n) := by
        let := hfin ω
        have hfinite : σ ω (O \ K n) ≠ ⊤ :=
          ((measure_mono (Set.sdiff_subset.trans (inter_subset_right.trans subset_closure))).trans_lt
            (hBc.measure_lt_top (μ := σ ω))).ne
        rw [← measure_sdiff (by exact sdiff_subset) hOK.measurableSet.nullMeasurableSet hfinite]
        congr 1
        ext x
        constructor
        · intro hx
          exact ⟨⟨hx.1, hKB hx.2⟩, fun h => h.2 hx.2⟩
        · intro hx
          exact ⟨hx.1.1, not_not.mp fun hn => hx.2 ⟨hx.1, hn⟩⟩
      simp only [heq]
      exact (hopen O hO).sub (hopen _ hOK)
    refine MeasurableSet.induction_on_open (C := fun S _ => Measurable (fun ω => σ ω (S ∩ K n)))
      hclosed ?_ ?_ A hA
    · intro S hS hm
      have heq (ω : Ω) : σ ω (Sᶜ ∩ K n) = σ ω (K n) - σ ω (S ∩ K n) := by
        let := hfin ω
        rw [← measure_sdiff inter_subset_right (hS.inter hK).nullMeasurableSet
          ((measure_mono inter_subset_right).trans_lt (hc.measure_lt_top (μ := σ ω))).ne]
        congr 1
        ext x
        simp [and_comm]
      simp only [heq]
      exact ((by simpa only [univ_inter] using hclosed univ isOpen_univ :
        Measurable (fun ω => σ ω (K n)))).sub hm
    · intro S hd hS hm
      simp_rw [iUnion_inter, measure_iUnion (fun i j hij =>
        (hd hij).mono inter_subset_left inter_subset_left) (fun i => (hS i).inter hK)]
      exact Measurable.tsum hm
  have heq (ω : Ω) : σ ω A = ⨆ n, σ ω (A ∩ K n) := by
    have hm : Monotone (fun n => A ∩ K n) := fun _ _ hmn =>
      inter_subset_inter Subset.rfl (compactCovering_subset V hmn)
    rw [← hm.measure_iUnion, ← inter_iUnion, hcover, inter_univ]
  simp only [heq]
  exact Measurable.iSup fun n => hb n A hA

end MatrixChaos.Spectra
