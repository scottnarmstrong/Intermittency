module

public import AnomalousScaling.Frozen.Defs.PointRangeDependence
import AnomalousScaling.Model.Core.Facts
import QuenchedIntermittency.Lower.Bad.Resampling

/-!
# Local events of separated regions

Source: `sections/07-levels.tex:118` (proof of Proposition 7.5, Step 4: "by the independence given `𝒢_I`, all `m`
surfaces fail with probability at most ..."). The tests of a surface are functions of the shells of index at most `l`
near the surface, but they need not be measurable. A local event is contained, up to a null set, in a measurable local
event of the same probability. So for outer probabilities `P(⋂ F_t) ≤ ∏ P(F_t)`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling IntermittentField QuenchedIntermittency
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

/-- An event which almost surely does not change when `ω` is replaced by its conditional copy given `m` is contained, up to
a null set, in an `m`-measurable event of probability at most its own. -/
private theorem exists_measurable_hull {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ) {F : Set Ω}
    (h : ∀ᵐ q ∂excopyLaw P hm, q.1 ∈ F → q.2 ∈ F) :
    ∃ H : Set Ω, MeasurableSet[m] H ∧ P H ≤ P F ∧ ∀ᵐ ω ∂P, ω ∈ F → ω ∈ H := by
  set K := toMeasurable P F with hK
  have hKm : MeasurableSet K := measurableSet_toMeasurable P F
  have hk : Measurable[m] fun ω ↦ condExpKernel P m ω K :=
    @Kernel.measurable_coe Ω Ω m mΩ (condExpKernel P m) _ hKm
  refine ⟨{ω | 1 ≤ condExpKernel P m ω K}, hk measurableSet_Ici, ?_, ?_⟩
  · have h1 := excopy_lintegral_kernel P hm (H := K.indicator 1) (measurable_one.indicator hKm)
    simp only [lintegral_indicator_one hKm] at h1
    calc _ ≤ ∫⁻ ω, condExpKernel P m ω K ∂P := by
          have h2 := mul_meas_ge_le_lintegral₀ (μ := P) (hk.mono hm le_rfl).aemeasurable 1
          rwa [one_mul] at h2
      _ = P F := by rw [h1, hK, measure_toMeasurable]
  · rw [excopyLaw] at h
    filter_upwards [Measure.ae_ae_of_ae_compProd h] with ω hω hF
    rw [excopyKernel_apply] at hω
    have h1 : condExpKernel P m ω K = 1 := by
      refine (prob_compl_eq_zero_iff hKm).1 (ae_iff.1 ?_)
      filter_upwards [hω] with ω' h'
      exact subset_toMeasurable P F (h' hF)
    exact h1.ge

/-- **Local events of separated regions.** The event `F_t` depends, among the environments of a full event `G`, only on the
shells of index at most `l` in `U_t`, and the regions `U_t` are at distance at least `√d 3^l`. Then
`P(⋂_t F_t) ≤ ∏_t P(F_t)` for the outer probabilities. -/
theorem measure_iInter_le_of_local {d : ℕ} (M : ABKModel d) (hrange : PointRangeDependence M) {T : ℕ} (l : ℤ)
    (U : Fin T → Set (Vec d))
    (hsep : ∀ s t, s ≠ t → ∀ x ∈ U s, ∀ y ∈ U t, Real.sqrt d * (3 : ℝ) ^ l ≤ Book.Ch02.vecNorm (x - y))
    {G : Set (ℤ → ShellField d)} (hG : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ G) (F : Fin T → Set (ℤ → ShellField d))
    (hF : ∀ t, ∀ ω ∈ G, ∀ ω' ∈ G, (∀ k ≤ l, ∀ x ∈ U t, ω k x = ω' k x) → ω ∈ F t → ω' ∈ F t) :
    M.P.toMeasure (⋂ t, F t) ≤ ∏ t, M.P.toMeasure (F t) := by
  classical
  let V (t : Fin T) (k : ℤ) : Set (Vec d) := if k ≤ l then U t else ∅
  obtain ⟨μ, hμ, hfst, hind, hsnd, hpair, hag⟩ := qilowB_annular_resampling M hrange V fun k s t hst x hx y hy ↦ by
    simp only [V] at hx hy
    split_ifs at hx hy with hk
    · exact (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hk) (Real.sqrt_nonneg _)).trans
        (hsep s t hst x hx y hy)
    · exact absurd hx (Set.notMem_empty x)
  have hm (t : Fin T) : Measurable fun q : (ℤ → ShellField d) × (Fin T → ℤ → ShellField d) ↦ (q.1, q.2 t) :=
    measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd)
  have hex (t : Fin T) : ∃ H : Set (ℤ → ShellField d), MeasurableSet[qilowB_observations (V t)] H ∧
      M.P.toMeasure H ≤ M.P.toMeasure (F t) ∧ ∀ᵐ ω ∂M.P.toMeasure, ω ∈ F t → ω ∈ H := by
    refine exists_measurable_hull M.P.toMeasure (qilowB_observations_le (V t)) ?_
    obtain ⟨D, hDU, hD, hUD⟩ :=
      (TopologicalSpace.IsSeparable.of_separableSpace (U t)).exists_countable_dense_subset
    have hdiag : MeasurableSet {q : (ℤ → ShellField d) × (ℤ → ShellField d) |
        ∀ k ≤ l, ∀ x ∈ D, q.1 k x = q.2 k x} := by
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.biInter hD fun x _ ↦ ?_
      have hx : Measurable fun ω : ℤ → ShellField d ↦ ω k x := (ShellField.measurable_eval x).comp (measurable_pi_apply k)
      have : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
      exact measurableSet_eq_fun (hx.comp measurable_fst) (hx.comp measurable_snd)
    have h3 : ∀ᵐ q ∂excopyLaw M.P.toMeasure (qilowB_observations_le (V t)), ∀ k ≤ l, ∀ x ∈ D, q.1 k x = q.2 k x := by
      rw [← hpair t, ae_map_iff (hm t).aemeasurable hdiag]
      filter_upwards [hag] with q hq k hk x hx
      exact hq t k (by simpa only [V, ite_eq_left hk] using hDU hx)
    have h4 : ∀ᵐ q ∂excopyLaw M.P.toMeasure (qilowB_observations_le (V t)), q.1 ∈ G :=
      ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (by rw [excopy_map_fst]; exact hG)
    have h5 : ∀ᵐ q ∂excopyLaw M.P.toMeasure (qilowB_observations_le (V t)), q.2 ∈ G :=
      ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable (by rw [excopy_map_snd]; exact hG)
    filter_upwards [h3, h4, h5] with q hq hq1 hq2
    exact hF t _ hq1 _ hq2 fun k hk x hx ↦ Set.EqOn.closure (s := D) (fun y hy ↦ hq k hk y hy)
      (q.1 k).1.1.continuous (q.2 k).1.1.continuous (hUD hx)
  choose H hHm hHF hFH using hex
  have hH (t : Fin T) : MeasurableSet (H t) := qilowB_observations_le (V t) _ (hHm t)
  have h6 (t : Fin T) : ∀ᵐ q ∂μ, q.1 ∈ H t → q.2 t ∈ H t := by
    have h := excopy_ae_eq M.P.toMeasure (qilowB_observations_le (V t)) (f := (H t).indicator fun _ ↦ (1 : ℝ))
      ((@measurable_const ℝ _ _ (qilowB_observations (V t)) 1).indicator (hHm t))
    rw [← hpair t] at h
    filter_upwards [ae_of_ae_map (hm t).aemeasurable h] with q hq hq1
    by_contra hq2
    simp [Set.indicator_of_mem hq1, Set.indicator_of_notMem hq2] at hq
  calc M.P.toMeasure (⋂ t, F t) ≤ M.P.toMeasure (⋂ t, H t) := by
        refine measure_mono_ae ?_
        filter_upwards [ae_all_iff.2 hFH] with ω hω h
        exact Set.mem_iInter.2 fun t ↦ hω t (Set.mem_iInter.1 h t)
    _ = μ (Prod.fst ⁻¹' ⋂ t, H t) := by rw [← hfst, Measure.map_apply measurable_fst (MeasurableSet.iInter hH)]
    _ ≤ μ (⋂ t ∈ Finset.univ, (fun q : (ℤ → ShellField d) × (Fin T → ℤ → ShellField d) ↦ q.2 t) ⁻¹' H t) := by
        refine measure_mono_ae ?_
        filter_upwards [ae_all_iff.2 h6] with q hq h
        exact Set.mem_iInter₂.2 fun t _ ↦ hq t (Set.mem_iInter.1 h t)
    _ = ∏ t, μ ((fun q : (ℤ → ShellField d) × (Fin T → ℤ → ShellField d) ↦ q.2 t) ⁻¹' H t) :=
        (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind) Finset.univ fun t _ ↦ hH t
    _ ≤ ∏ t, M.P.toMeasure (F t) := by
        refine Finset.prod_le_prod fun t _ ↦ ?_
        refine le_trans (le_of_eq ?_) (hHF t)
        rw [← hsnd t]
        exact (Measure.map_apply ((measurable_pi_apply t).comp measurable_snd) (hH t)).symm

end ScalarMultifractal.Levels.OneParent
