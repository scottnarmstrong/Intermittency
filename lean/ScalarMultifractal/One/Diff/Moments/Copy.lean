module

public import IntermittentField.Exponents.Joining.Copy.Shell
import AnomalousScaling.Weighted.Children.TreeChild
import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable

/-! # A pointwise bound by the conditional copy (Section 14.2, Step 2a)

Source: `sections/14b-one.tex:281-285`. Let `ω'` be the conditional copy of the shells `ω` given
`𝒢 = 𝓕_{>l} ∨ 𝓕_{≤l}(ℝ^d ∖ Q)`. If almost surely `F(ω) ≤ K(ω) H(ω')`, then almost surely
`F ≤ K E[H | 𝒢]`: given `ω`, the variable `H(ω')` has the mean `E[H | 𝒢](ω)`. -/

public section

open MeasureTheory ProbabilityTheory AnomalousScaling AnomalousScaling.Root IntermittentField
open Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Moments

variable {d : ℕ}

/-- `𝒢 = 𝓕_{>l} ∨ 𝓕_{≤l}(ℝ^d ∖ Q)` is contained in the completed σ-algebra of the shells. -/
theorem exterior_le_completedSigma (M : ABKModel d) (l : ℤ) (Q : Set (Vec d)) :
    sigmaGT M l ⊔ sigmaLE M l Qᶜ ≤ completedSigma M :=
  sup_le (completion_le_completedSigma M (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le))
    (sigmaLE_le_completedSigma M _ _)

/-- An event of `𝒢` occurs for `ω` if and only if it occurs for the copy. -/
private theorem ae_mem_iff (M : ABKModel d) (l : ℤ) (Q : Set (Vec d)) {B : Set (ℤ → ShellField d)}
    (hB : MeasurableSet[sigmaGT M l ⊔ sigmaLE M l Qᶜ] B) :
    ∀ᵐ q ∂exjLaw M l Q, (q.1 ∈ B ↔ q.2 ∈ B) := by
  have hle : sigmaGT M l ⊔ sigmaLE M l Qᶜ ≤
      eventuallyMeasurableSpace (exjAlg l Q) (ae M.P.toMeasure) := by
    have h0 : MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0} ≤
        eventuallyMeasurableSpace (exjAlg l Q) (ae M.P.toMeasure) :=
      MeasurableSpace.generateFrom_le fun s hs ↦
        ⟨∅, @MeasurableSet.empty _ (exjAlg l Q), ae_eq_empty.2 hs⟩
    have h1 : exjAlg l Q ≤ eventuallyMeasurableSpace (exjAlg l Q) (ae M.P.toMeasure) :=
      fun s hs ↦ ⟨s, hs, .rfl⟩
    exact sup_le (sup_le (le_sup_left.trans h1) h0) (sup_le (le_sup_right.trans h1) h0)
  obtain ⟨B', hB', hBB⟩ := hle B hB
  have h1 : ∀ᵐ q ∂exjLaw M l Q, (q.1 ∈ B ↔ q.1 ∈ B') := by
    have h := (measurable_fst (α := ℤ → ShellField d) (β := ℤ → ShellField d)).quasiMeasurePreserving
      (exjLaw M l Q)
    rw [exjLaw_map_fst] at h
    exact h.ae (hBB.mono fun ω h ↦ iff_of_eq h)
  have h2 : ∀ᵐ q ∂exjLaw M l Q, (q.2 ∈ B ↔ q.2 ∈ B') := by
    have h := (measurable_snd (α := ℤ → ShellField d) (β := ℤ → ShellField d)).quasiMeasurePreserving
      (exjLaw M l Q)
    rw [exjLaw_map_snd] at h
    exact h.ae (hBB.mono fun ω h ↦ iff_of_eq h)
  have h3 : ∀ᵐ q ∂exjLaw M l Q, B'.indicator (1 : (ℤ → ShellField d) → ℝ) q.1 = B'.indicator (1 : (ℤ → ShellField d) → ℝ) q.2 :=
    excopy_ae_eq (f := B'.indicator (1 : (ℤ → ShellField d) → ℝ)) M.P.toMeasure (exjAlg_le_pi l Q)
      ((measurable_const (α := ℝ)).indicator hB')
  filter_upwards [h1, h2, h3] with q h1 h2 h3
  rw [h1, h2]
  by_cases ha : q.1 ∈ B' <;> by_cases hb : q.2 ∈ B' <;> simp_all

/-- The mean of `H` over the regular conditional probability is the conditional expectation. -/
private theorem ae_kernel_eq_condLExp (M : ABKModel d) (l : ℤ) (Q : Set (Vec d))
    {H : (ℤ → ShellField d) → ℝ≥0∞} (hH : Measurable H) :
    (fun ω ↦ ∫⁻ y, H y ∂condExpKernel M.P.toMeasure (exjAlg l Q) ω) =ᵐ[completedLaw M]
      condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) H := by
  have hle := exterior_le_completedSigma M l Q
  have hK : Measurable[exjAlg l Q] fun ω ↦ ∫⁻ y, H y ∂condExpKernel M.P.toMeasure (exjAlg l Q) ω :=
    hH.lintegral_kernel
  refine ae_eq_condLExp hle (completedLaw M) H (hK.mono (exjAlg_le_sigma M l Q) le_rfl)
    fun B hB ↦ ?_
  obtain ⟨B', -, hB'm, hBB⟩ := (show NullMeasurableSet B M.P.toMeasure from
    hle B hB).exists_measurable_superset_ae_eq
  have hrestr (T : (ℤ → ShellField d) → ℝ≥0∞) (hT : Measurable T) :
      ∫⁻ ω in B, T ω ∂completedLaw M = ∫⁻ ω, B'.indicator 1 ω * T ω ∂M.P.toMeasure := by
    have e1 : ∫⁻ ω in B, T ω ∂completedLaw M = ∫⁻ ω in B', T ω ∂completedLaw M :=
      setLIntegral_congr hBB.symm
    rw [e1, ← lintegral_indicator (pi_le_completedSigma M _ hB'm)]
    have e2 : ∫⁻ ω, B'.indicator T ω ∂completedLaw M = ∫⁻ ω, B'.indicator T ω ∂M.P.toMeasure :=
      Weighted.wtChildren_lintegral_completedLaw M (hT.indicator hB'm)
    rw [e2]
    refine lintegral_congr fun ω ↦ ?_
    by_cases h : ω ∈ B' <;> simp [h]
  rw [hrestr _ (hK.mono (exjAlg_le_pi l Q) le_rfl), hrestr _ hH]
  have h1 : Measurable (B'.indicator (1 : (ℤ → ShellField d) → ℝ≥0∞)) := measurable_const.indicator hB'm
  rw [← excopy_lintegral_prod M.P.toMeasure (exjAlg_le_pi l Q) h1 hH]
  have h2 : ∫⁻ ω, B'.indicator 1 ω * H ω ∂M.P.toMeasure =
      ∫⁻ q, B'.indicator 1 q.2 * H q.2 ∂exjLaw M l Q := by
    rw [← exjLaw_map_snd M l Q]
    exact lintegral_map (h1.mul hH) measurable_snd
  rw [h2]
  have hB'G : MeasurableSet[sigmaGT M l ⊔ sigmaLE M l Qᶜ] B' := by
    have hN : MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0} ≤
        sigmaGT M l ⊔ sigmaLE M l Qᶜ := le_sup_right.trans le_sup_left
    have e : B' = (B \ (B \ B')) ∪ (B' \ B) := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff]
      tauto
    rw [e]
    refine MeasurableSet.union (hB.diff (hN _ ?_)) (hN _ ?_)
    · exact MeasurableSpace.measurableSet_generateFrom (ae_le_set.1 hBB.symm.le)
    · exact MeasurableSpace.measurableSet_generateFrom (ae_le_set.1 hBB.le)
  refine lintegral_congr_ae ((ae_mem_iff M l Q hB'G).mono fun q hq ↦ ?_)
  by_cases h : q.1 ∈ B'
  · simp [h, hq.1 h]
  · simp [h, mt hq.2 h]

/-- The bound by the copy for Borel measurable functions. -/
private theorem ae_le_mul_condLExp_of_measurable (M : ABKModel d) (l : ℤ) (Q : Set (Vec d))
    {F K H : (ℤ → ShellField d) → ℝ≥0∞} (hF : Measurable F) (hK : Measurable K) (hH : Measurable H)
    (h : ∀ᵐ q ∂exjLaw M l Q, F q.1 ≤ K q.1 * H q.2) :
    ∀ᵐ ω ∂completedLaw M, F ω ≤
      K ω * condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) H ω := by
  set κ : (ℤ → ShellField d) → ℝ≥0∞ :=
    fun ω ↦ ∫⁻ y, H y ∂condExpKernel M.P.toMeasure (exjAlg l Q) ω with hκ
  have hκm : Measurable κ := (hH.lintegral_kernel).mono (exjAlg_le_pi l Q) le_rfl
  have hmain : F ≤ᵐ[M.P.toMeasure] fun ω ↦ K ω * κ ω := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hF.aemeasurable fun B hB _ ↦ ?_
    have h1 : Measurable (B.indicator (1 : (ℤ → ShellField d) → ℝ≥0∞)) := measurable_const.indicator hB
    have e (T : (ℤ → ShellField d) → ℝ≥0∞) :
        ∫⁻ ω in B, T ω ∂M.P.toMeasure = ∫⁻ ω, B.indicator 1 ω * T ω ∂M.P.toMeasure := by
      rw [← lintegral_indicator hB]
      refine lintegral_congr fun ω ↦ ?_
      by_cases h : ω ∈ B <;> simp [h]
    rw [e, e]
    calc ∫⁻ ω, B.indicator 1 ω * F ω ∂M.P.toMeasure
        = ∫⁻ q, B.indicator 1 q.1 * F q.1 ∂exjLaw M l Q := by
          rw [← exjLaw_map_fst M l Q]
          exact lintegral_map (h1.mul hF) measurable_fst
      _ ≤ ∫⁻ q, (B.indicator 1 q.1 * K q.1) * H q.2 ∂exjLaw M l Q :=
          lintegral_mono_ae (h.mono fun q hq ↦ by rw [mul_assoc]; exact mul_le_mul' le_rfl hq)
      _ = ∫⁻ ω, (B.indicator 1 ω * K ω) * κ ω ∂M.P.toMeasure :=
          excopy_lintegral_prod M.P.toMeasure (exjAlg_le_pi l Q) (h1.mul hK) hH
      _ = _ := lintegral_congr fun ω ↦ mul_assoc _ _ _
  have hmain' : ∀ᵐ ω ∂completedLaw M, F ω ≤ K ω * κ ω := ae_iff.2 (ae_iff.1 hmain)
  filter_upwards [hmain', ae_kernel_eq_condLExp M l Q hH] with ω h1 h2
  rwa [← h2]

/-- **The bound by the copy.** If `F(ω) ≤ K(ω) H(ω')` almost surely for the conditional copy `ω'` of
`ω` given `𝒢 = 𝓕_{>l} ∨ 𝓕_{≤l}(ℝ^d ∖ Q)`, then `F ≤ K E[H | 𝒢]` almost surely. -/
theorem ae_le_mul_condLExp_of_copy (M : ABKModel d) (l : ℤ) (Q : Set (Vec d))
    {F K H : (ℤ → ShellField d) → ℝ≥0∞} (hF : AEMeasurable F M.P.toMeasure)
    (hK : AEMeasurable K M.P.toMeasure) (hH : AEMeasurable H M.P.toMeasure)
    (h : ∀ᵐ q ∂exjLaw M l Q, F q.1 ≤ K q.1 * H q.2) :
    ∀ᵐ ω ∂completedLaw M, F ω ≤
      K ω * condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) H ω := by
  have h1 {p : (ℤ → ShellField d) → Prop} (hp : ∀ᵐ ω ∂M.P.toMeasure, p ω) :
      ∀ᵐ q ∂exjLaw M l Q, p q.1 := by
    have h := (measurable_fst (α := ℤ → ShellField d) (β := ℤ → ShellField d)).quasiMeasurePreserving
      (exjLaw M l Q)
    rw [exjLaw_map_fst] at h
    exact h.ae hp
  have h2 {p : (ℤ → ShellField d) → Prop} (hp : ∀ᵐ ω ∂M.P.toMeasure, p ω) :
      ∀ᵐ q ∂exjLaw M l Q, p q.2 := by
    have h := (measurable_snd (α := ℤ → ShellField d) (β := ℤ → ShellField d)).quasiMeasurePreserving
      (exjLaw M l Q)
    rw [exjLaw_map_snd] at h
    exact h.ae hp
  have hc {f g : (ℤ → ShellField d) → ℝ≥0∞} (hfg : f =ᵐ[M.P.toMeasure] g) : f =ᵐ[completedLaw M] g :=
    ae_iff.2 (ae_iff.1 hfg)
  have key := ae_le_mul_condLExp_of_measurable M l Q hF.measurable_mk hK.measurable_mk hH.measurable_mk
    (by
      filter_upwards [h, h1 hF.ae_eq_mk, h1 hK.ae_eq_mk, h2 hH.ae_eq_mk] with q h hF hK hH
      rwa [← hF, ← hK, ← hH])
  filter_upwards [key, hc hF.ae_eq_mk, hc hK.ae_eq_mk,
    condLExp_congr_ae (mΩ := sigmaGT M l ⊔ sigmaLE M l Qᶜ) (hc hH.ae_eq_mk)] with ω h hF hK hH
  rwa [hF, hK, hH]

end ScalarMultifractal.One.Diff.Moments
