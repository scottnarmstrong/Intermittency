module

public import IntermittentField.Exponents.Joining.Copy.Shell
public import AnomalousScaling.Frozen.Defs.IsShellModel
import AnomalousScaling.Common.SubGaussian.Cond.Law
import AnomalousScaling.Weighted.Leaf.Sample
import IntermittentField.Exponents.Maximal.Sigma
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # The resampled test

`sections/12-order.tex:511` (Step 8.4). Let `ω'` be a copy of the shells `ω`, given the shells of scale above `k` and
the shells of scale at most `k` off a set `Q`. A variable `Z` which is measurable with respect to the shells of scale
at most `k` on a set `W` far from the complement of `Q` is independent of `ω'`. So the mean of `Z` over an event on
which `ω'` fails a test is at most the product of the mean of `Z` and of the probability of the failure; events of
small probability are treated by the Cauchy-Schwarz inequality. -/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling AnomalousScaling.Root
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.OrderLocalWindow

variable {d : ℕ}

/-- A set whose cylinder lies in a measurable subset of the product has a measurable cover, over which the
integrals are at most those over the subset of the product. -/
private theorem exists_cover_of_compProd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Kernel Ω Ω} [IsMarkovKernel K] {H : Set (Ω × Ω)} (hH : MeasurableSet H)
    {T : Set Ω} (hT : ∀ ω ∈ T, ∀ y, (ω, y) ∈ H) :
    ∃ N, MeasurableSet N ∧ T ⊆ N ∧ ∀ f : Ω → ℝ≥0∞, Measurable f →
      ∫⁻ ω, N.indicator f ω ∂P ≤ ∫⁻ q, H.indicator (fun q ↦ f q.1) q ∂(P ⊗ₘ K) := by
  have hm : Measurable fun ω ↦ K ω (Prod.mk ω ⁻¹' H) := Kernel.measurable_kernel_prodMk_left hH
  refine ⟨{ω | 1 ≤ K ω (Prod.mk ω ⁻¹' H)}, measurableSet_le measurable_const hm, fun ω hω ↦ ?_,
    fun f hf ↦ ?_⟩
  · have h : Prod.mk ω ⁻¹' H = Set.univ := Set.eq_univ_of_forall (hT ω hω)
    change 1 ≤ K ω (Prod.mk ω ⁻¹' H)
    rw [h, measure_univ]
  · rw [Measure.lintegral_compProd (f := H.indicator fun q ↦ f q.1) ((hf.comp measurable_fst).indicator hH)]
    refine lintegral_mono fun ω ↦ ?_
    have h : ∫⁻ y, H.indicator (fun q : Ω × Ω ↦ f q.1) (ω, y) ∂K ω = f ω * K ω (Prod.mk ω ⁻¹' H) := by
      rw [← lintegral_indicator_const (measurable_prodMk_left hH)]
      exact lintegral_congr fun y ↦ rfl
    rw [h]
    refine Set.indicator_le (g := fun ω ↦ f ω * K ω (Prod.mk ω ⁻¹' H)) (fun ω hω ↦ ?_) ω
    exact (mul_one (f ω)).symm.trans_le (mul_le_mul' le_rfl hω)

/-- A variable of the shells of scale at most `k` on `W` is independent of the common σ-algebra of the two
samples, if `W` is at distance `√d 3^k` from the complement of `Q`. -/
private theorem condLExp_of_far (M : ABKModel d) (hrange : PointRangeDependence M) {k : ℤ}
    {Q W : Set (Vec d)} (hQ : MeasurableSet Q) (hW : MeasurableSet W)
    (hdist : ∀ x ∈ W, ∀ y ∉ Q, Real.sqrt d * (3 : ℝ) ^ k ≤ Book.Ch02.vecNorm (x - y))
    {Z : (ℤ → ShellField d) → ℝ≥0∞} (hZ : Measurable Z) (hZ' : Measurable[sigmaLE M k W] Z) :
    ∀ᵐ ω ∂completedLaw M, condLExp (sigmaGT M k ⊔ sigmaLE M k Qᶜ) (completedLaw M) Z ω =
      ∫⁻ ω, Z ω ∂M.P.toMeasure := by
  have hle : sigmaGT M k ⊔ sigmaLE M k Qᶜ ≤ completedSigma M :=
    sup_le (completion_le_completedSigma M (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le))
      (sigmaLE_le_completedSigma M _ _)
  have hind : @Indep _ (sigmaGT M k ⊔ sigmaLE M k Qᶜ) (MeasurableSpace.comap Z inferInstance)
      (completedSigma M) (completedLaw M) :=
    (Indep_iff _ _ _).2 fun s t hs ht ↦ (Indep_iff _ _ _).1
      (exmax_indep_sigma M hrange k hW hQ.compl fun x hx y hy ↦ hdist x hx y hy).symm s t hs
      (hZ'.comap_le _ ht)
  have h := SubGaussian.condLExp_comp_of_indep (mΩ := completedSigma M) (μ := completedLaw M) hle
    (hZ.mono (pi_le_completedSigma M) le_rfl) hind
    (f := fun q : (ℤ → ShellField d) × ℝ≥0∞ ↦ q.2)
    (@measurable_snd _ _ (sigmaGT M k ⊔ sigmaLE M k Qᶜ) _)
  filter_upwards [h] with ω hω
  rw [hω, Weighted.leaf_lintegral_completedLaw M hZ]

/-- The discarded part for a Borel variable: if the event `T` forces, almost surely for the pair `(ω, ω')`, that `ω'`
fails the test (`ω' ∈ E`) or that one of the two samples lies in a small event, then `T` has a measurable
cover over which the mean of `Z` is at most `P[E] E[Z] + E[Z²]^(1/2) (P[R₁] + P[R₂])^(1/2)`. -/
private theorem exists_discard_cover_of_measurable (M : ABKModel d) (hrange : PointRangeDependence M) {k : ℤ}
    {Q W : Set (Vec d)} (hQ : MeasurableSet Q) (hW : MeasurableSet W)
    (hdist : ∀ x ∈ W, ∀ y ∉ Q, Real.sqrt d * (3 : ℝ) ^ k ≤ Book.Ch02.vecNorm (x - y))
    {Z : (ℤ → ShellField d) → ℝ≥0∞} (hZ : Measurable Z) (hZ' : Measurable[sigmaLE M k W] Z)
    {E R₁ R₂ T : Set (ℤ → ShellField d)}
    (h : ∀ᵐ q ∂exjLaw M k Q, q.1 ∈ T → q.2 ∈ E ∨ q.1 ∈ R₁ ∨ q.2 ∈ R₂) :
    ∃ N, MeasurableSet N ∧ T ⊆ N ∧ ∫⁻ ω, N.indicator Z ω ∂M.P.toMeasure ≤
      M.P.toMeasure E * ∫⁻ ω, Z ω ∂M.P.toMeasure +
        (∫⁻ ω, Z ω ^ 2 ∂M.P.toMeasure) ^ (1 / 2 : ℝ) *
          (M.P.toMeasure R₁ + M.P.toMeasure R₂) ^ (1 / 2 : ℝ) := by
  let P := M.P.toMeasure
  let μ := exjLaw M k Q
  let B := toMeasurable μ {q | ¬(q.1 ∈ T → q.2 ∈ E ∨ q.1 ∈ R₁ ∨ q.2 ∈ R₂)}
  let H₁ : Set ((ℤ → ShellField d) × (ℤ → ShellField d)) := Prod.snd ⁻¹' toMeasurable P E
  let H₂ : Set ((ℤ → ShellField d) × (ℤ → ShellField d)) :=
    B ∪ (Prod.fst ⁻¹' toMeasurable P R₁ ∪ Prod.snd ⁻¹' toMeasurable P R₂)
  have hB : μ B = 0 := (measure_toMeasurable _).trans (ae_iff.1 h)
  have hH₁ : MeasurableSet H₁ := measurable_snd (measurableSet_toMeasurable _ _)
  have hH₂ : MeasurableSet H₂ := (measurableSet_toMeasurable _ _).union
    ((measurable_fst (measurableSet_toMeasurable _ _)).union (measurable_snd (measurableSet_toMeasurable _ _)))
  have hT : ∀ ω ∈ T, ∀ y, (ω, y) ∈ H₁ ∪ H₂ := by
    intro ω hω y
    by_contra hn
    simp only [H₁, H₂, Set.mem_union, not_or] at hn
    refine hn.2.1 (subset_toMeasurable _ _ fun hq ↦ ?_)
    rcases hq hω with hq | hq | hq
    · exact hn.1 (subset_toMeasurable _ _ hq)
    · exact hn.2.2.1 (subset_toMeasurable _ _ hq)
    · exact hn.2.2.2 (subset_toMeasurable _ _ hq)
  obtain ⟨N, hN, hTN, HN⟩ := exists_cover_of_compProd (P := P) (K := excopyKernel P (exjAlg_le_pi k Q))
    (hH₁.union hH₂) hT
  refine ⟨N, hN, hTN, (HN Z hZ).trans ?_⟩
  change ∫⁻ q, (H₁ ∪ H₂).indicator (fun q ↦ Z q.1) q ∂μ ≤ _
  have hZ₁ : Measurable fun q : (ℤ → ShellField d) × (ℤ → ShellField d) ↦ Z q.1 := hZ.comp measurable_fst
  have hsplit : ∫⁻ q, (H₁ ∪ H₂).indicator (fun q ↦ Z q.1) q ∂μ ≤
      ∫⁻ q, H₁.indicator (fun q ↦ Z q.1) q ∂μ + ∫⁻ q, H₂.indicator (fun q ↦ Z q.1) q ∂μ := by
    rw [← lintegral_add_left (hZ₁.indicator hH₁)]
    refine lintegral_mono fun q ↦ ?_
    by_cases h₁ : q ∈ H₁ <;> by_cases h₂ : q ∈ H₂ <;> simp [h₁, h₂]
  refine hsplit.trans (add_le_add ?_ ?_)
  · -- the failure of the test is independent of `Z`
    have hI : Measurable ((toMeasurable P E).indicator (1 : (ℤ → ShellField d) → ℝ≥0∞)) :=
      measurable_one.indicator (measurableSet_toMeasurable _ _)
    have hc := exjLaw_cond_le M k Q (G := Set.univ) MeasurableSet.univ
      (c := ∫⁻ ω, Z ω ∂M.P.toMeasure) hZ hI
      ((condLExp_of_far M hrange hQ hW hdist hZ hZ').mono fun ω hω _ ↦ hω.le)
    rw [lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable, mul_comm] at hc
    refine le_trans (lintegral_mono fun q ↦ ?_) hc
    by_cases hq : q.2 ∈ toMeasurable P E
    · have : q ∈ H₁ := hq
      simp [hq, this]
    · have : q ∉ H₁ := hq
      simp [this]
  · -- the small events
    have hμ₂ : μ H₂ ≤ P R₁ + P R₂ := by
      refine (measure_union_le _ _).trans ?_
      rw [hB, zero_add]
      refine (measure_union_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
      · rw [← Measure.map_apply measurable_fst (measurableSet_toMeasurable _ _), exjLaw_map_fst,
          measure_toMeasurable]
      · rw [← Measure.map_apply measurable_snd (measurableSet_toMeasurable _ _), exjLaw_map_snd,
          measure_toMeasurable]
    have hq2 : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
    have hHol := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq2 hZ₁.aemeasurable
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hH₂).aemeasurable
    have h₁ : ∫⁻ q, Z q.1 ^ (2 : ℝ) ∂μ = ∫⁻ ω, Z ω ^ 2 ∂P := by
      simp only [ENNReal.rpow_two]
      change _ = ∫⁻ ω, Z ω ^ 2 ∂M.P.toMeasure
      rw [← exjLaw_map_fst M k Q, lintegral_map (hZ.pow_const 2) measurable_fst]
    have h₂ : ∫⁻ q, H₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) q ^ (2 : ℝ) ∂μ = μ H₂ := by
      rw [← lintegral_indicator_one hH₂]
      exact lintegral_congr fun q ↦ by by_cases hq : q ∈ H₂ <;> simp [hq]
    rw [h₁, h₂] at hHol
    refine le_trans (lintegral_mono fun q ↦ ?_) (hHol.trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hμ₂ (by norm_num))))
    by_cases hq : q ∈ H₂ <;> simp [hq]

/-- A variable of the completed σ-algebra of the shells of scale at most `k` on `W` has a Borel version, which
is still measurable for that σ-algebra. -/
private theorem exists_borel_version (M : ABKModel d) (k : ℤ) (W : Set (Vec d))
    {Z : (ℤ → ShellField d) → ℝ≥0∞} (hZ : Measurable[sigmaLE M k W] Z) :
    ∃ Z' : (ℤ → ShellField d) → ℝ≥0∞, Measurable Z' ∧ Measurable[sigmaLE M k W] Z' ∧
      Z =ᵐ[M.P.toMeasure] Z' := by
  have hnull : NullMeasurable Z M.P.toMeasure := hZ.mono (sigmaLE_le_completedSigma M _ _) le_rfl
  have hae := hnull.aemeasurable
  have h0 {s : Set (ℤ → ShellField d)} (hs : M.P.toMeasure s = 0) : MeasurableSet[sigmaLE M k W] s :=
    (show MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0} ≤ sigmaLE M k W from le_sup_right) _
      (MeasurableSpace.measurableSet_generateFrom hs)
  refine ⟨hae.mk Z, hae.measurable_mk, fun B hB ↦ ?_, hae.ae_eq_mk⟩
  let A := {ω | ¬Z ω = hae.mk Z ω}
  have hA : M.P.toMeasure A = 0 := ae_iff.1 hae.ae_eq_mk
  have he : hae.mk Z ⁻¹' B = Z ⁻¹' B \ A ∪ hae.mk Z ⁻¹' B ∩ A := by
    ext ω
    by_cases hω : ω ∈ A
    · simp [hω]
    · have h : Z ω = hae.mk Z ω := not_not.1 hω
      simp [hω, h]
  rw [he]
  exact ((hZ hB).diff (h0 hA)).union (h0 (measure_mono_null Set.inter_subset_right hA))

/-- **The discarded part** (Step 8.4). If the event `T` forces, almost surely for the pair `(ω, ω')`, that `ω'`
fails the test (`ω' ∈ E`) or that one of the two samples lies in a small event, then `T` has a measurable
cover over which the mean of `Z` is at most `P[E] E[Z] + E[Z²]^(1/2) (P[R₁] + P[R₂])^(1/2)`. -/
theorem exists_discard_cover (M : ABKModel d) (hrange : PointRangeDependence M) {k : ℤ}
    {Q W : Set (Vec d)} (hQ : MeasurableSet Q) (hW : MeasurableSet W)
    (hdist : ∀ x ∈ W, ∀ y ∉ Q, Real.sqrt d * (3 : ℝ) ^ k ≤ Book.Ch02.vecNorm (x - y))
    {Z : (ℤ → ShellField d) → ℝ≥0∞} (hZ : Measurable[sigmaLE M k W] Z)
    {E R₁ R₂ T : Set (ℤ → ShellField d)}
    (h : ∀ᵐ q ∂exjLaw M k Q, q.1 ∈ T → q.2 ∈ E ∨ q.1 ∈ R₁ ∨ q.2 ∈ R₂) :
    ∃ N, MeasurableSet N ∧ T ⊆ N ∧ ∫⁻ ω, N.indicator Z ω ∂M.P.toMeasure ≤
      M.P.toMeasure E * ∫⁻ ω, Z ω ∂M.P.toMeasure +
        (∫⁻ ω, Z ω ^ 2 ∂M.P.toMeasure) ^ (1 / 2 : ℝ) *
          (M.P.toMeasure R₁ + M.P.toMeasure R₂) ^ (1 / 2 : ℝ) := by
  obtain ⟨Z', hZ', hZ'', he⟩ := exists_borel_version M k W hZ
  obtain ⟨N, hN, hTN, HN⟩ := exists_discard_cover_of_measurable M hrange hQ hW hdist hZ' hZ'' h
  refine ⟨N, hN, hTN, ?_⟩
  have h₁ : ∫⁻ ω, N.indicator Z ω ∂M.P.toMeasure = ∫⁻ ω, N.indicator Z' ω ∂M.P.toMeasure :=
    lintegral_congr_ae (he.mono fun ω hω ↦ by simp only [Set.indicator, hω])
  have h₂ : ∫⁻ ω, Z ω ^ 2 ∂M.P.toMeasure = ∫⁻ ω, Z' ω ^ 2 ∂M.P.toMeasure :=
    lintegral_congr_ae (he.mono fun ω hω ↦ by simp only [hω])
  rw [h₁, h₂, lintegral_congr_ae he]
  exact HN

end QuenchedIntermittency.OrderLocalWindow
