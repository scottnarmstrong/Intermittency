module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
import MatrixChaos.Energy.Sing.Peyriere
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # The restart of a random measure with a given density in the mean (`12-spectra.tex:173`)

Let `σ` be a random measure such that `E [σ(Q); A] = E [∫_Q W dx; A]` for the events `A` of a
σ-algebra `m`, where `W > 0` is jointly measurable for `m` and the position. Then the measure
`W⁻¹ σ` has conditional mean the Lebesgue measure given `m`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {W : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞}

private theorem setLIntegral_eq_of_mean_density (hm : m ≤ mΩ) (hσ : Measurable σ)
    (hfin : ∀ ω, IsLocallyFiniteMeasure (σ ω)) (hW : Measurable[m.prod inferInstance] W)
    (hrect : ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
      MeasurableSet[m] A → ∫⁻ ω in A, σ ω Q ∂P = ∫⁻ ω in A, ∫⁻ x in Q, W (ω, x) ∂volume ∂P)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K) (hKb : Bornology.IsBounded K)
    (hWK : ∫⁻ ω, ∫⁻ x in K, W (ω, x) ∂volume ∂P ≠ ∞)
    {G : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hG : Measurable[m.prod inferInstance] G) :
    Measurable (fun ω => ∫⁻ x in K, G (ω, x) ∂σ ω) ∧
      ∫⁻ ω, ∫⁻ x in K, G (ω, x) ∂σ ω ∂P =
        ∫⁻ ω, ∫⁻ x in K, W (ω, x) * G (ω, x) ∂volume ∂P := by
  have hle : m.prod inferInstance ≤ mΩ.prod (inferInstance : MeasurableSpace
      (EuclideanSpace ℝ (Fin d))) := sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl
  have hGm := hG.mono hle le_rfl
  have hWm := hW.mono hle le_rfl
  -- the two measures on the product
  let pair (μ : Ω → Measure (EuclideanSpace ℝ (Fin d))) (ω : Ω) :
      Measure (Ω × EuclideanSpace ℝ (Fin d)) := ((μ ω).restrict K).map (Prod.mk ω)
  have hrestr (ω : Ω) : IsFiniteMeasure ((σ ω).restrict K) :=
    ⟨by simpa using hKb.measure_lt_top (μ := σ ω)⟩
  have hσK : Measurable fun ω => (σ ω).restrict K :=
    Measure.measurable_of_measurable_coe _ fun s hs => by
      simp only [Measure.restrict_apply hs]
      exact (Measure.measurable_coe (hs.inter hK)).comp hσ
  have h₁ : Measurable (pair σ) := Measure.measurable_of_measurable_coe _ fun s hs => by
    have h : Measurable fun ω => (σ ω).restrict K (Prod.mk ω ⁻¹' s) :=
      Kernel.measurable_kernel_prodMk_left_of_finite (κ := ⟨_, hσK⟩) hs hrestr
    simpa only [pair, Measure.map_apply measurable_prodMk_left hs] using h
  let Q₂ : Measure (Ω × EuclideanSpace ℝ (Fin d)) := (P.prod (volume.restrict K)).withDensity W
  have hQ₁ (g : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hg : Measurable g) :
      ∫⁻ q, g q ∂P.bind (pair σ) = ∫⁻ ω, ∫⁻ x in K, g (ω, x) ∂σ ω ∂P := by
    rw [Measure.lintegral_bind h₁.aemeasurable hg.aemeasurable]
    exact lintegral_congr fun ω => lintegral_map hg measurable_prodMk_left
  have hQ₂ (g : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hg : Measurable g) :
      ∫⁻ q, g q ∂Q₂ = ∫⁻ ω, ∫⁻ x in K, W (ω, x) * g (ω, x) ∂volume ∂P := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hWm hg]
    exact lintegral_prod _ (hWm.mul hg).aemeasurable
  have hfin₂ : IsFiniteMeasure Q₂ := ⟨by
    rw [← lintegral_one, hQ₂ _ measurable_const]
    simpa only [mul_one] using hWK.lt_top⟩
  have hrec (A : Set Ω) (B : Set (EuclideanSpace ℝ (Fin d))) (hA : MeasurableSet[m] A)
      (hB : MeasurableSet B) : Q₂ (A ×ˢ B) = P.bind (pair σ) (A ×ˢ B) := by
    have hAB := (hm _ hA).prod hB
    have hsec (μ : Measure (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
        (ω : Ω) : ∫⁻ x in K, f x * (A ×ˢ B).indicator 1 (ω, x) ∂μ =
          A.indicator (fun _ => ∫⁻ x in B ∩ K, f x ∂μ) ω := by
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω, ← Measure.restrict_restrict hB, ← lintegral_indicator hB]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ B <;> simp [hω, hx]
      · simp [hω]
    have he (F : Ω → ℝ≥0∞) : ∫⁻ ω, A.indicator (fun _ => F ω) ω ∂P = ∫⁻ ω in A, F ω ∂P :=
      lintegral_indicator (hm _ hA) F
    rw [← lintegral_indicator_one hAB, ← lintegral_indicator_one hAB,
      hQ₁ _ (measurable_one.indicator hAB), hQ₂ _ (measurable_one.indicator hAB)]
    have h₄ (ω : Ω) := hsec (σ ω) 1 ω
    simp only [Pi.one_apply, one_mul, setLIntegral_one] at h₄
    simp only [h₄, hsec volume (fun x => W (_, x))]
    exact (he _).trans ((hrect _ (hB.inter hK) A hA).symm.trans (he _).symm)
  have htrim : Q₂.trim hle = (P.bind (pair σ)).trim hle :=
    @Measure.ext _ (m.prod inferInstance) _ _ fun s hs => by
      rw [trim_measurableSet_eq hle hs, trim_measurableSet_eq hle hs]
      exact Energy.eq_on_subsigma_prod_of_rectangles hm hrec hs
  refine ⟨?_, ?_⟩
  · have h : Measurable fun ω => ∫⁻ q, G q ∂pair σ ω := (Measure.measurable_lintegral hGm).comp h₁
    simpa only [pair, lintegral_map hGm measurable_prodMk_left] using h
  · rw [← hQ₁ G hGm, ← hQ₂ G hGm, ← lintegral_trim hle hG, ← lintegral_trim hle hG, htrim]

/-- The restart `W⁻¹ σ` of a random measure with mean density `W` given `m`. -/
theorem exists_restart_of_mean_density [IsProbabilityMeasure P] (hm : m ≤ mΩ) (hσ : Measurable σ)
    (hfin : ∀ ω, IsLocallyFiniteMeasure (σ ω)) (hW : Measurable[m.prod inferInstance] W)
    (hW0 : ∀ p, W p ≠ 0) (hWt : ∀ p, W p ≠ ∞)
    (hrect : ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
      MeasurableSet[m] A → ∫⁻ ω in A, σ ω Q ∂P = ∫⁻ ω in A, ∫⁻ x in Q, W (ω, x) ∂volume ∂P)
    (hWK : ∀ R : ℕ, ∫⁻ ω, ∫⁻ x in Metric.ball 0 R, W (ω, x) ∂volume ∂P ≠ ∞) :
    ∃ σn : Ω → Measure (EuclideanSpace ℝ (Fin d)), AEMeasurable σn P ∧
      (∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn ω)) ∧
      (∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
        MeasurableSet[m] A → ∫⁻ ω in A, σn ω Q ∂P = P A * volume Q) ∧
      ∀ᵐ ω ∂P, σ ω = (σn ω).withDensity fun x => W (ω, x) := by
  let B (R : ℕ) := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
  have hB (R : ℕ) : MeasurableSet (B R) := measurableSet_ball
  have hBm : Monotone B := fun a b h => Metric.ball_subset_ball (Nat.cast_le.2 h)
  have hU : ⋃ R, B R = univ := Metric.iUnion_ball_nat 0
  have hWω (ω : Ω) : Measurable fun x => W (ω, x) :=
    (hW.mono (sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl) le_rfl).comp measurable_prodMk_left
  let σn (ω : Ω) := (σ ω).withDensity fun x => (W (ω, x))⁻¹
  have hmass (R : ℕ) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q) {A : Set Ω}
      (hA : MeasurableSet[m] A) :
      Measurable (fun ω => A.indicator (fun _ => σn ω (Q ∩ B R)) ω) ∧
        ∫⁻ ω in A, σn ω (Q ∩ B R) ∂P = P A * volume (Q ∩ B R) := by
    have hK := hQ.inter (hB R)
    have hAu : MeasurableSet[m.prod inferInstance]
        (Prod.fst ⁻¹' A : Set (Ω × EuclideanSpace ℝ (Fin d))) :=
      (@measurable_fst _ _ m _) hA
    obtain ⟨h₁, h₂⟩ := setLIntegral_eq_of_mean_density hm hσ hfin hW hrect hK
      (Metric.isBounded_ball.subset inter_subset_right)
      (ne_top_of_le_ne_top (hWK R) (lintegral_mono fun ω => lintegral_mono_set inter_subset_right))
      (hW.inv.indicator hAu)
    have hsec (μ : Measure (EuclideanSpace ℝ (Fin d))) (V : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
        (ω : Ω) : ∫⁻ x in Q ∩ B R, (Prod.fst ⁻¹' A).indicator V (ω, x) ∂μ =
          A.indicator (fun _ => ∫⁻ x in Q ∩ B R, V (ω, x) ∂μ) ω := by
      by_cases hω : ω ∈ A <;> simp [hω, indicator]
    have he (F : Ω → ℝ≥0∞) : ∫⁻ ω, A.indicator (fun _ => F ω) ω ∂P = ∫⁻ ω in A, F ω ∂P :=
      lintegral_indicator (hm _ hA) F
    have hσn (ω : Ω) : σn ω (Q ∩ B R) = ∫⁻ x in Q ∩ B R, W⁻¹ (ω, x) ∂σ ω :=
      withDensity_apply _ hK
    refine ⟨by simpa only [hsec, ← hσn] using h₁, ?_⟩
    simp only [hsec, ← hσn] at h₂
    rw [← he, h₂]
    have hone (ω : Ω) : ∫⁻ x in Q ∩ B R, W (ω, x) * (Prod.fst ⁻¹' A).indicator W⁻¹ (ω, x) =
        A.indicator (fun _ => volume (Q ∩ B R)) ω := by
      rw [← setLIntegral_one, ← hsec volume fun _ => 1]
      refine lintegral_congr fun x => ?_
      by_cases hω : ω ∈ A
      · simp [hω, indicator, ENNReal.mul_inv_cancel (hW0 _) (hWt _)]
      · simp [hω, indicator]
    simp only [hone]
    rw [he, setLIntegral_const, mul_comm]
  have hsup (Q : Set (EuclideanSpace ℝ (Fin d))) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
      μ Q = ⨆ R, μ (Q ∩ B R) := by
    have h : Monotone fun R => Q ∩ B R := fun a b h => inter_subset_inter_right Q (hBm h)
    rw [← h.measure_iUnion, ← inter_iUnion, hU, inter_univ]
  have hσnm (R : ℕ) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q) :
      Measurable fun ω => σn ω (Q ∩ B R) := by
    simpa only [indicator_univ] using (hmass R hQ (A := univ) .univ).1
  refine ⟨σn, Measurable.aemeasurable (Measure.measurable_of_measurable_coe _ fun Q hQ => ?_), ?_,
    fun Q hQ A hA => ?_, .of_forall fun ω => ?_⟩
  · simp only [hsup Q]
    exact .iSup fun R => hσnm R hQ
  · have h (R : ℕ) : ∀ᵐ ω ∂P, σn ω (B R) < ∞ := by
      have h₁ := (hmass R .univ (A := univ) .univ).2
      have h₂ := hσnm R (Q := univ) .univ
      simp only [univ_inter, Measure.restrict_univ, measure_univ, one_mul] at h₁ h₂
      exact ae_lt_top h₂ (h₁ ▸ measure_ball_lt_top.ne)
    filter_upwards [ae_all_iff.2 h] with ω hω
    refine ⟨fun x => ?_⟩
    obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
    exact ⟨B R, Metric.isOpen_ball.mem_nhds (by simpa [B] using hR), hω R⟩
  · simp only [hsup Q]
    rw [lintegral_iSup (fun R => hσnm R hQ) fun a b h ω =>
      measure_mono (inter_subset_inter_right Q (hBm h)), ENNReal.mul_iSup]
    exact iSup_congr fun R => (hmass R hQ hA).2
  · refine Eq.trans ?_ (withDensity_mul (σ ω) (hWω ω).inv (hWω ω))
    refine (withDensity_one.symm.trans (congrArg _ (funext fun x => ?_)))
    exact (ENNReal.inv_mul_cancel (hW0 _) (hWt _)).symm

end MatrixChaos.Spectra
