module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
import MatrixChaos.Energy.Sing.Peyriere
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # The finite-horizon density of the rooted measure (`12-spectra.tex:137`, `12-spectra.tex:175`)

Let `σ ω (dx) = W ω x σn ω (dx)` be the restart of a random measure at the time `n`, where the
fresh measure `σn` has conditional mean the Lebesgue measure given the past `m`. Then the rooted
measure `P(dω) σ ω (dx)` has the density `W` with respect to `P ⊗ dx` on `m ⊗ 𝓑`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {σ σn : Ω → Measure (EuclideanSpace ℝ (Fin d))}

private theorem lintegral_restart_on_bounded (hm : m ≤ mΩ) (hσn : AEMeasurable σn P)
    (hfin : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn ω))
    (hrect : ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
      MeasurableSet[m] A → ∫⁻ ω in A, σn ω Q ∂P = P A * volume Q)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K) (hKb : Bornology.IsBounded K)
    {G : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hG : Measurable[m.prod inferInstance] G) :
    AEMeasurable (fun ω => ∫⁻ x in K, G (ω, x) ∂σn ω) P ∧
      ∫⁻ ω, ∫⁻ x in K, G (ω, x) ∂σn ω ∂P = ∫⁻ ω, ∫⁻ x in K, G (ω, x) ∂volume ∂P := by
  classical
  have hle : m.prod inferInstance ≤ mΩ.prod (inferInstance : MeasurableSpace
      (EuclideanSpace ℝ (Fin d))) := sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl
  have hGΩ : Measurable G := hG.mono hle le_rfl
  let τ := hσn.mk σn
  have hτ : Measurable τ := hσn.measurable_mk
  let κ (ω : Ω) : Measure (EuclideanSpace ℝ (Fin d)) := if τ ω K < ∞ then (τ ω).restrict K else 0
  have hκ : Measurable κ := by
    refine Measurable.ite (measurableSet_lt ((Measure.measurable_coe hK).comp hτ) measurable_const)
      ?_ measurable_const
    exact Measure.measurable_of_measurable_coe _ fun s hs => by
      simp only [Measure.restrict_apply hs]
      exact (Measure.measurable_coe (hs.inter hK)).comp hτ
  have hκf (ω : Ω) : IsFiniteMeasure (κ ω) := by
    by_cases h : τ ω K < ∞
    · simp only [κ, ite_eq_left h]
      exact ⟨by simpa using h⟩
    · simp only [κ, ite_eq_right h]
      infer_instance
  have hae : ∀ᵐ ω ∂P, κ ω = (σn ω).restrict K := by
    filter_upwards [hσn.ae_eq_mk, hfin] with ω h₁ h₂
    have h : τ ω K < ∞ := by
      rw [show τ ω = σn ω from h₁.symm]
      exact hKb.measure_lt_top
    simp only [κ, ite_eq_left h]
    rw [show τ ω = σn ω from h₁.symm]
  let F (ω : Ω) : Measure (Ω × EuclideanSpace ℝ (Fin d)) := (κ ω).map (Prod.mk ω)
  have hF : Measurable F := Measure.measurable_of_measurable_coe _ fun s hs => by
    have h : Measurable fun ω => κ ω (Prod.mk ω ⁻¹' s) :=
      Kernel.measurable_kernel_prodMk_left_of_finite (κ := ⟨κ, hκ⟩) hs hκf
    simpa only [F, Measure.map_apply measurable_prodMk_left hs] using h
  have hlF (g : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hg : Measurable g) (ω : Ω) :
      ∫⁻ q, g q ∂F ω = ∫⁻ x, g (ω, x) ∂κ ω := lintegral_map hg measurable_prodMk_left
  let R : Measure (Ω × EuclideanSpace ℝ (Fin d)) := P.prod (volume.restrict K)
  have hKv : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKb.measure_lt_top⟩
  have hrec (A : Set Ω) (B : Set (EuclideanSpace ℝ (Fin d))) (hA : MeasurableSet[m] A)
      (hB : MeasurableSet B) : P.bind F (A ×ˢ B) = R (A ×ˢ B) := by
    have hAΩ := hm _ hA
    rw [Measure.bind_apply (hAΩ.prod hB) hF.aemeasurable, Measure.prod_prod,
      Measure.restrict_apply hB, ← hrect _ (hB.inter hK) A hA, ← lintegral_indicator hAΩ]
    refine lintegral_congr_ae (hae.mono fun ω h => ?_)
    change (κ ω).map (Prod.mk ω) (A ×ˢ B) = _
    rw [Measure.map_apply measurable_prodMk_left (hAΩ.prod hB), h]
    by_cases hω : ω ∈ A
    · rw [mk_preimage_prod_right hω, indicator_of_mem hω, Measure.restrict_apply hB]
    · rw [mk_preimage_prod_right_eq_empty hω, indicator_of_notMem hω, measure_empty]
  have hRf : IsFiniteMeasure R := by dsimp only [R]; infer_instance
  have hQf : IsFiniteMeasure (P.bind F) := ⟨by
    rw [← univ_prod_univ, hrec univ univ .univ .univ]
    exact measure_lt_top _ _⟩
  have htrim : (P.bind F).trim hle = R.trim hle :=
    @Measure.ext _ (m.prod inferInstance) _ _ fun s hs => by
      rw [trim_measurableSet_eq hle hs, trim_measurableSet_eq hle hs]
      exact Energy.eq_on_subsigma_prod_of_rectangles hm hrec hs
  have hmeas : Measurable fun ω => ∫⁻ x, G (ω, x) ∂κ ω := by
    simp only [← hlF G hGΩ]
    exact (Measure.measurable_lintegral hGΩ).comp hF
  have haeG : (fun ω => ∫⁻ x in K, G (ω, x) ∂σn ω) =ᵐ[P] fun ω => ∫⁻ x, G (ω, x) ∂κ ω :=
    hae.mono fun ω h => by simp only [h]
  refine ⟨⟨_, hmeas, haeG⟩, ?_⟩
  calc _ = ∫⁻ ω, ∫⁻ q, G q ∂F ω ∂P := by
        rw [lintegral_congr_ae haeG]
        exact lintegral_congr fun ω => (hlF G hGΩ ω).symm
    _ = ∫⁻ q, G q ∂P.bind F := (Measure.lintegral_bind hF.aemeasurable hGΩ.aemeasurable).symm
    _ = ∫⁻ q, G q ∂R := by rw [← lintegral_trim hle hG, htrim, lintegral_trim hle hG]
    _ = _ := lintegral_prod _ hGΩ.aemeasurable

/-- If the fresh measure has conditional mean the Lebesgue measure on rectangles, then it has on
all functions measurable for the past and the position. -/
theorem lintegral_restart_eq_lebesgue (hm : m ≤ mΩ) (hσn : AEMeasurable σn P)
    (hfin : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn ω))
    (hrect : ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
      MeasurableSet[m] A → ∫⁻ ω in A, σn ω Q ∂P = P A * volume Q)
    {G : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hG : Measurable[m.prod inferInstance] G) :
    AEMeasurable (fun ω => ∫⁻ x, G (ω, x) ∂σn ω) P ∧
      ∫⁻ ω, ∫⁻ x, G (ω, x) ∂σn ω ∂P = ∫⁻ ω, ∫⁻ x, G (ω, x) ∂volume ∂P := by
  let B (n : ℕ) := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) n
  let K := disjointed B
  have hK (n : ℕ) : MeasurableSet (K n) := MeasurableSet.disjointed (fun _ => measurableSet_ball) n
  have hKb (n : ℕ) : Bornology.IsBounded (K n) := Metric.isBounded_ball.subset (disjointed_subset B n)
  have hU : ⋃ n, K n = univ := by rw [iUnion_disjointed]; exact Metric.iUnion_ball_nat 0
  have hsplit (μ : Measure (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
      ∫⁻ x, g x ∂μ = ∑' n, ∫⁻ x in K n, g x ∂μ := by
    rw [← lintegral_iUnion hK (disjoint_disjointed B), hU, Measure.restrict_univ]
  have h (n : ℕ) := lintegral_restart_on_bounded hm hσn hfin hrect (hK n) (hKb n) hG
  have hGΩ : Measurable G := hG.mono (sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl) le_rfl
  have hs (n : ℕ) : AEMeasurable (fun ω => ∫⁻ x in K n, G (ω, x)) P :=
    hGΩ.lintegral_prod_right'.aemeasurable
  constructor
  · simp only [fun ω => hsplit (σn ω)]
    exact AEMeasurable.tsum fun n => (h n).1
  · simp only [fun ω => hsplit (σn ω), hsplit volume]
    rw [lintegral_tsum fun n => (h n).1, lintegral_tsum hs]
    exact tsum_congr fun n => (h n).2

/-- **The rooted density** (`12-spectra.tex:137`): on functions measurable for the past at the
horizon and the position, the rooted measure `P(dω) σ ω (dx)` has the density `W` of the restart. -/
theorem lintegral_rooted_eq (hm : m ≤ mΩ) (hσn : AEMeasurable σn P)
    (hfin : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn ω))
    (hrect : ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
      MeasurableSet[m] A → ∫⁻ ω in A, σn ω Q ∂P = P A * volume Q)
    {W F : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hW : Measurable[m.prod inferInstance] W)
    (hF : Measurable[m.prod inferInstance] F)
    (hσ : ∀ᵐ ω ∂P, σ ω = (σn ω).withDensity fun x => W (ω, x)) :
    AEMeasurable (fun ω => ∫⁻ x, F (ω, x) ∂σ ω) P ∧
      ∫⁻ ω, ∫⁻ x, F (ω, x) ∂σ ω ∂P = ∫⁻ ω, ∫⁻ x, W (ω, x) * F (ω, x) ∂volume ∂P := by
  have hle := sup_le_sup (MeasurableSpace.comap_mono (g := (Prod.fst : Ω × EuclideanSpace ℝ (Fin d)
    → Ω)) hm) (le_refl (MeasurableSpace.comap Prod.snd inferInstance))
  have hWΩ : Measurable W := hW.mono hle le_rfl
  have hFΩ : Measurable F := hF.mono hle le_rfl
  have he : (fun ω => ∫⁻ x, F (ω, x) ∂σ ω) =ᵐ[P] fun ω => ∫⁻ x, W (ω, x) * F (ω, x) ∂σn ω :=
    hσ.mono fun ω h => by
      simp only [h]
      exact lintegral_withDensity_eq_lintegral_mul _ (hWΩ.comp measurable_prodMk_left)
        (hFΩ.comp measurable_prodMk_left)
  obtain ⟨h₁, h₂⟩ := lintegral_restart_eq_lebesgue hm hσn hfin hrect (hW.mul hF)
  exact ⟨h₁.congr he.symm, (lintegral_congr_ae he).trans h₂⟩

/-- A set of the past and the position whose weight is at most `b` at every point has rooted mass at
most `b |U|` over `U`. -/
theorem lintegral_rooted_set_le (hm : m ≤ mΩ) (hσn : AEMeasurable σn P)
    (hfin : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn ω))
    (hrect : ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
      MeasurableSet[m] A → ∫⁻ ω in A, σn ω Q ∂P = P A * volume Q)
    {W : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hW : Measurable[m.prod inferInstance] W)
    (hσ : ∀ᵐ ω ∂P, σ ω = (σn ω).withDensity fun x => W (ω, x))
    {B : Set (Ω × EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet[m.prod inferInstance] B)
    {b : ℝ≥0∞} (hb : ∀ x, ∫⁻ ω in {ω | (ω, x) ∈ B}, W (ω, x) ∂P ≤ b)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : MeasurableSet U) :
    AEMeasurable (fun ω => σ ω {x ∈ U | (ω, x) ∈ B}) P ∧
      ∫⁻ ω, σ ω {x ∈ U | (ω, x) ∈ B} ∂P ≤ volume U * b := by
  classical
  have hle := sup_le_sup (MeasurableSpace.comap_mono (g := (Prod.fst : Ω × EuclideanSpace ℝ (Fin d)
    → Ω)) hm) (le_refl (MeasurableSpace.comap Prod.snd inferInstance))
  have hWΩ : Measurable W := hW.mono hle le_rfl
  have hBΩ : MeasurableSet B := hle _ hB
  let S := B ∩ Prod.snd ⁻¹' U
  have hS : MeasurableSet[m.prod inferInstance] S := hB.inter
    ((le_sup_right : MeasurableSpace.comap Prod.snd inferInstance ≤ m.prod inferInstance) _
      ⟨U, hU, rfl⟩)
  have hSΩ : MeasurableSet S := hle _ hS
  have hF : Measurable[m.prod inferInstance] (S.indicator (1 : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) :=
    (@measurable_one ℝ≥0∞ _ _ (m.prod inferInstance) _).indicator hS
  have hset (ω : Ω) : ∫⁻ x, S.indicator (1 : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (ω, x) ∂σ ω =
      σ ω {x ∈ U | (ω, x) ∈ B} := by
    have hx : MeasurableSet {x | (ω, x) ∈ S} := measurable_prodMk_left hSΩ
    rw [show {x ∈ U | (ω, x) ∈ B} = {x | (ω, x) ∈ S} from ext fun x => and_comm,
      ← lintegral_indicator_one hx]
    rfl
  obtain ⟨h₁, h₂⟩ := lintegral_rooted_eq hm hσn hfin hrect hW hF hσ
  simp only [hset] at h₁ h₂
  refine ⟨h₁, h₂.trans_le ?_⟩
  have hG : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) => W p * S.indicator 1 p :=
    hWΩ.mul (measurable_one.indicator hSΩ)
  rw [lintegral_lintegral_swap hG.aemeasurable, mul_comm, ← setLIntegral_const,
    ← lintegral_indicator hU]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ U
  · have hBx : MeasurableSet {ω | (ω, x) ∈ B} := measurable_prodMk_right hBΩ
    rw [indicator_of_mem hx]
    refine le_trans (lintegral_mono fun ω => ?_) ((lintegral_indicator hBx _).trans_le (hb x))
    by_cases h : (ω, x) ∈ B
    · simp [S, h, hx]
    · simp [S, h]
  · simp [S, hx]

/-- Borel-Cantelli at the root: if the weights of the sets `B n` are summable, then almost surely,
at almost every point of the random measure, only finitely many `B n` occur. -/
theorem ae_rooted_eventually_notMem {ℱ : ℕ → MeasurableSpace Ω} (hm : ∀ n, ℱ n ≤ mΩ)
    {σn : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))} (hσn : ∀ n, AEMeasurable (σn n) P)
    (hfin : ∀ n, ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn n ω))
    (hrect : ∀ n, ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
      MeasurableSet[ℱ n] A → ∫⁻ ω in A, σn n ω Q ∂P = P A * volume Q)
    {W : ℕ → Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hW : ∀ n, Measurable[(ℱ n).prod inferInstance] (W n))
    (hσ : ∀ n, ∀ᵐ ω ∂P, σ ω = (σn n ω).withDensity fun x => W n (ω, x))
    {B : ℕ → Set (Ω × EuclideanSpace ℝ (Fin d))}
    (hB : ∀ n, MeasurableSet[(ℱ n).prod inferInstance] (B n)) {b : ℕ → ℝ≥0∞}
    (hb : ∀ n x, ∫⁻ ω in {ω | (ω, x) ∈ B n}, W n (ω, x) ∂P ≤ b n) (hbs : ∑' n, b n ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ᶠ n in Filter.atTop, (ω, x) ∉ B n := by
  let U (r : ℕ) := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r
  have h (r : ℕ) : ∀ᵐ ω ∂P, ∑' n, σ ω {x ∈ U r | (ω, x) ∈ B n} ≠ ∞ := by
    have hn (n : ℕ) := lintegral_rooted_set_le (hm n) (hσn n) (hfin n) (hrect n) (hW n) (hσ n)
      (hB n) (hb n) (measurableSet_ball : MeasurableSet (U r))
    have hlt : ∫⁻ ω, ∑' n, σ ω {x ∈ U r | (ω, x) ∈ B n} ∂P ≠ ∞ := by
      rw [lintegral_tsum fun n => (hn n).1]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => (hn n).2)
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top measure_ball_lt_top.ne hbs
    exact (ae_lt_top' (AEMeasurable.tsum fun n => (hn n).1) hlt).mono fun _ h => h.ne
  filter_upwards [ae_all_iff.2 h] with ω hω
  have h' (r : ℕ) := ae_eventually_notMem (hω r)
  filter_upwards [ae_all_iff.2 h'] with x hx
  obtain ⟨r, hr⟩ := exists_nat_gt (dist x 0)
  exact (hx r).mono fun n hn hBn => hn ⟨hr, hBn⟩

end MatrixChaos.Spectra
