module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Inverse moments of the integral of a weight against a random measure whose conditional mean is
deterministic: Jensen's and Hölder's inequalities in the proof of Lemma 12.6(ii)
(`12-spectra.tex:109`). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MatrixChaos.Spectra

variable {Ω Ω' V : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace V]

/-- The inverse moment of an integral, from the total mass and the inverse moment of the
integrand. -/
private theorem lintegral_rpow_neg_le_mass_mul {ρ : Measure V} (h0 : ρ univ ≠ 0)
    (ht : ρ univ ≠ ⊤) {g : V → ℝ≥0∞} (hg : Measurable g) (hg0 : ∀ x, g x ≠ 0) (hgt : ∀ x, g x ≠ ⊤)
    {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    (∫⁻ x, g x ∂ρ) ^ (-p) ≤
      ρ univ ^ (-(p * (1 + r) / r)) * (∫⁻ x, g x ^ (-r) ∂ρ) ^ (p / r) := by
  have hr1 : 0 < 1 + r := by linarith
  let θ := r / (1 + r)
  let b := p * (1 + r) / r
  have hθ : 0 < θ := by positivity
  have hb : 0 < b := by positivity
  let G := ∫⁻ x, g x ∂ρ
  let H := ∫⁻ x, g x ^ (-r) ∂ρ
  have hconj : ((1 + r) / r).HolderConjugate (1 + r) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ hr]; linarith, ?_⟩
    field_simp
    ring
  have hholder : ρ univ ≤ G ^ θ * H ^ (1 / (1 + r)) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ hconj
      (hg.pow_const θ).aemeasurable (hg.pow_const (-θ)).aemeasurable
    have h1 (x : V) : g x ^ θ * g x ^ (-θ) = 1 := by
      rw [← ENNReal.rpow_add _ _ (hg0 x) (hgt x), add_neg_cancel, ENNReal.rpow_zero]
    have h2 (x : V) : (g x ^ θ) ^ ((1 + r) / r) = g x := by
      rw [← ENNReal.rpow_mul, show θ * ((1 + r) / r) = 1 by simp only [θ]; field_simp,
        ENNReal.rpow_one]
    have h3 (x : V) : (g x ^ (-θ)) ^ (1 + r) = g x ^ (-r) := by
      rw [← ENNReal.rpow_mul, show -θ * (1 + r) = -r by simp only [θ]; field_simp]
    simpa only [Pi.mul_apply, h1, h2, h3, lintegral_one, one_div_div] using h
  have hG0 : G ≠ 0 := fun h => by
    rw [lintegral_eq_zero_iff hg] at h
    refine h0 (measure_mono_null (fun x _ => hg0 x) h)
  have hpow : ρ univ ^ b ≤ G ^ p * H ^ (p / r) := by
    refine (ENNReal.rpow_le_rpow hholder hb.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hb.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show θ * b = p by simp only [θ, b]; field_simp,
      show 1 / (1 + r) * b = p / r by simp only [b]; field_simp]
  change G ^ (-p) ≤ ρ univ ^ (-b) * H ^ (p / r)
  by_cases hGt : G = ⊤
  · rw [hGt, ENNReal.top_rpow_of_neg (neg_lt_zero.2 hp)]
    exact zero_le
  calc
    G ^ (-p) = G ^ (-p) * (ρ univ ^ (-b) * ρ univ ^ b) := by
      rw [← ENNReal.rpow_add _ _ h0 ht, neg_add_cancel, ENNReal.rpow_zero, mul_one]
    _ ≤ G ^ (-p) * (ρ univ ^ (-b) * (G ^ p * H ^ (p / r))) := by gcongr
    _ = (G ^ (-p) * G ^ p) * (ρ univ ^ (-b) * H ^ (p / r)) := by ring
    _ = _ := by rw [← ENNReal.rpow_add _ _ hG0 hGt, neg_add_cancel, ENNReal.rpow_zero, one_mul]

/-- A random measure whose mean on the events determined by `Z` is `κ` integrates functions of
`Z` and of the point as `κ` does. -/
theorem lintegral_lintegral_of_conditional_mean {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Ω'} (hZ : Measurable Z) {κ : Measure V} [IsProbabilityMeasure κ]
    {ρ : Ω → Measure V} (hρ : AEMeasurable ρ P)
    (hmean : ∀ S T, MeasurableSet S → MeasurableSet T →
      ∫⁻ ω in Z ⁻¹' S, ρ ω T ∂P = P (Z ⁻¹' S) * κ T)
    {h : Ω' × V → ℝ≥0∞} (hh : Measurable h) :
    AEMeasurable (fun ω => ∫⁻ x, h (Z ω, x) ∂ρ ω) P ∧
      ∫⁻ ω, ∫⁻ x, h (Z ω, x) ∂ρ ω ∂P = ∫⁻ x, ∫⁻ ω, h (Z ω, x) ∂P ∂κ := by
  classical
  have hT : ∀ᵐ ω ∂P, ρ ω univ ≠ ⊤ := by
    have h1 := hmean univ univ .univ .univ
    simp only [preimage_univ, Measure.restrict_univ, measure_univ, mul_one] at h1
    exact (ae_lt_top' ((Measure.measurable_coe .univ).comp_aemeasurable hρ)
      (h1 ▸ ENNReal.one_ne_top)).mono fun ω h => h.ne
  -- a measurable modification with finite values
  let ρ₀ := hρ.mk ρ
  let B := {ω | ρ₀ ω univ ≠ ⊤}
  have hB : MeasurableSet B :=
    (((Measure.measurable_coe .univ).comp hρ.measurable_mk) (measurableSet_singleton ⊤)).compl
  let ρ' (ω : Ω) : Measure V := if ω ∈ B then ρ₀ ω else 0
  have hρ' : Measurable ρ' := Measurable.ite hB hρ.measurable_mk measurable_const
  have hfin (ω : Ω) : IsFiniteMeasure (ρ' ω) := by
    by_cases hω : ω ∈ B
    · simp only [ρ', hω, ite_true]
      exact ⟨lt_top_iff_ne_top.2 hω⟩
    · simp only [ρ', hω, ite_false]
      infer_instance
  have hae : ρ =ᵐ[P] ρ' := by
    filter_upwards [hρ.ae_eq_mk, hT] with ω h1 h2
    have hω : ω ∈ B := by
      change hρ.mk ρ ω univ ≠ ⊤
      rwa [← h1]
    simp only [ρ', hω, ite_true]
    exact h1
  let K (ω : Ω) : Measure (Ω' × V) := (ρ' ω).map (Prod.mk (Z ω))
  have hKapp (ω : Ω) {S : Set (Ω' × V)} (hS : MeasurableSet S) :
      K ω S = ρ' ω (Prod.mk (Z ω) ⁻¹' S) := Measure.map_apply measurable_prodMk_left hS
  have hrect (ω : Ω) {S : Set Ω'} {T : Set V} (hS : MeasurableSet S) (hT : MeasurableSet T) :
      K ω (S ×ˢ T) = (Z ⁻¹' S).indicator (fun ω => ρ' ω T) ω := by
    rw [hKapp ω (hS.prod hT)]
    by_cases hω : Z ω ∈ S
    · rw [indicator_of_mem (show ω ∈ Z ⁻¹' S from hω), mk_preimage_prod_right hω]
    · rw [indicator_of_notMem (show ω ∉ Z ⁻¹' S from hω), mk_preimage_prod_right_eq_empty hω,
        measure_empty]
  have hrectm {S : Set Ω'} {T : Set V} (hS : MeasurableSet S) (hT : MeasurableSet T) :
      Measurable fun ω => K ω (S ×ˢ T) := by
    simp only [hrect _ hS hT]
    exact ((Measure.measurable_coe hT).comp hρ').indicator (hZ hS)
  have hK : Measurable K := by
    refine Measurable.measure_of_isPiSystem generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨S, hS, T, hT, rfl⟩
      exact hrectm hS hT
    · simpa only [univ_prod_univ] using hrectm .univ .univ
  have hprod : (P.map Z).prod κ = P.bind K := by
    refine Measure.prod_eq fun S T hS hT => ?_
    rw [Measure.bind_apply (hS.prod hT) hK.aemeasurable, Measure.map_apply hZ hS,
      ← hmean S T hS hT, ← lintegral_indicator (hZ hS)]
    refine lintegral_congr_ae (hae.mono fun ω hω => ?_)
    simp only [hrect ω hS hT, indicator, hω]
  have hinner (ω : Ω) : ∫⁻ z, h z ∂K ω = ∫⁻ x, h (Z ω, x) ∂ρ' ω :=
    lintegral_map hh measurable_prodMk_left
  have haeint : (fun ω => ∫⁻ x, h (Z ω, x) ∂ρ ω) =ᵐ[P] fun ω => ∫⁻ z, h z ∂K ω :=
    hae.mono fun ω hω => by
      dsimp only
      rw [hinner, hω]
  refine ⟨((Measure.measurable_lintegral hh).comp hK).aemeasurable.congr haeint.symm, ?_⟩
  rw [lintegral_congr_ae haeint, ← Measure.lintegral_bind hK.aemeasurable hh.aemeasurable, ← hprod,
    lintegral_prod_symm _ hh.aemeasurable]
  exact lintegral_congr fun x => lintegral_map (hh.comp measurable_prodMk_right) hZ

/-- Inverse moments of the integral of a weight determined by `Z` against a random measure with
conditional mean `κ`, from the inverse moments of the total mass and of the weight. -/
theorem lintegral_rpow_neg_le_of_conditional_mean {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Ω'} (hZ : Measurable Z) {κ : Measure V} [IsProbabilityMeasure κ]
    {ρ : Ω → Measure V} (hρ : AEMeasurable ρ P)
    (hmean : ∀ S T, MeasurableSet S → MeasurableSet T →
      ∫⁻ ω in Z ⁻¹' S, ρ ω T ∂P = P (Z ⁻¹' S) * κ T)
    {W : Ω' × V → ℝ≥0∞} (hW : Measurable W) (hW0 : ∀ z, W z ≠ 0) (hWt : ∀ z, W z ≠ ⊤)
    {p r : ℝ} (hp : 0 < p) (hpr : p < r) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hinv : ∫⁻ ω, ρ ω univ ^ (-(p * (1 + r) / (r - p))) ∂P ≤ C) :
    ∫⁻ ω, (∫⁻ x, W (Z ω, x) ∂ρ ω) ^ (-p) ∂P ≤
      C ^ ((r - p) / r) * (∫⁻ x, ∫⁻ ω, W (Z ω, x) ^ (-r) ∂P ∂κ) ^ (p / r) := by
  have hr : 0 < r := hp.trans hpr
  have hrp : 0 < r - p := sub_pos.2 hpr
  let a := p * (1 + r) / (r - p)
  have ha : 0 < a := by positivity
  have hTm : AEMeasurable (fun ω => ρ ω univ) P := (Measure.measurable_coe .univ).comp_aemeasurable hρ
  have hT : ∀ᵐ ω ∂P, ρ ω univ ≠ ⊤ := by
    have h1 := hmean univ univ .univ .univ
    simp only [preimage_univ, Measure.restrict_univ, measure_univ, mul_one] at h1
    exact (ae_lt_top' hTm (h1 ▸ ENNReal.one_ne_top)).mono fun ω h => h.ne
  have hT0 : ∀ᵐ ω ∂P, ρ ω univ ≠ 0 := by
    refine (ae_lt_top' (hTm.pow_const _) (ne_top_of_le_ne_top hC hinv)).mono fun ω h h0 => ?_
    rw [h0, ENNReal.zero_rpow_of_neg (neg_lt_zero.2 ha)] at h
    exact h.ne rfl
  obtain ⟨hYm, hY⟩ := lintegral_lintegral_of_conditional_mean hZ hρ hmean (hW.pow_const (-r))
  have hconj : (r / (r - p)).HolderConjugate (r / p) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ hrp]; linarith, ?_⟩
    field_simp
    ring
  calc
    _ ≤ ∫⁻ ω, ρ ω univ ^ (-(p * (1 + r) / r)) * (∫⁻ x, W (Z ω, x) ^ (-r) ∂ρ ω) ^ (p / r) ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [hT, hT0] with ω h1 h2
      exact lintegral_rpow_neg_le_mass_mul h2 h1 (hW.comp measurable_prodMk_left)
        (fun x => hW0 _) (fun x => hWt _) hp hr
    _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj (hTm.pow_const _) (hYm.pow_const _)
    _ ≤ _ := by
      simp only [← ENNReal.rpow_mul, one_div_div]
      rw [show -(p * (1 + r) / r) * (r / (r - p)) = -a by simp only [a]; field_simp,
        show p / r * (r / p) = 1 by field_simp]
      simp only [ENNReal.rpow_one]
      rw [hY]
      gcongr

end MatrixChaos.Spectra
