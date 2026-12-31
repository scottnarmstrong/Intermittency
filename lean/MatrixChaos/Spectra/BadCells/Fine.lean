module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.WithDensity
import MatrixChaos.Spectra.BadCells.Past

/-! # The fine bands (`12-spectra.tex:141`, `12-spectra.tex:143`)

The estimate of Step 3 in the proof of Lemma 12.8 for normalized masses with conditional moments
given the past, and the comparisons of the masses of a cube and its triple at one sample. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MatrixChaos.Spectra

/-- **The fine bands** (`12-spectra.tex:141`). Let `Y` be a weight of the past of mean at most one,
`Z` a normalized mass with conditional `s`-moment at most `ca`, `V i` normalized masses of
conditional mean at most one and `V'` one of conditional inverse moment at most `cb`. The event that
some `V i` is larger than `l` or `V'` is smaller than `l⁻¹` has a small weight for `Y Z`. -/
theorem lintegral_fine_bad_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (hm : m ≤ mΩ) {Y Z V' : Ω → ℝ≥0∞} (hY : Measurable[m] Y)
    (hY1 : ∫⁻ ω, Y ω ∂P ≤ 1) (hZ : AEMeasurable Z P) {ι : Type*} [Fintype ι] {V : ι → Ω → ℝ≥0∞}
    (hV : ∀ i, AEMeasurable (V i) P) (hV' : AEMeasurable V' P) {s : ℝ} (hs : 1 < s)
    {ca cb l : ℝ≥0∞} (hl : l ≠ 0) (hl' : l ≠ ∞)
    (hZm : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, Z ω ^ s ∂P ≤ ca * P A)
    (hVm : ∀ i A, MeasurableSet[m] A → ∫⁻ ω in A, V i ω ∂P ≤ P A)
    (hV'm : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, (V' ω)⁻¹ ∂P ≤ cb * P A) :
    NullMeasurableSet {ω | (∃ i, l < V i ω) ∨ V' ω < l⁻¹} P ∧
    ∫⁻ ω in {ω | (∃ i, l < V i ω) ∨ V' ω < l⁻¹}, Y ω * Z ω ∂P ≤
      ca ^ (1 / s) * (l⁻¹ * (Fintype.card ι + cb)) ^ (1 - 1 / s) := by
  have hs0 : 0 < s := one_pos.trans hs
  have h1s : 1 / s ≤ 1 := (div_le_one hs0).2 hs.le
  have hYΩ : Measurable Y := hY.mono hm le_rfl
  let H := {ω | (∃ i, l < V i ω) ∨ V' ω < l⁻¹}
  have hH : NullMeasurableSet H P := by
    have he : H = (⋃ i, {ω | l < V i ω}) ∪ {ω | V' ω < l⁻¹} := by
      ext ω
      simp [H]
    rw [he]
    exact (NullMeasurableSet.iUnion fun i => nullMeasurableSet_lt aemeasurable_const (hV i)).union
      (nullMeasurableSet_lt hV' aemeasurable_const)
  refine ⟨hH, (lintegral_weight_indicator_le hYΩ hZ hH hs).trans (mul_le_mul' ?_ ?_)⟩
  · refine ENNReal.rpow_le_rpow ?_ (by positivity)
    refine (lintegral_pastWeight_mul_le hm (hZ.pow_const s) hZm hY).trans ?_
    exact mul_le_of_le_one_right' hY1
  · refine ENNReal.rpow_le_rpow ?_ (by linarith)
    have hpt : ∀ ω ∈ H, (1 : ℝ≥0∞) ≤ l⁻¹ * (∑ i, V i ω + (V' ω)⁻¹) := by
      intro ω hω
      have h1 : l ≤ ∑ i, V i ω + (V' ω)⁻¹ := by
        rcases hω with ⟨i, hi⟩ | h
        · exact hi.le.trans ((Finset.single_le_sum (f := fun i => V i ω) (fun _ _ => zero_le)
            (Finset.mem_univ i)).trans le_self_add)
        · exact (ENNReal.le_inv_iff_le_inv.2 h.le).trans le_add_self
      calc
        (1 : ℝ≥0∞) = l⁻¹ * l := (ENNReal.inv_mul_cancel hl hl').symm
        _ ≤ _ := mul_le_mul_right h1 _
    have hsum : AEMeasurable (fun ω => ∑ i, V i ω + (V' ω)⁻¹) P :=
      (Finset.aemeasurable_fun_sum _ fun i _ => hV i).add hV'.inv
    calc
      ∫⁻ ω in H, Y ω ∂P ≤ ∫⁻ ω in H, l⁻¹ * (Y ω * (∑ i, V i ω + (V' ω)⁻¹)) ∂P := by
        refine setLIntegral_mono_ae ((hYΩ.aemeasurable.mul hsum).const_mul _).restrict
          (.of_forall fun ω hω => ?_)
        calc
          Y ω = Y ω * 1 := (mul_one _).symm
          _ ≤ Y ω * (l⁻¹ * (∑ i, V i ω + (V' ω)⁻¹)) := mul_le_mul_right (hpt ω hω) _
          _ = _ := by ring
      _ ≤ ∫⁻ ω, l⁻¹ * (Y ω * (∑ i, V i ω + (V' ω)⁻¹)) ∂P := setLIntegral_le_lintegral _ _
      _ = l⁻¹ * ∫⁻ ω, Y ω * (∑ i, V i ω + (V' ω)⁻¹) ∂P :=
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hl)
      _ ≤ l⁻¹ * (Fintype.card ι + cb) := by
        refine mul_le_mul_right ?_ _
        refine (lintegral_pastWeight_mul_le hm hsum (fun A hA => ?_) hY).trans
          (mul_le_of_le_one_right' hY1)
        rw [lintegral_add_right' (g := fun ω => (V' ω)⁻¹) _ hV'.inv.restrict,
          lintegral_finsetSum' _ fun i _ => (hV i).restrict, add_mul]
        refine add_le_add ?_ (hV'm A hA)
        refine (Finset.sum_le_sum fun i _ => hVm i A hA).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {V : Type*} [MeasurableSpace V] {vol : Measure V}

/-- If the density at the points of `Q` outside `S` is at most twice the density at all points of
`Q`, then the mass of `Q` outside `S` is at most twice the mean density times the fresh mass
(`12-spectra.tex:139`, `12-spectra.tex:141`). -/
theorem measure_le_inter_add_mean_mul {σ σn : Measure V} {w : V → ℝ≥0∞}
    (hσ : σ = σn.withDensity w) {Q S : Set V} (hQ : MeasurableSet Q) (hS : MeasurableSet S)
    (hQ0 : vol Q ≠ 0) (hQt : vol Q ≠ ∞) (h : ∀ x ∈ Q, x ∉ S → ∀ y ∈ Q, w x ≤ 2 * w y) :
    σ Q ≤ σ (Q ∩ S) + 2 * ((∫⁻ y in Q, w y ∂vol) / vol Q) * σn Q := by
  refine (measure_le_inter_add_sdiff σ Q S).trans (add_le_add_right ?_ _)
  have hx : ∀ x ∈ Q \ S, w x ≤ 2 * ((∫⁻ y in Q, w y ∂vol) / vol Q) := by
    intro x hx
    rw [← mul_div_assoc, ENNReal.le_div_iff_mul_le (.inl hQ0) (.inl hQt),
      ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← setLIntegral_const]
    exact setLIntegral_mono' hQ fun y hy => h x hx.1 hx.2 y hy
  calc
    σ (Q \ S) = ∫⁻ x in Q \ S, w x ∂σn := by rw [hσ, withDensity_apply _ (hQ.diff hS)]
    _ ≤ ∫⁻ _ in Q \ S, 2 * ((∫⁻ y in Q, w y ∂vol) / vol Q) ∂σn :=
      setLIntegral_mono' (hQ.diff hS) hx
    _ ≤ _ := by
      rw [setLIntegral_const]
      exact mul_le_mul_right (measure_mono sdiff_subset) _

/-- Two-sided bounds for the masses of `Q ⊆ T` from bounds for the coarse densities and for the
normalized fine masses (`12-spectra.tex:143`). -/
theorem sum_mass_bounds {ι : Type*} [Fintype ι] {μ : Measure V} {τ τn : ι → Measure V}
    {w : ι → V → ℝ≥0∞} (hμ : μ = Measure.sum τ) (hτ : ∀ i, τ i = (τn i).withDensity (w i))
    {Q T : Set V} (hQ : MeasurableSet Q) (hT : MeasurableSet T) (hQ0 : vol Q ≠ 0)
    (hQt : vol Q ≠ ∞) (hT0 : vol T ≠ 0) (hTt : vol T ≠ ∞) (i₀ : ι) {lo hi l : ℝ≥0∞}
    (hlo : ∀ y ∈ Q, lo ≤ w i₀ y) (hhi : ∀ i, ∀ y ∈ T, w i y ≤ hi)
    (hQl : l⁻¹ ≤ τn i₀ Q / vol Q) (hTl : ∀ i, τn i T / vol T ≤ l) :
    lo * (l⁻¹ * vol Q) ≤ μ Q ∧ μ T ≤ Fintype.card ι * (hi * (l * vol T)) := by
  constructor
  · rw [ENNReal.le_div_iff_mul_le (.inl hQ0) (.inl hQt)] at hQl
    calc
      _ ≤ lo * τn i₀ Q := mul_le_mul_right hQl _
      _ ≤ ∫⁻ y in Q, w i₀ y ∂τn i₀ := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono' hQ hlo
      _ = τ i₀ Q := by rw [hτ, withDensity_apply _ hQ]
      _ ≤ μ Q := by
        rw [hμ]
        exact Measure.le_sum τ i₀ Q
  · rw [hμ, Measure.sum_apply _ hT, tsum_fintype, ← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
    have h := hTl i
    rw [ENNReal.div_le_iff_le_mul (.inl hT0) (.inl hTt)] at h
    rw [hτ, withDensity_apply _ hT]
    refine (setLIntegral_mono' hT (hhi i)).trans ?_
    rw [setLIntegral_const]
    exact mul_le_mul_right h _

end MatrixChaos.Spectra
