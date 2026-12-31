module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
import MatrixChaos.Spectra.BadCells.Fine
import MatrixChaos.Spectra.RootedBands.Density

/-! # The expected mass of a cube on the bad event, at one scale (`12-spectra.tex:137-143`)

`σ = w σn` and `τ i = W i τn i` are random measures restarted at the band `j`, whose fresh measures
have conditional mean the Lebesgue measure given the past `m`, and `μ = Σ τ i`. If the densities
are controlled near every root `x ∈ Q` outside a set `S` of the past, then the expected mass
`σ(Q)`, on the event that `μ(Q)` or `μ(T)` is out of its range, is at most the rooted mass of `S`
and a term from the fine masses. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ}

/-- The expected mass of a bad event under one tilted measure, in terms of the restarted
measures. -/
theorem lintegral_badMass_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) {σ σn : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hσn : AEMeasurable σn P) (hfin : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn ω))
    (hrect : ∀ B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet B → ∀ A : Set Ω,
      MeasurableSet[m] A → ∫⁻ ω in A, σn ω B ∂P = P A * volume B)
    {w : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hw : Measurable[m.prod inferInstance] w)
    (hσ : ∀ᵐ ω ∂P, σ ω = (σn ω).withDensity fun x => w (ω, x))
    {ι : Type*} [Fintype ι] {τ τn : ι → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hτn : ∀ i, AEMeasurable (τn i) P)
    (hτrect : ∀ i, ∀ B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet B → ∀ A : Set Ω,
      MeasurableSet[m] A → ∫⁻ ω in A, τn i ω B ∂P = P A * volume B)
    {W : ι → Ω → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hτ : ∀ i, ∀ᵐ ω ∂P, τ i ω = (τn i ω).withDensity (W i ω))
    {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hμ : ∀ᵐ ω ∂P, μ ω = Measure.sum fun i => τ i ω)
    {Q T : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q) (hT : MeasurableSet T)
    (hQT : Q ⊆ T) (hQ0 : volume Q ≠ 0) (hTt : volume T ≠ ∞) (hσQ : ∫⁻ ω, σ ω Q ∂P ≤ volume Q)
    {S : Set (Ω × EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet[m.prod inferInstance] S)
    (i₀ : ι) {s : ℝ} (hs : 1 < s) {ca cb l lo hi : ℝ≥0∞} (hl : l ≠ 0) (hl' : l ≠ ∞)
    (hZ : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, (σn ω Q / volume Q) ^ s ∂P ≤ ca * P A)
    (hV : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, (τn i₀ ω Q / volume Q)⁻¹ ∂P ≤ cb * P A)
    (hc : ∀ᵐ ω ∂P, ∀ x ∈ Q, (ω, x) ∉ S → (∀ y ∈ Q, w (ω, x) ≤ 2 * w (ω, y)) ∧
      (∀ y ∈ Q, lo ≤ W i₀ ω y) ∧ ∀ i, ∀ y ∈ T, W i ω y ≤ hi) :
    ∫⁻ ω, {ω | ¬ (lo * (l⁻¹ * volume Q) ≤ μ ω Q ∧
        μ ω T ≤ Fintype.card ι * (hi * (l * volume T)))}.indicator (fun ω => σ ω Q) ω ∂P ≤
      ∫⁻ ω, σ ω {x ∈ Q | (ω, x) ∈ S} ∂P +
        2 * volume Q * (ca ^ (1 / s) * (l⁻¹ * (Fintype.card ι + cb)) ^ (1 - 1 / s)) := by
  have hle : m.prod (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d))) ≤
      mΩ.prod inferInstance := sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl
  have hT0 : volume T ≠ 0 := fun h => hQ0 (measure_mono_null hQT h)
  have hQt : volume Q ≠ ∞ := ((measure_mono hQT).trans_lt hTt.lt_top).ne
  have hSec (ω : Ω) : MeasurableSet {x | (ω, x) ∈ S} := measurable_prodMk_left (hle _ hS)
  let Y (ω : Ω) := (∫⁻ y in Q, w (ω, y)) / volume Q
  have hYi : Measurable[m] fun ω => ∫⁻ y in Q, w (ω, y) :=
    @Measurable.lintegral_prod_right' Ω (EuclideanSpace ℝ (Fin d)) m _ (volume.restrict Q) _ w hw
  have hY : Measurable[m] Y := by
    let _ : MeasurableSpace Ω := m
    exact hYi.div_const _
  have hY1 : ∫⁻ ω, Y ω ∂P ≤ 1 := by
    have hF : Measurable[m.prod inferInstance]
        fun p : Ω × EuclideanSpace ℝ (Fin d) => Q.indicator (fun _ => (1 : ℝ≥0∞)) p.2 := by
      let _ : MeasurableSpace Ω := m
      exact (measurable_const.indicator hQ).comp measurable_snd
    have h := (lintegral_rooted_eq hm hσn hfin hrect hw hF hσ).2
    have h1 (ω : Ω) : ∫⁻ x, Q.indicator (fun _ => (1 : ℝ≥0∞)) x ∂σ ω = σ ω Q := by
      rw [lintegral_indicator_const hQ, one_mul]
    have h2 (ω : Ω) : ∫⁻ x, w (ω, x) * Q.indicator (fun _ => (1 : ℝ≥0∞)) x =
        ∫⁻ x in Q, w (ω, x) := by
      rw [← lintegral_indicator hQ]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Q <;> simp [hx]
    simp only [h1, h2] at h
    simp only [Y, div_eq_mul_inv]
    rw [lintegral_mul_const _ (hYi.mono hm le_rfl), ← h, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rwa [one_mul])
  let Z (ω : Ω) := σn ω Q / volume Q
  have hmass {κ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hκ : AEMeasurable κ P)
      {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
      AEMeasurable (fun ω => κ ω B / volume B) P :=
    ((Measure.measurable_coe hB).comp_aemeasurable hκ).div_const _
  obtain ⟨hH, hfine⟩ := lintegral_fine_bad_le hm hY hY1 (hmass hσn hQ)
    (fun i => hmass (hτn i) hT) (hmass (hτn i₀) hQ) hs hl hl' hZ (fun i A hA => by
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hT0), hτrect i T hT A hA, mul_assoc,
        ENNReal.mul_inv_cancel hT0 hTt, mul_one]) hV
  set H := {ω | (∃ i, l < τn i ω T / volume T) ∨ τn i₀ ω Q / volume Q < l⁻¹}
  have hpt : ∀ᵐ ω ∂P, {ω | ¬ (lo * (l⁻¹ * volume Q) ≤ μ ω Q ∧
      μ ω T ≤ Fintype.card ι * (hi * (l * volume T)))}.indicator (fun ω => σ ω Q) ω ≤
      σ ω {x ∈ Q | (ω, x) ∈ S} + 2 * volume Q * H.indicator (fun ω => Y ω * Z ω) ω := by
    filter_upwards [hσ, hμ, ae_all_iff.2 hτ, hc] with ω h1 h2 h3 h4
    by_cases hb : ¬ (lo * (l⁻¹ * volume Q) ≤ μ ω Q ∧
      μ ω T ≤ Fintype.card ι * (hi * (l * volume T)))
    swap
    · exact (indicator_of_notMem hb _).trans_le zero_le
    refine (indicator_of_mem hb _).trans_le ?_
    by_cases hω : ω ∈ H
    · rw [indicator_of_mem hω]
      refine (measure_le_inter_add_mean_mul h1 hQ (hSec ω) hQ0 hQt
        fun x hx hxS => (h4 x hx hxS).1).trans_eq ?_
      change _ + 2 * Y ω * σn ω Q = _ + _
      have hZQ : volume Q * Z ω = σn ω Q := ENNReal.mul_div_cancel hQ0 hQt
      rw [← hZQ]
      congr 1
      ring
    · refine le_add_right (measure_mono fun x hx => ⟨hx, ?_⟩)
      by_contra hxS
      obtain ⟨_, hlo, hhi⟩ := h4 x hx hxS
      have hω' := not_or.1 hω
      exact hb (sum_mass_bounds h2 h3 hQ hT hQ0 hQt hT0 hTt i₀ hlo hhi (not_lt.1 hω'.2)
        fun i => not_lt.1 fun h => hω'.1 ⟨i, h⟩)
  refine (lintegral_mono_ae hpt).trans ?_
  have h2Q : 2 * volume Q ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hQt
  have hHm : AEMeasurable (fun ω => 2 * volume Q * H.indicator (fun ω => Y ω * Z ω) ω) P :=
    (((hY.mono hm le_rfl).aemeasurable.mul (hmass hσn hQ)).indicator₀ hH).const_mul _
  rw [lintegral_add_right' _ hHm, lintegral_const_mul' _ _ h2Q, lintegral_indicator₀ hH]
  exact add_le_add_right (mul_le_mul_right hfine _) _

end MatrixChaos.Spectra
