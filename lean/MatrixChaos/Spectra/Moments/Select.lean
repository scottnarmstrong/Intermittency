module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import MatrixChaos.Spectra.Moments.InverseJensen

/-! The inverse-moment inequality for a density and a restarted measure which are selected among
finitely many by an event of the past (`12-spectra.tex:109`). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MatrixChaos.Spectra

variable {Ω V T : Type*} [MeasurableSpace V] [Fintype T]
  [MeasurableSpace T] [MeasurableSingletonClass T]

omit [MeasurableSpace V] [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T] in
theorem ennreal_rpow_neg_le_rpow_neg {x y : ℝ≥0∞} (h : x ≤ y) {p : ℝ} (hp : 0 ≤ p) :
    y ^ (-p) ≤ x ^ (-p) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h hp)

private theorem lintegral_select [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → T} (hS : Measurable S) {A : Set Ω}
    (hA : MeasurableSet A) (h : T → Ω → ℝ≥0∞) :
    ∫⁻ ω in A, h (S ω) ω ∂P = ∑ s, ∫⁻ ω in A ∩ S ⁻¹' {s}, h s ω ∂P := by
  have hm (s : T) : MeasurableSet (A ∩ S ⁻¹' {s}) := hA.inter (hS (measurableSet_singleton s))
  have hU : A = ⋃ s, A ∩ S ⁻¹' {s} := by
    ext ω
    simp
  conv_lhs => rw [hU]
  rw [lintegral_iUnion hm fun s t hst => Set.disjoint_left.2 fun ω h1 h2 =>
    hst (h1.2.symm.trans h2.2), tsum_fintype]
  exact Finset.sum_congr rfl fun s _ => setLIntegral_congr_fun (hm s) fun ω hω => by
    rw [show S ω = s from hω.2]

theorem lintegral_rpow_neg_le_of_selection {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hG : G ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {vol : Measure V} {Q : Set V} (hQ : MeasurableSet Q)
    (hQ0 : vol Q ≠ 0) (hQt : vol Q ≠ ⊤) {S : Ω → T} (hS : Measurable[G] S)
    {σ : T → Ω → Measure V} (hσ : ∀ s, AEMeasurable (σ s) P)
    (hmean : ∀ s A, MeasurableSet[G] A → ∀ B, MeasurableSet B →
      ∫⁻ ω in A, σ s ω B ∂P = P A * vol B)
    {W : T → Ω × V → ℝ≥0∞} (hW : ∀ s, @Measurable _ _ (@Prod.instMeasurableSpace _ _ G _) _ (W s))
    (hW0 : ∀ s z, W s z ≠ 0) (hWt : ∀ s z, W s z ≠ ⊤) {p r : ℝ} (hp : 0 < p) (hpr : p < r)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hinv : ∀ s A, MeasurableSet[G] A →
      ∫⁻ ω in A, (σ s ω Q / vol Q) ^ (-(p * (1 + r) / (r - p))) ∂P ≤ C * P A)
    {m : Ω → ℝ≥0∞} (hm : ∀ᵐ ω ∂P, ∫⁻ x in Q, W (S ω) (ω, x) ∂σ (S ω) ω ≤ m ω) :
    ∫⁻ ω, (m ω / vol Q) ^ (-p) ∂P ≤ C ^ ((r - p) / r) *
      ((vol Q)⁻¹ * ∫⁻ x in Q, ∫⁻ ω, W (S ω) (ω, x) ^ (-r) ∂P ∂vol) ^ (p / r) := by
  have hS' : Measurable S := hS.mono hG le_rfl
  have hcQ : (vol Q)⁻¹ * vol Q = 1 := ENNReal.inv_mul_cancel hQ0 hQt
  let κ : Measure V := (vol Q)⁻¹ • vol.restrict Q
  have hκ : IsProbabilityMeasure κ := ⟨by simpa [κ] using hcQ⟩
  let ρ (ω : Ω) : Measure V := (vol Q)⁻¹ • (σ (S ω) ω).restrict Q
  have hρ1 (ω : Ω) {B : Set V} (hB : MeasurableSet B) : ρ ω B = (vol Q)⁻¹ * σ (S ω) ω (B ∩ Q) := by
    simp [ρ, Measure.restrict_apply hB]
  have hρ : AEMeasurable ρ P := by
    have h1 : AEMeasurable (fun ω => σ (S ω) ω) P := by
      refine ⟨fun ω => (hσ (S ω)).mk _ ω, ?_, ?_⟩
      · exact (measurable_from_prod_countable_right (f := fun z : T × Ω => (hσ z.1).mk _ z.2)
          fun s => (hσ s).measurable_mk).comp (hS'.prodMk measurable_id)
      · filter_upwards [ae_all_iff.2 fun s => (hσ s).ae_eq_mk] with ω hω using hω (S ω)
    refine (Measure.measurable_of_measurable_coe
      (fun τ : Measure V => (vol Q)⁻¹ • τ.restrict Q) fun B hB => ?_).comp_aemeasurable h1
    simp only [Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul]
    exact (Measure.measurable_coe (hB.inter hQ)).const_mul _
  have hpart {A : Set Ω} (hA : MeasurableSet[G] A) (s : T) :
      MeasurableSet[G] (A ∩ S ⁻¹' {s}) := hA.inter (hS (measurableSet_singleton s))
  have hsum {A : Set Ω} (hA : MeasurableSet[G] A) : ∑ s, P (A ∩ S ⁻¹' {s}) = P A := by
    have h := lintegral_select (P := P) hS' (hG _ hA) fun _ _ => 1
    simpa using h.symm
  have hmean' (A : Set Ω) (B : Set V) (hA : MeasurableSet[G] A) (hB : MeasurableSet B) :
      ∫⁻ ω in A, ρ ω B ∂P = P A * κ B := by
    simp only [hρ1 _ hB]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hQ0),
      lintegral_select hS' (hG _ hA) fun s ω => σ s ω (B ∩ Q)]
    simp only [hmean _ _ (hpart hA _) _ (hB.inter hQ)]
    rw [← Finset.sum_mul, hsum hA]
    simp only [κ, Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul]
    ring
  have hinv' : ∫⁻ ω, ρ ω univ ^ (-(p * (1 + r) / (r - p))) ∂P ≤ C := by
    have h (ω : Ω) : ρ ω univ = σ (S ω) ω Q / vol Q := by
      rw [hρ1 _ .univ, univ_inter, ENNReal.div_eq_inv_mul]
    simp only [h]
    rw [← setLIntegral_univ, lintegral_select hS' .univ
      fun s ω => (σ s ω Q / vol Q) ^ (-(p * (1 + r) / (r - p)))]
    refine (Finset.sum_le_sum fun s _ => hinv s _ (hpart .univ s)).trans_eq ?_
    rw [← Finset.mul_sum, hsum .univ, measure_univ, mul_one]
  have hWS : @Measurable _ _ (@Prod.instMeasurableSpace _ _ G _) _
      fun z : Ω × V => W (S z.1) z := by
    let _ : MeasurableSpace Ω := G
    exact (measurable_from_prod_countable_right (f := fun z : T × (Ω × V) => W z.1 z.2) hW).comp
      ((hS.comp measurable_fst).prodMk measurable_id)
  have hZ : @Measurable Ω Ω mΩ G id := fun A hA => hG A hA
  have key := @lintegral_rpow_neg_le_of_conditional_mean Ω Ω V mΩ G _ P _ id hZ κ hκ ρ hρ
    hmean' (fun z => W (S z.1) z) hWS (fun z => hW0 _ z) (fun z => hWt _ z) p r hp hpr C hC hinv'
  refine le_trans (lintegral_mono_ae (hm.mono fun ω hω => ?_)) (key.trans_eq ?_)
  · refine ennreal_rpow_neg_le_rpow_neg ?_ hp.le
    simp only [ρ, id, lintegral_smul_measure, smul_eq_mul]
    rw [ENNReal.div_eq_inv_mul]
    gcongr
  · simp only [κ, id, lintegral_smul_measure, smul_eq_mul]

end MatrixChaos.Spectra
