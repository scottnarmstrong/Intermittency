module

public import AnomalousScaling.Proof.Recurrence.Cells
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Prelim.Shared.ShellSigma
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import Mathlib.MeasureTheory.Integral.Prod
import AnomalousScaling.Weighted.Sigma.Independence
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Basic

/-! # Averages and independent observations

A finite set of cell indices carries uniform counting measure. The product
measure with the environment law realizes the cell and environment averages.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Proof

section Uniform

variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {μ : Measure Ω}

/-- Product with normalized counting measure on the cell indices. -/
noncomputable def recurrenceCellLaw (μ : Measure Ω) : Measure (Ω × ι) :=
  (Nat.card ι : ℝ≥0∞)⁻¹ • μ.prod Measure.count

/-- Sections with measurable versions have a jointly measurable version. -/
private theorem exists_measurable_sections [Fintype ι] {E : Type*} [MeasurableSpace E]
    {f : Ω × ι → E} (hf : ∀ i, AEMeasurable (fun ω ↦ f (ω, i)) μ) :
    ∃ g : Ω × ι → E, Measurable g ∧ (∀ i, (fun ω ↦ f (ω, i)) =ᵐ[μ] fun ω ↦ g (ω, i)) ∧
      f =ᵐ[μ.prod Measure.count] g := by
  let g (ωi : Ω × ι) := (hf ωi.2).mk (fun ω ↦ f (ω, ωi.2)) ωi.1
  have h : ∀ᵐ ω ∂μ, ∀ i, f (ω, i) = g (ω, i) := ae_all_iff.2 fun i ↦ (hf i).ae_eq_mk
  exact ⟨g, measurable_from_prod_countable_left fun i ↦ (hf i).measurable_mk,
    fun i ↦ (hf i).ae_eq_mk, ((Measure.quasiMeasurePreserving_fst (μ := μ)
      (ν := Measure.count)).ae h).mono fun z hz ↦ hz z.2⟩

/-- A function of the environment and finitely many indices is a.e. measurable if its sections are. -/
theorem recurrence_aemeasurable_prod [Fintype ι] {E : Type*} [MeasurableSpace E] {f : Ω × ι → E}
    (hf : ∀ i, AEMeasurable (fun ω ↦ f (ω, i)) μ) :
    AEMeasurable f (recurrenceCellLaw μ) := by
  obtain ⟨g, hg, -, hprod⟩ := exists_measurable_sections hf
  exact ⟨g, hg, Measure.ae_le_iff_absolutelyContinuous.mpr Measure.smul_absolutelyContinuous hprod⟩

/-- Integrating a nonnegative function under the cell law is the mean of its section integrals. -/
private theorem recurrence_lintegral_cellLaw [Fintype ι] {f : Ω × ι → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (fun ω ↦ f (ω, i)) μ) :
    ∫⁻ z, f z ∂recurrenceCellLaw μ =
      (∑ i, ∫⁻ ω, f (ω, i) ∂μ) / (Fintype.card ι : ℝ≥0∞) := by
  obtain ⟨g, hg, h, hprod⟩ := exists_measurable_sections hf
  rw [recurrenceCellLaw, Nat.card_eq_fintype_card, lintegral_smul_measure, smul_eq_mul, lintegral_congr_ae hprod,
    lintegral_prod _ hg.aemeasurable, div_eq_mul_inv, mul_comm]
  congr 1
  simp_rw [lintegral_count, tsum_fintype]
  rw [lintegral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ lintegral_congr_ae (h i).symm
  · intro i _
    exact hg.comp measurable_prodMk_right

/-- The signed version of the section integral formula for the cell law. -/
private theorem recurrence_integral_cellLaw [Fintype ι] [SFinite μ] {f : Ω × ι → ℝ}
    (hf : Integrable f (recurrenceCellLaw μ)) :
    (∫ z, f z ∂recurrenceCellLaw μ) =
      (∑ i, ∫ ω, f (ω, i) ∂μ) / (Fintype.card ι : ℝ) := by
  by_cases hι : Nonempty ι
  · have hcard : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
    have hc : ((Nat.card ι : ℝ≥0∞)⁻¹) ≠ ⊤ := by
      rw [ENNReal.inv_ne_top, Nat.card_eq_fintype_card, Nat.cast_ne_zero]
      exact hcard
    have hprod : Integrable f (μ.prod Measure.count) :=
      (integrable_smul_measure (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) hc).1 hf
    rw [recurrenceCellLaw, integral_smul_measure, integral_prod_symm f hprod, integral_count,
      ENNReal.toReal_inv, Nat.card_eq_fintype_card, ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv,
      mul_comm]
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    rw [integral_of_isEmpty]
    simp

/-- The probability law of two independent observations gives the iterated nonnegative integral. -/
theorem recurrence_lintegral_indepFun {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [IsProbabilityMeasure μ] {a : Ω → X} {b : Ω → Y}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) (hind : IndepFun a b μ)
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f (a ω, b ω) ∂μ) = ∫⁻ ω, ∫⁻ ω', f (a ω, b ω') ∂μ ∂μ := by
  have he (x : X) :
      ∫⁻ y, f (x, y) ∂μ.map b = ∫⁻ ω, f (x, b ω) ∂μ :=
    lintegral_map' (hf.comp measurable_prodMk_left).aemeasurable hb
  have hm : Measurable (fun x ↦ ∫⁻ y, f (x, y) ∂μ.map b) := hf.lintegral_prod_right'
  calc
    _ = ∫⁻ z, f z ∂μ.map (fun ω ↦ (a ω, b ω)) :=
      (lintegral_map' hf.aemeasurable (ha.prodMk hb)).symm
    _ = ∫⁻ x, ∫⁻ y, f (x, y) ∂μ.map b ∂μ.map a := by
      rw [hind.map_prod_eq_prod_map_map ha hb, lintegral_prod _ hf.aemeasurable]
    _ = _ := by
      rw [lintegral_map' hm.aemeasurable ha]
      exact lintegral_congr fun ω ↦ he (a ω)

/-- Independent integrable observations may be integrated in either order. -/
theorem recurrence_integral_indepFun {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure μ]
    {a : Ω → X} {b : Ω → Y}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) (hind : IndepFun a b μ)
    {f : X × Y → E} (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω ↦ f (a ω, b ω)) μ) :
    (∫ ω, f (a ω, b ω) ∂μ) = ∫ ω, ∫ ω', f (a ω, b ω') ∂μ ∂μ := by
  have he (x : X) :
      ∫ y, f (x, y) ∂μ.map b = ∫ ω, f (x, b ω) ∂μ :=
    integral_map hb (hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have hm : StronglyMeasurable (fun x ↦ ∫ y, f (x, y) ∂μ.map b) := hf.integral_prod_right'
  have hind' := hind.map_prod_eq_prod_map_map ha hb
  have hif : Integrable f ((μ.map a).prod (μ.map b)) := by
    rw [← hind', integrable_map_measure hf.aestronglyMeasurable (ha.prodMk hb)]
    exact hi
  calc
    _ = ∫ z, f z ∂μ.map (fun ω ↦ (a ω, b ω)) :=
      (integral_map (ha.prodMk hb) hf.aestronglyMeasurable).symm
    _ = ∫ x, ∫ y, f (x, y) ∂μ.map b ∂μ.map a := by
      rw [hind', integral_prod _ hif]
    _ = _ := by
      rw [integral_map ha hm.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ he (a ω))

end Uniform

instance recurrence_sigmaMeasurableSingleton {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)] :
    MeasurableSingletonClass (Σ i, β i) where
  measurableSet_singleton := by
    rintro ⟨i, x⟩
    change @MeasurableSet _ (⨅ j, (inferInstance : MeasurableSpace (β j)).map (Sigma.mk j)) _
    rw [MeasurableSpace.measurableSet_iInf]
    intro j
    change MeasurableSet (Sigma.mk j ⁻¹' {⟨i, x⟩})
    by_cases hj : j = i
    · subst j
      have h : Sigma.mk i ⁻¹' {⟨i, x⟩} = {x} := by
        ext y
        simp
      rw [h]
      exact measurableSet_singleton x
    · have h : Sigma.mk j ⁻¹' {⟨i, x⟩} = ∅ := by
        ext y
        simp [hj]
      rw [h]
      exact MeasurableSet.empty

section Pair

variable {d : ℕ} {n L' L m : ℤ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem finite_pairCellSigma (d : ℕ) (n L' L m : ℤ) :
    Finite (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) := by
  let : Finite (pairIndex d n L' L m) := finite_pairIndex d n L' L m
  let (i : pairIndex d n L' L m) : Finite (pairCells d n L' i.1) := finite_pairCells i.1
  infer_instance

theorem pairCellAvg_eq_sum {f : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → ℝ}
    [hF : Fintype (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)] :
    pairCellAvg f = (∑ iy : Σ i : pairIndex d n L' L m, pairCells d n L' i.1, f iy.1 iy.2) /
      Fintype.card (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) := by
  classical
  let : Fintype (pairIndex d n L' L m) := @Fintype.ofFinite _ (finite_pairIndex d n L' L m)
  let (i : pairIndex d n L' L m) : Fintype (pairCells d n L' i.1) :=
    @Fintype.ofFinite _ (finite_pairCells i.1)
  have hF' : hF = (Sigma.instFintype :
      Fintype (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)) := Subsingleton.elim _ _
  cases hF'
  have he : (∑ᶠ i : pairIndex d n L' L m, (Nat.card (pairCells d n L' i.1) : ℝ)) =
      Fintype.card (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) := by
    simp only [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Nat.cast_sum]
    congr 1
    exact (Fintype.card_sigma (α := fun i : pairIndex d n L' L m ↦ pairCells d n L' i.1)).symm
  rw [pairCellAvg, he]
  congr 1
  simp only [finsum_eq_sum_of_fintype]
  exact (Fintype.sum_sigma' f).symm

/-- Conversion from the paper's cell average to a single nonnegative integral. -/
theorem recurrence_lintegral_pairCellAvg
    {f : (Ω × (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)) → ℝ}
    (hf : ∀ iy, AEMeasurable (fun ω ↦ f (ω, iy)) μ) (hn : ∀ z, 0 ≤ f z) :
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ f (ω, ⟨i, y⟩)) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (f z) ∂recurrenceCellLaw μ := by
  classical
  let ι := (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)
  let : Fintype ι := @Fintype.ofFinite _ (finite_pairCellSigma d n L' L m)
  by_cases hι : Nonempty ι
  · have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [recurrence_lintegral_cellLaw (fun i ↦ (hf i).ennreal_ofReal)]
    have hpoint (ω : Ω) : ENNReal.ofReal (pairCellAvg fun i y ↦ f (ω, ⟨i, y⟩)) =
        (∑ i : ι, ENNReal.ofReal (f (ω, i))) / (Fintype.card ι : ℝ≥0∞) := by
      rw [pairCellAvg_eq_sum, ENNReal.ofReal_div_of_pos hcard, ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hn (ω, i))]
    simp_rw [hpoint, div_eq_mul_inv]
    rw [lintegral_mul_const'' _ (Finset.univ.aemeasurable_fun_sum fun i _ ↦ (hf i).ennreal_ofReal), lintegral_finsetSum']
    exact fun i _ ↦ (hf i).ennreal_ofReal
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have : Fintype.card ι = 0 := Fintype.card_eq_zero
    rw [recurrence_lintegral_cellLaw (fun i ↦ (hf i).ennreal_ofReal)]
    simp_rw [pairCellAvg_eq_sum]
    simp

/-- Bochner integral conversion for an integrable block observation. -/
theorem recurrence_integral_pairCellAvg [SFinite μ]
    {f : (Ω × (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)) → ℝ}
    (hf : Integrable f (recurrenceCellLaw μ)) :
    (∫ ω, pairCellAvg (fun i y ↦ f (ω, ⟨i, y⟩)) ∂μ) =
      ∫ z, f z ∂recurrenceCellLaw μ := by
  classical
  let ι := (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)
  let : Fintype ι := @Fintype.ofFinite _ (finite_pairCellSigma d n L' L m)
  by_cases hι : Nonempty ι
  · have hcard : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
    have hc : ((Nat.card ι : ℝ≥0∞)⁻¹) ≠ ⊤ := by
      rw [ENNReal.inv_ne_top, Nat.card_eq_fintype_card, Nat.cast_ne_zero]
      exact hcard
    have hprod : Integrable f (μ.prod Measure.count) :=
      (integrable_smul_measure (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) hc).1 hf
    rw [recurrence_integral_cellLaw hf]
    simp_rw [pairCellAvg_eq_sum]
    rw [integral_div, integral_finsetSum]
    intro i _
    exact (Measure.ae_count_iff.mp hprod.prod_left_ae) i
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    rw [recurrence_integral_cellLaw hf]
    simp_rw [pairCellAvg_eq_sum]
    simp

/-- Independence from all lower shells implies independence from a local lower-shell observation. -/
theorem recurrence_indepFun_sigmaLE {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {M : ABKModel d} {l : ℤ} {U : Set (Vec d)}
    {X : (ℤ → ShellField d) → E} {Y : (ℤ → ShellField d) → F}
    (hind : Indep (MeasurableSpace.comap X inferInstance) (sigmaLE M l Set.univ) M.P.toMeasure)
    (hY : Measurable[sigmaLE M l U] Y) :
    IndepFun X Y M.P.toMeasure := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right hind (hY.comap_le.trans (Weighted.wtSigmaLE_mono M le_rfl (Set.subset_univ _)))

end Pair

end AnomalousScaling.Proof
