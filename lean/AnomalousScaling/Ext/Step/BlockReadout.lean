module

public import AnomalousScaling.Ext.Step.BlockTaylor
public import AnomalousScaling.Ext.Step.GrandMoment
import AnomalousScaling.SecondOrder.Chain1.Average
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Ext.Range.Block
import AnomalousScaling.Ext.Decor.Cutoff
import AnomalousScaling.Proof.Recurrence.MajorantS
import AnomalousScaling.Fresh.Vector.Moments

/-! # The real Taylor error in the original environment law

Combine the moments of individual residue pairs and read the integrated
Taylor error as a difference of structure-function and cell averages.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.SecondOrder AnomalousScaling.Proof AnomalousScaling.Decor
open scoped ENNReal

namespace AnomalousScaling.Step

variable {d : ℕ} [NeZero d] {n L' L m : ℤ}

omit [NeZero d] in
private theorem step_integral_completedLaw (M : ABKModel d) {f : (ℤ → ShellField d) → ℝ}
    (hf : AEStronglyMeasurable f M.P.toMeasure) :
    ∫ ω, f ω ∂completedLaw M = ∫ ω, f ω ∂M.P.toMeasure := by
  have htrim : (completedLaw M).trim (pi_le_completedSigma M) = M.P.toMeasure :=
    Measure.ext fun s hs ↦ by
      rw [trim_measurableSet_eq _ hs]
      rfl
  have hf' : AEStronglyMeasurable f ((completedLaw M).trim (pi_le_completedSigma M)) := htrim ▸ hf
  rw [integral_trim_ae (pi_le_completedSigma M) hf', htrim]

omit [NeZero d] in
private theorem step_pair_cell_real_bound (M : ABKModel d)
    {f : (ℤ → ShellField d) × (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) → ℝ}
    (hf : ∀ iy, AEMeasurable (fun ω ↦ f (ω, iy)) M.P.toMeasure) (h₀ : ∀ z, 0 ≤ f z)
    {A : ℝ} (hA : 0 ≤ A)
    (hB : ∀ i : pairIndex d n L' L m, ∫⁻ ω,
      ENNReal.ofReal (cellAvg (pairCells d n L' i.1) (fun y ↦ f (ω, ⟨i, y⟩))) ∂completedLaw M ≤
        ENNReal.ofReal A) :
    let ν := @recurrenceCellLaw _ _ (completedSigma M) _ (completedLaw M)
    Integrable f ν ∧ (∫ z, f z ∂ν) ≤ A := by
  let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
  let : Fintype I := @Fintype.ofFinite I (finite_pairCellSigma d n L' L m)
  have hM : AEMeasurable (fun ω ↦ ENNReal.ofReal (pairCellAvg fun i y ↦ f (ω, ⟨i, y⟩)))
      M.P.toMeasure := by
    simp only [pairCellAvg_eq_sum, div_eq_mul_inv]
    exact ((Finset.aemeasurable_fun_sum _ fun i _ ↦ hf i).mul_const _).ennreal_ofReal
  apply step_cell_real_moment_of_lintegral M hf h₀ hA
  rw [← so_lintegral_completedLaw M hM]
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  exact @so_lintegral_pair_le _ (completedSigma M) (completedLaw M) d n L' L m
    (fun ω i y ↦ f (ω, ⟨i, y⟩)) (fun i y ↦ (so_measurable_completed M (hf ⟨i, y⟩)).aemeasurable (μ := completedLaw M))
    (fun ω i y ↦ h₀ (ω, ⟨i, y⟩)) _ hB

omit [NeZero d] in
private theorem step_integrable_completedLaw (M : ABKModel d) {f : (ℤ → ShellField d) → ℝ}
    (hf : Integrable f M.P.toMeasure) : Integrable f (completedLaw M) := by
  have hm := so_measurable_completed M hf.aemeasurable
  have ht := so_lintegral_completedLaw M hf.aemeasurable.enorm
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, ht]
  exact hf.hasFiniteIntegral

omit [NeZero d] in
private theorem step_section_integrable_of_cellAvg_bound {Ω : Type*} {s : Set (Fin d → ℤ)}
    (mΩ : MeasurableSpace Ω) (μ : Measure[mΩ] Ω)
    {f : Ω → s → ℝ} [Fintype s] (hf : ∀ y, Measurable[mΩ] (fun ω ↦ f ω y))
    (hf₀ : ∀ ω y, 0 ≤ f ω y)
    (hB : ∫⁻ ω, ENNReal.ofReal (cellAvg s (f ω)) ∂μ < ⊤) (y : s) :
    Integrable (fun ω ↦ f ω y) μ := by
  let : MeasurableSpace Ω := mΩ
  let : Nonempty s := ⟨y⟩
  have hc : (0 : ℝ) < Fintype.card s := Nat.cast_pos.mpr Fintype.card_pos
  have hpoint ω : f ω y ≤ Fintype.card s * cellAvg s (f ω) := by
    classical
    rw [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← mul_div_assoc,
      mul_comm, mul_div_cancel_right₀ _ hc.ne']
    exact Finset.single_le_sum (f := f ω) (fun u _ ↦ hf₀ ω u) (Finset.mem_univ y)
  have hAm : Measurable fun ω ↦ cellAvg s (f ω) := by
    simp only [cellAvg, finsum_eq_sum_of_fintype, div_eq_mul_inv]
    exact (Finset.measurable_fun_sum _ fun y _ ↦ hf y).mul_const _
  refine ⟨(hf y).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ hf₀ ω y)).2 ?_⟩
  refine (lintegral_mono (fun ω ↦ ENNReal.ofReal_le_ofReal (hpoint ω))).trans_lt ?_
  simp only [ENNReal.ofReal_mul hc.le]
  rw [lintegral_const_mul'' _ hAm.ennreal_ofReal.aemeasurable]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB

omit [NeZero d] in
private theorem step_integrable_of_pair_sections {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω)
    {f : Ω × (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) → ℝ}
    (hf : ∀ i, Integrable (fun ω ↦ f (ω, i)) μ) (h₀ : ∀ z, 0 ≤ f z) :
    Integrable f (recurrenceCellLaw μ) := by
  let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
  let : Fintype I := @Fintype.ofFinite I (finite_pairCellSigma d n L' L m)
  have hm := recurrence_aemeasurable_prod (f := f) (fun i ↦ (hf i).aemeasurable)
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h₀)).2 ?_⟩
  rw [← recurrence_lintegral_pairCellAvg (fun i ↦ (hf i).aemeasurable) h₀]
  exact (lintegral_mono fun _ ↦ Real.ofReal_le_enorm _).trans_lt
    (recurrence_integrable_pairCellAvg (fun i y ↦ hf ⟨i, y⟩)).hasFiniteIntegral

omit [NeZero d] in
private theorem step_readout_cell_error (M : ABKModel d)
    {F G Q : (ℤ → ShellField d) × (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) → ℝ}
    (hF : ∀ z, 0 ≤ F z) (hFm : ∀ i, AEMeasurable (fun ω ↦ F (ω, i)) M.P.toMeasure)
    (hGavg : AEStronglyMeasurable (fun ω ↦ pairCellAvg (fun i y ↦ G (ω, ⟨i, y⟩))) M.P.toMeasure)
    (hQavg : AEStronglyMeasurable (fun ω ↦ pairCellAvg (fun i y ↦ Q (ω, ⟨i, y⟩))) M.P.toMeasure)
    {x : ℝ≥0∞}
    (hx : x = ∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun i y ↦ F (ω, ⟨i, y⟩))) ∂M.P.toMeasure)
    {p A : ℝ} :
    let ν := @recurrenceCellLaw _ _ (completedSigma M) _ (completedLaw M)
    Integrable F ν → Integrable G ν → Integrable Q ν →
    |(∫ z, F z ∂ν) - (∫ z, G z ∂ν) - p * (∫ z, Q z ∂ν)| ≤ A →
    x < ⊤ ∧ |x.toReal - (∫ ω, pairCellAvg (fun i y ↦ G (ω, ⟨i, y⟩)) ∂M.P.toMeasure) -
      p * (∫ ω, pairCellAvg (fun i y ↦ Q (ω, ⟨i, y⟩)) ∂M.P.toMeasure)| ≤ A := by
  intro ν hFi hGi hQi hErr
  let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
  let : Fintype I := @Fintype.ofFinite I (finite_pairCellSigma d n L' L m)
  have hFavg : AEMeasurable (fun ω ↦ ENNReal.ofReal (pairCellAvg fun i y ↦ F (ω, ⟨i, y⟩)))
      M.P.toMeasure := by
    simp only [pairCellAvg_eq_sum, div_eq_mul_inv]
    exact ((Finset.aemeasurable_fun_sum _ fun i _ ↦ hFm i).mul_const _).ennreal_ofReal
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  rw [hx, ← so_lintegral_completedLaw M hFavg,
    recurrence_lintegral_pairCellAvg (fun i ↦ (so_measurable_completed M (hFm i)).aemeasurable) hF,
    ← ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF)]
  refine ⟨ENNReal.ofReal_lt_top, ?_⟩
  rw [ENNReal.toReal_ofReal (integral_nonneg hF), ← step_integral_completedLaw M hGavg,
    recurrence_integral_pairCellAvg hGi, ← step_integral_completedLaw M hQavg,
    recurrence_integral_pairCellAvg hQi]
  exact hErr

private theorem step_grand_joint_moment (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 0 < p) (hS : structureFunction M n e e' p L' < ⊤) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν := @recurrenceCellLaw _ I (completedSigma M) _ (completedLaw M)
    let X (z : (ℤ → ShellField d) × I) := vecNorm (obsGrand M hs e' z.2.2 z.1) ^ p
    (∀ i : I, Integrable (fun ω ↦ X (ω, i)) (completedLaw M)) ∧
    (∫ z, X z ∂ν) ≤ (structureFunction M n e e' p L').toReal := by
  intro I ν X
  let S := (structureFunction M n e e' p L').toReal
  have hXm (i : I) : AEMeasurable (fun ω ↦ X (ω, i)) M.P.toMeasure := by
    have H := recurrence_aemeasurable_transposeMul (μ := M.P.toMeasure) (recurrence_measurable_grandCell M hs i.2).aemeasurable
      (aemeasurable_const (b := e'))
    exact (Fresh.Vector.continuous_euclideanVecNorm.measurable.comp_aemeasurable H).pow_const _
  have hX₀ (z : (ℤ → ShellField d) × I) : 0 ≤ X z := Real.rpow_nonneg (vecNorm_nonneg _) _
  have hGrandPair (i : pairIndex d n L' L m) :
      ∫⁻ ω, ENNReal.ofReal (cellAvg (pairCells d n L' i.1) fun y ↦ X (ω, ⟨i, y⟩)) ∂completedLaw M ≤
        ENNReal.ofReal S := by
    have h := step_grand_weighted_moment M hd hγ hcstar hM hrot hs i he he' hp
      (X := fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one)
    rw [ENNReal.ofReal_toReal hS.ne]
    simpa only [X, Real.one_rpow, one_mul, ENNReal.ofReal_one, ENNReal.one_rpow,
      lintegral_const, measure_univ, mul_one] using h.le
  let : ∀ i : pairIndex d n L' L m, Fintype (pairCells d n L' i.1) :=
    fun i ↦ @Fintype.ofFinite _ (finite_pairCells i.1)
  refine ⟨fun i ↦ step_section_integrable_of_cellAvg_bound (completedSigma M)
    (completedLaw M) (f := fun ω y ↦ X (ω, ⟨i.1, y⟩))
    (fun y ↦ so_measurable_completed M (hXm ⟨i.1, y⟩)) (fun ω y ↦ hX₀ (ω, ⟨i.1, y⟩))
    ((hGrandPair i.1).trans_lt ENNReal.ofReal_lt_top) i.2, ?_⟩
  exact (step_pair_cell_real_bound M hXm hX₀ ENNReal.toReal_nonneg hGrandPair).2

omit [NeZero d] in
private theorem step_joint_cutoff_integrable (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e' : Vec d) {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hK : ∀ i, AEMeasurable (coarseSlope M hs i) M.P.toMeasure) :
    let Ω := ℤ → ShellField d
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν := @recurrenceCellLaw Ω I (completedSigma M) _ (completedLaw M)
    let X (z : Ω × I) := obsGrand M hs e' z.2.2 z.1
    let P (z : Ω × I) := laggedFactor M hs z.2.1 z.1
    let K (z : Ω × I) := coarseSlope M hs z.2.1 z.1
    let Q (z : Ω × I) := matInner (cutoffSlopeTest p (X z) (P z)) (K z)
    Integrable (fun z : Ω × I ↦ vecNorm (X z) ^ p * matrixOperatorNorm (K z)) ν →
    Integrable Q ν := by
  intro Ω I ν X P K Q hv
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have hP₀ (i : I) : AEMeasurable (fun ω ↦ P (ω, i)) M.P.toMeasure :=
    recurrence_aemeasurable_sigmaIoc (AnomalousScaling.Block.block_factors_indep_past M hs i.1).2.1
  have hX₀ (i : I) : AEMeasurable (fun ω ↦ X (ω, i)) M.P.toMeasure :=
    recurrence_aemeasurable_transposeMul (recurrence_measurable_grandCell M hs i.2).aemeasurable
      (aemeasurable_const (b := e'))
  let : MeasurableSpace Ω := completedSigma M
  have hXm : Measurable X := measurable_from_prod_countable_left fun i ↦ (hX₀ i).nullMeasurable
  have hPm : Measurable P := measurable_from_prod_countable_left fun i ↦ (hP₀ i).nullMeasurable
  have hKm : Measurable K := measurable_from_prod_countable_left fun i ↦ (hK i.1).nullMeasurable
  exact step_cutoff_pairing_integrable hp hp₂ hXm hPm hKm hv

omit [NeZero d] in
private theorem step_block_error_to_environment (M : ABKModel d) {γ : ℝ}
    (hrot : IsRotationInvariant M)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p C : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hK : ∀ i, AEMeasurable (coarseSlope M hs i) M.P.toMeasure)
    :
    let S := (structureFunction M n e e' p L').toReal
    let G (ω : ℤ → ShellField d) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      vecNorm (matVecMul (matTranspose (1 + blockFresh M hs i ω)) (obsChild M hs e' (i := i) y ω)) ^ p
    let Q (ω : ℤ → ShellField d) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      matInner (cutoffSlopeTest p (obsGrand M hs e' (i := i) y ω) (laggedFactor M hs i ω))
        (coarseSlope M hs i ω)
    let σ (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) :=
      matrixOperatorNorm (coarseSlope M hs i ω)
    let Ω := ℤ → ShellField d
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν := @recurrenceCellLaw Ω I (completedSigma M) _ (completedLaw M)
    let X (z : Ω × I) := obsGrand M hs e' z.2.2 z.1
    (∀ i y, Integrable (fun ω ↦ G ω i y) M.P.toMeasure) →
    AEStronglyMeasurable (fun ω ↦ pairCellAvg (Q ω)) M.P.toMeasure →
    let F (z : Ω × I) := vecNorm (matVecMul (matTranspose (parentCell M hs z.2.2 z.1)) e') ^ p
    (Integrable F ν ∧
      |(∫ z, F z ∂ν) - (∫ z : Ω × I, G z.1 z.2.1 z.2.2 ∂ν) -
        p * (∫ z : Ω × I, Q z.1 z.2.1 z.2.2 ∂ν)| ≤ 248 * C * γ * S) →
    Integrable (fun z : Ω × I ↦ G z.1 z.2.1 z.2.2) ν →
    Integrable (fun z : Ω × I ↦ vecNorm (X z) ^ p * σ z.2.1 z.1) ν →
    structureFunction M n e e' p m < ⊤ ∧
      |(structureFunction M n e e' p m).toReal -
        (∫ ω, pairCellAvg (G ω) ∂M.P.toMeasure) -
        p * (∫ ω, pairCellAvg (Q ω) ∂M.P.toMeasure)| ≤ 248 * C * γ * S := by
  intro S G Q σ Ω I ν X hG hQavg F hTaylor hGc hv
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hnorm {V : Ω → Vec d} (hV : AEMeasurable V M.P.toMeasure) :
      AEMeasurable (fun ω ↦ vecNorm (V ω) ^ p) M.P.toMeasure :=
    (Fresh.Vector.continuous_euclideanVecNorm.measurable.comp_aemeasurable hV).pow_const _
  have hF (z : Ω × I) : 0 ≤ F z := Real.rpow_nonneg (vecNorm_nonneg _) _
  have hFm (i : I) : AEMeasurable (fun ω ↦ F (ω, i)) M.P.toMeasure :=
    hnorm (recurrence_aemeasurable_transposeMul (recurrence_measurable_parentCell M hs i.2).aemeasurable
      (aemeasurable_const (b := e')))
  have hGavg := recurrence_integrable_pairCellAvg hG
  have hQc := step_joint_cutoff_integrable M hs e' hp hp₂ hK hv
  exact step_readout_cell_error M (F := F) (G := fun z : Ω × I ↦ G z.1 z.2.1 z.2.2)
    (Q := fun z : Ω × I ↦ Q z.1 z.2.1 z.2.2) hF hFm hGavg.aestronglyMeasurable hQavg
    (recurrence_parent_moment_of_pos M hrot he he' hp0 hs) hTaylor.1 hGc hQc hTaylor.2

omit [NeZero d] in
private theorem step_readout_with_cell_moments (M : ABKModel d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256)
    (hrot : IsRotationInvariant M)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p C : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hC : 4 ≤ C)
    (hK : ∀ i, AEMeasurable (coarseSlope M hs i) M.P.toMeasure)
    :
    let S := (structureFunction M n e e' p L').toReal
    let G (ω : ℤ → ShellField d) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      vecNorm (matVecMul (matTranspose (1 + blockFresh M hs i ω)) (obsChild M hs e' (i := i) y ω)) ^ p
    let Q (ω : ℤ → ShellField d) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      matInner (cutoffSlopeTest p (obsGrand M hs e' (i := i) y ω) (laggedFactor M hs i ω))
        (coarseSlope M hs i ω)
    let σ (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) :=
      matrixOperatorNorm (coarseSlope M hs i ω)
    let Ω := ℤ → ShellField d
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν := @recurrenceCellLaw Ω I (completedSigma M) _ (completedLaw M)
    let X (z : Ω × I) := obsGrand M hs e' z.2.2 z.1
    let P (z : Ω × I) := laggedFactor M hs z.2.1 z.1
    let R (z : Ω × I) := obsRemV M hs e' z.2.2 z.1
    let Z (z : Ω × I) := matVecMul (matTranspose (P z)) (X z)
    (Integrable (fun z ↦ vecNorm (Z z) ^ p) ν ∧ (∫ z, vecNorm (Z z) ^ p ∂ν) ≤ C * S) →
    (∀ k ∈ ({0, 1, p} : Set ℝ), Integrable (fun z ↦ vecNorm (R z) ^ p * σ z.2.1 z.1 ^ k) ν ∧
      (∫ z, vecNorm (R z) ^ p * σ z.2.1 z.1 ^ k ∂ν) ≤ C * γ ^ ((p + k) / 2) * S) →
    (∀ v : ℝ, 0 < v → v ≤ 2 * p → Integrable (fun z ↦ vecNorm (X z) ^ p * σ z.2.1 z.1 ^ v) ν ∧
      (∫ z, vecNorm (X z) ^ p * σ z.2.1 z.1 ^ v ∂ν) ≤ C * γ ^ (v / 2) * S) →
    (∀ i : I, Integrable (fun ω ↦ vecNorm (X (ω, i)) ^ p) (completedLaw M)) →
    (∫ z, vecNorm (X z) ^ p ∂ν) ≤ S →
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
      vecNorm (obsRemW M hs e' (i := i) y ω) ^ p) ∂M.P.toMeasure) ≤ ENNReal.ofReal (C * γ ^ p * S) →
    (∀ i, M.P.toMeasure {ω | 1 / 8 < matrixFrobeniusNorm (laggedFactor M hs i ω - 1)} ≤
      ENNReal.ofReal (4 * γ ^ p)) →
    (∀ i y, Integrable (fun ω ↦ G ω i y) M.P.toMeasure) →
    AEStronglyMeasurable (fun ω ↦ pairCellAvg (Q ω)) M.P.toMeasure →
    structureFunction M n e e' p m < ⊤ ∧
      |(structureFunction M n e e' p m).toReal -
        (∫ ω, pairCellAvg (G ω) ∂M.P.toMeasure) -
        p * (∫ ω, pairCellAvg (Q ω) ∂M.P.toMeasure)| ≤ 248 * C * γ * S := by
  intro S G Q σ Ω I ν X P R Z hZ' hR' hX' hXsec hGrand hW hTail hG hQavg
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hS₀ : 0 ≤ S := ENNReal.toReal_nonneg
  let F (z : Ω × I) := vecNorm (matVecMul (matTranspose (parentCell M hs z.2.2 z.1)) e') ^ p
  let : MeasurableSpace Ω := completedSigma M
  have hGsec (i : I) := step_integrable_completedLaw M (hG i.1 i.2)
  have hGc := step_integrable_of_pair_sections (completedLaw M)
    (f := fun z : Ω × I ↦ G z.1 z.2.1 z.2.2) hGsec
    (fun z ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
  have hTaylor : Integrable F ν ∧
      |(∫ z, F z ∂ν) - (∫ z : Ω × I, G z.1 z.2.1 z.2.2 ∂ν) -
        p * (∫ z : Ω × I, Q z.1 z.2.1 z.2.2 ∂ν)| ≤ 248 * C * γ * S := by
    exact step_block_taylor_of_relative_bounds M hs e' hp hp₂ hγ.1
      (hγ.2.trans (by norm_num)) hC hS₀ hK hZ' hR' hX' hW hXsec hGrand hTail hGc
  have hv := (hX' 1 one_pos (by linarith)).1
  simp only [Real.rpow_one] at hv
  exact step_block_error_to_environment M hrot hs he he' hp hp₂ hK hG hQavg hTaylor hGc hv

/-- The Taylor error after summing the residue pairs. This uses the section
moment estimates and the fresh and exceptional terms at their actual cells. -/
theorem step_block_readout (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p C : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hC : 4 ≤ C)
    (hK : ∀ i, AEMeasurable (coarseSlope M hs i) M.P.toMeasure)
    (hS : structureFunction M n e e' p L' < ⊤) :
    let S := (structureFunction M n e e' p L').toReal
    let G (ω : ℤ → ShellField d) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      vecNorm (matVecMul (matTranspose (1 + blockFresh M hs i ω)) (obsChild M hs e' (i := i) y ω)) ^ p
    let Q (ω : ℤ → ShellField d) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) :=
      matInner (cutoffSlopeTest p (obsGrand M hs e' (i := i) y ω) (laggedFactor M hs i ω))
        (coarseSlope M hs i ω)
    let σ (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) :=
      matrixOperatorNorm (coarseSlope M hs i ω)
    (∀ i : pairIndex d n L' L m, ∫⁻ ω, ENNReal.ofReal (cellAvg (pairCells d n L' i.1) fun y ↦
      vecNorm (matVecMul (matTranspose (laggedFactor M hs i ω)) (obsGrand M hs e' (i := i) y ω)) ^ p)
      ∂completedLaw M ≤ ENNReal.ofReal (C * S)) →
    (∀ k ∈ ({0, 1, p} : Set ℝ), ∀ i : pairIndex d n L' L m, ∫⁻ ω,
      ENNReal.ofReal (cellAvg (pairCells d n L' i.1) fun y ↦
        vecNorm (obsRemV M hs e' (i := i) y ω) ^ p * σ i ω ^ k) ∂completedLaw M ≤
      ENNReal.ofReal (C * γ ^ ((p + k) / 2) * S)) →
    (∀ v : ℝ, 0 < v → v ≤ 2 * p → ∀ i : pairIndex d n L' L m, ∫⁻ ω,
      ENNReal.ofReal (cellAvg (pairCells d n L' i.1) fun y ↦
        vecNorm (obsGrand M hs e' (i := i) y ω) ^ p * σ i ω ^ v) ∂completedLaw M ≤
      ENNReal.ofReal (C * γ ^ (v / 2) * S)) →
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
      vecNorm (obsRemW M hs e' (i := i) y ω) ^ p) ∂M.P.toMeasure) ≤ ENNReal.ofReal (C * γ ^ p * S) →
    (∀ i, M.P.toMeasure {ω | 1 / 8 < matrixFrobeniusNorm (laggedFactor M hs i ω - 1)} ≤
      ENNReal.ofReal (4 * γ ^ p)) →
    (∀ i y, Integrable (fun ω ↦ G ω i y) M.P.toMeasure) →
    AEStronglyMeasurable (fun ω ↦ pairCellAvg (Q ω)) M.P.toMeasure →
    structureFunction M n e e' p m < ⊤ ∧
      |(structureFunction M n e e' p m).toReal -
        (∫ ω, pairCellAvg (G ω) ∂M.P.toMeasure) -
        p * (∫ ω, pairCellAvg (Q ω) ∂M.P.toMeasure)| ≤ 248 * C * γ * S := by
  intro S G Q σ hZ hR hX hW hTail hG hQavg
  let Ω := ℤ → ShellField d
  let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hS₀ : 0 ≤ S := ENNReal.toReal_nonneg
  have hC₀ : 0 ≤ C := by linarith only [hC]
  let X (z : Ω × I) := obsGrand M hs e' z.2.2 z.1
  let P (z : Ω × I) := laggedFactor M hs z.2.1 z.1
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have hP₀ (i : pairIndex d n L' L m) : AEMeasurable (laggedFactor M hs i) M.P.toMeasure :=
    recurrence_aemeasurable_sigmaIoc (AnomalousScaling.Block.block_factors_indep_past M hs i).2.1
  have hT₀ (i : pairIndex d n L' L m) : AEMeasurable (blockFresh M hs i) M.P.toMeasure :=
    recurrence_aemeasurable_sigmaIoc (AnomalousScaling.Block.block_factors_indep_past M hs i).1
  have hX₀ (i : I) : AEMeasurable (fun ω ↦ X (ω, i)) M.P.toMeasure :=
    recurrence_aemeasurable_transposeMul (recurrence_measurable_grandCell M hs i.2).aemeasurable
      (aemeasurable_const (b := e'))
  have hRm (i : I) : AEMeasurable (obsRemV M hs e' i.2) M.P.toMeasure :=
    recurrence_aemeasurable_obsRemV M hs e' i.1 i.2 (hT₀ i.1) (hP₀ i.1)
  have hnorm {V : Ω → Vec d} (hV : AEMeasurable V M.P.toMeasure) :
      AEMeasurable (fun ω ↦ vecNorm (V ω) ^ p) M.P.toMeasure :=
    (Fresh.Vector.continuous_euclideanVecNorm.measurable.comp_aemeasurable hV).pow_const _
  have hσ (i : pairIndex d n L' L m) : AEMeasurable (σ i) M.P.toMeasure :=
    ShellField.continuous_matrixOperatorNorm.measurable.comp_aemeasurable (hK i)
  have hZ' := step_pair_cell_real_bound M (f := fun z ↦ vecNorm (matVecMul (matTranspose (P z)) (X z)) ^ p)
    (fun i ↦ hnorm (recurrence_aemeasurable_transposeMul (hP₀ i.1) (hX₀ i)))
    (fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (mul_nonneg hC₀ hS₀) hZ
  have hR' k hk := step_pair_cell_real_bound M
    (f := fun z ↦ vecNorm (obsRemV M hs e' z.2.2 z.1) ^ p * σ z.2.1 z.1 ^ k)
    (fun i ↦ (hnorm (hRm i)).mul ((hσ i.1).pow_const _))
    (fun _ ↦ mul_nonneg (Real.rpow_nonneg (vecNorm_nonneg _) _)
      (Real.rpow_nonneg (matrixOperatorNorm_nonneg _) _))
    (mul_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg hγ.1.le _)) hS₀) (hR k hk)
  have hX' v hv hvp := step_pair_cell_real_bound M
    (f := fun z ↦ vecNorm (X z) ^ p * σ z.2.1 z.1 ^ v)
    (fun i ↦ (hnorm (hX₀ i)).mul ((hσ i.1).pow_const _))
    (fun _ ↦ mul_nonneg (Real.rpow_nonneg (vecNorm_nonneg _) _)
      (Real.rpow_nonneg (matrixOperatorNorm_nonneg _) _))
    (mul_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg hγ.1.le _)) hS₀) (hX v hv hvp)
  obtain ⟨hXsec, hGrand⟩ := step_grand_joint_moment M hd hγ hcstar hM hrot hs he he' hp0 hS
  exact step_readout_with_cell_moments M hγ hrot hs he he' hp hp₂ hC hK
    hZ' hR' hX' hXsec hGrand hW hTail hG hQavg

end AnomalousScaling.Step
