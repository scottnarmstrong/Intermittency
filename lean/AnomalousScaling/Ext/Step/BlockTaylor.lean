module

public import AnomalousScaling.Ext.Step.CellAlgebra
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.laggedFactor
public import AnomalousScaling.Proof.Recurrence.Sampling
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import AnomalousScaling.Ext.Step.TaylorIntegral
import AnomalousScaling.Ext.Step.BlockTail
import AnomalousScaling.Ext.Range.Block
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import AnomalousScaling.Proof.Recurrence.ErrorIntegral
import AnomalousScaling.Proof.Recurrence.MajorantS
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.Fresh.Vector.Moments
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # The localized Taylor estimate on the AZ cell law

The measure is the shell law with the normalized counting measure of the
pair-cell index. The vector expansion identifies all its observations with
the original AZ quantities.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise RealInnerProductSpace

namespace AnomalousScaling.Step

open AnomalousScaling.Proof AnomalousScaling.Decor AnomalousScaling.Root

variable {d : ℕ} {n L' L m : ℤ}

private theorem step_measurable_cutoff {d : ℕ} : Measurable (slopeCutoff (d := d)) := by
  have h : Continuous (fun A : Fin d → Fin d → ℝ ↦ slopeCutoff (Matrix.of A)) :=
    contDiff_slopeCutoff.continuous.comp continuous_id
  exact h.measurable

private theorem step_integral_parent_error {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {F G Q : Ω → ℝ} {p ε : ℝ} (hG : Integrable G ν) (hQ : Integrable Q ν)
    (h : Integrable (fun ω ↦ F ω - G ω - p * Q ω) ν ∧
      |∫ ω, F ω - G ω - p * Q ω ∂ν| ≤ ε) :
    Integrable F ν ∧ |(∫ ω, F ω ∂ν) - (∫ ω, G ω ∂ν) - p * (∫ ω, Q ω ∂ν)| ≤ ε := by
  have hF : Integrable F ν := ((h.1.add (hQ.const_mul p)).add hG).congr
    (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply, sub_add_cancel])
  refine ⟨hF, ?_⟩
  have hEq := integral_sub (hF.sub hG) (hQ.const_mul p)
  simp only [Pi.sub_apply] at hEq
  rw [integral_sub hF hG, integral_const_mul] at hEq
  simpa only [hEq] using h.2

/-- A nonnegative cell moment bounded in the original environment law is
integrable in the joint cell law, with the same bound on its real integral. -/
theorem step_cell_real_moment_of_lintegral (M : ABKModel d)
    {f : (ℤ → ShellField d) × (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) → ℝ}
    (hm : ∀ i, AEMeasurable (fun ω ↦ f (ω, i)) M.P.toMeasure)
    (hf : ∀ z, 0 ≤ f z) {A : ℝ} (hA : 0 ≤ A)
    (h : (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ f (ω, ⟨i, y⟩)) ∂M.P.toMeasure) ≤
      ENNReal.ofReal A) :
    let ν := @recurrenceCellLaw _ _ (completedSigma M) _ (completedLaw M)
    Integrable f ν ∧ (∫ z, f z ∂ν) ≤ A := by
  classical
  intro ν
  let ι := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
  let : Fintype ι := @Fintype.ofFinite ι (finite_pairCellSigma d n L' L m)
  have hM : AEMeasurable (fun ω ↦ ENNReal.ofReal (pairCellAvg fun i y ↦ f (ω, ⟨i, y⟩))) M.P.toMeasure := by
    simp only [pairCellAvg_eq_sum, div_eq_mul_inv]
    exact ((Finset.aemeasurable_fun_sum _ fun i _ ↦ hm i).mul_const _).ennreal_ofReal
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hm' (i : ι) : Measurable (fun ω ↦ f (ω, i)) := (hm i).nullMeasurable
  have hν : (∫⁻ z, ENNReal.ofReal (f z) ∂ν) ≤ ENNReal.ofReal A := by
    rw [← recurrence_lintegral_pairCellAvg (fun i ↦ (hm' i).aemeasurable) hf,
      AnomalousScaling.SecondOrder.so_lintegral_completedLaw M hM]
    exact h
  have hfm : Measurable f := measurable_from_prod_countable_left hm'
  have hb := recurrence_integral_of_nonneg_bound hfm.aemeasurable hf hA
    (S := 1) ENNReal.one_lt_top (by simpa only [mul_one] using hν)
  simpa only [ENNReal.toReal_one, mul_one] using hb

private theorem step_restrict_pair_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ]
    {f : (Ω × (Σ i : pairIndex d n L' L m, pairCells d n L' i.1)) → ℝ}
    {B : Set (Ω × (Σ i : pairIndex d n L' L m, pairCells d n L' i.1))}
    (hB : MeasurableSet B) (hf : Integrable f (recurrenceCellLaw μ))
    (hsec : ∀ i, Integrable (fun ω ↦ f (ω, i)) μ)
    {D : ℝ}
    (h : ∀ iy, (∫ ω in {ω | (ω, iy) ∈ B}, f (ω, iy) ∂μ) ≤ D * ∫ ω, f (ω, iy) ∂μ) :
    IntegrableOn f B (recurrenceCellLaw μ) ∧
      (∫ z in B, f z ∂recurrenceCellLaw μ) ≤ D * ∫ z, f z ∂recurrenceCellLaw μ := by
  classical
  let ι := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
  have hsecB (i : ι) : MeasurableSet {ω | (ω, i) ∈ B} := measurable_prodMk_right hB
  have he (i : ι) : (fun ω ↦ B.indicator f (ω, i)) =
      {ω | (ω, i) ∈ B}.indicator (fun ω ↦ f (ω, i)) := rfl
  have hi : Integrable (B.indicator f) (recurrenceCellLaw μ) := hf.integrableOn.integrable_indicator hB
  refine ⟨hf.integrableOn, ?_⟩
  rw [← integral_indicator hB, ← recurrence_integral_pairCellAvg hi, ← recurrence_integral_pairCellAvg hf,
    recurrence_integral_pairCellAvg_sections (fun i y ↦ hsec ⟨i, y⟩),
    recurrence_integral_pairCellAvg_sections (fun i y ↦ by
      rw [he]; exact (hsec ⟨i, y⟩).integrableOn.integrable_indicator (hsecB ⟨i, y⟩)),
    ← recurrence_pairCellAvg_const_mul]
  apply recurrence_pairCellAvg_mono
  intro i y
  rw [he, integral_indicator (hsecB ⟨i, y⟩)]
  exact h ⟨i, y⟩

/-- The order-one multiplier moment makes the cutoff pairing integrable. -/
theorem step_cutoff_pairing_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Vec d} {P K : Ω → Mat d} {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hX : Measurable X) (hP : Measurable P) (hK : Measurable K)
    (hint : Integrable (fun z ↦ vecNorm (X z) ^ p * matrixOperatorNorm (K z)) μ) :
    Integrable (fun z ↦ matInner (cutoffSlopeTest p (X z) (P z)) (K z)) μ := by
  obtain ⟨D, _, htest⟩ := cutoffSlopeTest_estimates d
  have hm := recurrence_aemeasurable_matInner (μ := μ) ((measurable_cutoffSlopeTest
    (zero_lt_one.trans_le hp)).comp (hX.prodMk hP)).aemeasurable hK.aemeasurable
  refine (hint.const_mul ((d : ℝ) * D)).mono' hm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (recurrence_abs_matInner_le _ _).trans ?_
  have hb := (htest p hp hp₂ (X z)).2.1 (P z)
  calc
    _ ≤ (d : ℝ) * (D * vecNorm (X z) ^ p) * matrixOperatorNorm (K z) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
        (matrixOperatorNorm_nonneg _)
    _ = _ := by ring

/-- Step 2 on the original cell observables. The hypotheses on the cell law are
the relative moments of Step 1, the fresh moment, and the restricted moment
of the grandchild observation. -/
theorem step_block_taylor_of_relative_bounds (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e' : Vec d)
    {p γ C S : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hC : 4 ≤ C) (hS : 0 ≤ S)
    (hK : ∀ i, AEMeasurable (coarseSlope M hs i) M.P.toMeasure) :
    let Ω := ℤ → ShellField d
    let ι := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν : @Measure (Ω × ι) ((completedSigma M).prod inferInstance) :=
      @recurrenceCellLaw Ω ι (completedSigma M) _ (completedLaw M)
    let X (z : Ω × ι) := obsGrand M hs e' z.2.2 z.1
    let P (z : Ω × ι) := laggedFactor M hs z.2.1 z.1
    let K (z : Ω × ι) := coarseSlope M hs z.2.1 z.1
    let Z (z : Ω × ι) := matVecMul (matTranspose (P z)) (X z)
    let R (z : Ω × ι) := obsRemV M hs e' z.2.2 z.1
    let σ (z : Ω × ι) := matrixOperatorNorm (K z)
    let F (z : Ω × ι) := vecNorm (matVecMul (matTranspose (parentCell M hs z.2.2 z.1)) e') ^ p
    let G (z : Ω × ι) := vecNorm (matVecMul (matTranspose (1 + blockFresh M hs z.2.1 z.1))
      (obsChild M hs e' z.2.2 z.1)) ^ p
    let Q (z : Ω × ι) := matInner (cutoffSlopeTest p (X z) (P z)) (K z)
    (Integrable (fun z ↦ vecNorm (Z z) ^ p) ν ∧ (∫ z, vecNorm (Z z) ^ p ∂ν) ≤ C * S) →
    (∀ k ∈ ({0, 1, p} : Set ℝ), Integrable (fun z ↦ vecNorm (R z) ^ p * σ z ^ k) ν ∧
      (∫ z, vecNorm (R z) ^ p * σ z ^ k ∂ν) ≤ C * γ ^ ((p + k) / 2) * S) →
    (∀ v : ℝ, 0 < v → v ≤ 2 * p → Integrable (fun z ↦ vecNorm (X z) ^ p * σ z ^ v) ν ∧
      (∫ z, vecNorm (X z) ^ p * σ z ^ v ∂ν) ≤ C * γ ^ (v / 2) * S) →
    ((∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (_ : pairIndex d n L' L m) y ↦
      vecNorm (obsRemW M hs e' y ω) ^ p) ∂M.P.toMeasure) ≤ ENNReal.ofReal (C * γ ^ p * S)) →
    (∀ i : ι, Integrable (fun ω ↦ vecNorm (X (ω, i)) ^ p) (completedLaw M)) →
    (∫ z, vecNorm (X z) ^ p ∂ν) ≤ S →
    (∀ i : pairIndex d n L' L m,
      M.P.toMeasure {ω | 1 / 8 < matrixFrobeniusNorm (laggedFactor M hs i ω - 1)} ≤
        ENNReal.ofReal (4 * γ ^ p)) →
    Integrable G ν →
    Integrable F ν ∧ |(∫ z, F z ∂ν) - (∫ z, G z ∂ν) - p * (∫ z, Q z ∂ν)| ≤ 248 * C * γ * S := by
  intro Ω ι ν X P K Z R σ F G Q hZ hR hX hWlin hXsec hXmass hTail hG
  let W (z : Ω × ι) := obsRemW M hs e' z.2.2 z.1
  let B : Set (Ω × ι) := {z | 1 / 8 < matrixFrobeniusNorm (P z - 1)}
  let : Fintype ι := @Fintype.ofFinite ι (finite_pairCellSigma d n L' L m)
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have hP₀ (i : pairIndex d n L' L m) : AEMeasurable (laggedFactor M hs i) M.P.toMeasure :=
    recurrence_aemeasurable_sigmaIoc (AnomalousScaling.Block.block_factors_indep_past M hs i).2.1
  have hT₀ (i : pairIndex d n L' L m) : AEMeasurable (blockFresh M hs i) M.P.toMeasure :=
    recurrence_aemeasurable_sigmaIoc (AnomalousScaling.Block.block_factors_indep_past M hs i).1
  have hX₀ (i : ι) : AEMeasurable (fun ω ↦ X (ω, i)) M.P.toMeasure :=
    recurrence_aemeasurable_transposeMul (recurrence_measurable_grandCell M hs i.2).aemeasurable
      (aemeasurable_const (b := e'))
  have hR₀ (i : ι) : AEMeasurable (fun ω ↦ R (ω, i)) M.P.toMeasure :=
    recurrence_aemeasurable_obsRemV M hs e' i.1 i.2 (hT₀ i.1) (hP₀ i.1)
  have hW₀ (i : ι) : AEMeasurable (fun ω ↦ W (ω, i)) M.P.toMeasure :=
    recurrence_aemeasurable_obsRemW M hs e' i.1 i.2 (hT₀ i.1) (hK i.1)
  have hWp := step_cell_real_moment_of_lintegral M (f := fun z ↦ vecNorm (W z) ^ p)
    (fun i ↦ (Measurable.comp_aemeasurable
      AnomalousScaling.Fresh.Vector.continuous_euclideanVecNorm.measurable (hW₀ i)).pow_const _) (fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
    (show 0 ≤ C * γ ^ p * S by positivity) hWlin
  let : MeasurableSpace Ω := completedSigma M
  have hPm : Measurable P := measurable_from_prod_countable_left fun i ↦ (hP₀ i.1).nullMeasurable
  have hKm : Measurable K := measurable_from_prod_countable_left fun i ↦ (hK i.1).nullMeasurable
  have hXm : Measurable X := measurable_from_prod_countable_left fun i ↦ (hX₀ i).nullMeasurable
  have hRm : Measurable R := measurable_from_prod_countable_left fun i ↦ (hR₀ i).nullMeasurable
  have hWm : Measurable W := measurable_from_prod_countable_left fun i ↦ (hW₀ i).nullMeasurable
  let eu : Vec d → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
  have heu : Measurable eu := (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).measurable
  have hm (A : Ω × ι → Mat d) (hA : Measurable A) :
      Measurable (fun z ↦ eu (matVecMul (matTranspose (A z)) (X z))) := by
    have hc : Continuous (fun q : Mat d × Vec d ↦ matVecMul (matTranspose q.1) q.2) := by
      unfold matVecMul matTranspose
      fun_prop
    exact heu.comp (hc.measurable.comp (hA.prodMk hXm))
  have hσm : Measurable σ := ShellField.continuous_matrixOperatorNorm.measurable.comp hKm
  let τ (z : Ω × ι) : ℝ≥0 := ⟨σ z, matrixOperatorNorm_nonneg _⟩
  have hτ : Measurable τ := hσm.subtype_mk
  have hB : MeasurableSet B := by
    have he : B = ⋃ i : ι, {ω | (ω, i) ∈ B} ×ˢ ({i} : Set ι) := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hz ↦ ⟨z.2, (Prod.eta z).symm ▸ hz, rfl⟩,
        fun ⟨i, hi, he⟩ ↦ by simpa only [← he, Prod.eta] using hi⟩
    rw [he]
    exact MeasurableSet.iUnion fun i ↦
      (step_lagged_restricted_grand_moment M hs e' p i.1 i.2).1.prod (measurableSet_singleton i)
  have hXint : Integrable (fun z ↦ vecNorm (X z) ^ p) ν := by
    have hXmP := (AnomalousScaling.Fresh.Vector.continuous_euclideanVecNorm.measurable.comp hXm).pow_const p
    have hpos (z : Ω × ι) : 0 ≤ vecNorm (X z) ^ p := Real.rpow_nonneg (vecNorm_nonneg _) _
    refine ⟨hXmP.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hpos)).2 ?_⟩
    rw [← recurrence_lintegral_pairCellAvg (fun i ↦
      (hXmP.comp measurable_prodMk_right).aemeasurable) hpos]
    exact (lintegral_mono fun _ ↦ Real.ofReal_le_enorm _).trans_lt
      (recurrence_integrable_pairCellAvg (fun i y ↦ hXsec ⟨i, y⟩)).hasFiniteIntegral
  have hQ : Integrable Q ν := by
    have hv := (hX 1 one_pos (by linarith)).1
    simp only [Real.rpow_one] at hv
    exact step_cutoff_pairing_integrable hp hp₂ hXm hPm hKm hv
  have hpγ : 0 ≤ γ ^ p := Real.rpow_nonneg hγ.le _
  have hRest := step_restrict_pair_mass (μ := completedLaw M) hB hXint hXsec (D := 4 * γ ^ p)
    (fun iy ↦ by
      have hh := (step_lagged_restricted_grand_moment M hs e' p iy.1 iy.2).2
      change (∫ ω in {ω | 1 / 8 < matrixFrobeniusNorm (laggedFactor M hs iy.1 ω - 1)},
        vecNorm (obsGrand M hs e' iy.2 ω) ^ p ∂completedLaw M) ≤ _
      rw [hh]
      have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hTail iy.1)
      rw [ENNReal.toReal_ofReal (by positivity)] at ht
      exact mul_le_mul_of_nonneg_right ht (integral_nonneg fun _ ↦
        Real.rpow_nonneg (vecNorm_nonneg _) _))
  have hEB : IntegrableOn (fun z ↦ vecNorm (X z) ^ p) B ν ∧
      (∫ z in B, vecNorm (X z) ^ p ∂ν) ≤ C * γ ^ p * S :=
    ⟨hRest.1, hRest.2.trans (calc
      _ ≤ (4 * γ ^ p) * S := mul_le_mul_of_nonneg_left hXmass (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hpγ) hS)⟩
  have hnear (z : Ω × ι) (hz : z ∉ B) :
      slopeCutoff (P z) = 1 ∧ ‖eu (X z)‖ / 2 ≤ ‖eu (Z z)‖ :=
    step_cutoff_plateau (P z) (X z) (le_of_not_gt hz)
  have hs_le (z : Ω × ι) :
      ‖eu (matVecMul (matTranspose (K z)) (X z))‖ ≤ ‖eu (X z)‖ * (τ z : ℝ) := by
    have h := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (matTranspose (K z)) (X z)
    rw [matrixOperatorNorm_matTranspose, mul_comm] at h
    exact h
  have hT := step_taylor_integral_of_relative_bounds (μ := ν) (η := fun z ↦ eu (X z))
    (z := fun z ↦ eu (Z z)) (r := fun z ↦ eu (R z)) (s := fun z ↦ eu (matVecMul (matTranspose (K z)) (X z)))
    (w := fun z ↦ eu (W z)) (σ := τ) hp hp₂ hγ hγ₁ (by linarith only [hC]) hS (heu.comp hXm)
    (hm P hPm) (heu.comp hRm) (hm K hKm) (heu.comp hWm) hτ (step_measurable_cutoff.comp hPm)
    hB (fun z ↦ (slopeCutoff_bounds (P z)).1.1) (fun z ↦ (slopeCutoff_bounds (P z)).1.2)
    hnear hs_le hZ hR hX hWp hEB
  apply step_integral_parent_error hG hQ
  have hEq (z : Ω × ι) :
      ‖eu (Z z) + eu (R z) + eu (matVecMul (matTranspose (K z)) (X z)) + eu (W z)‖ ^ p -
      ‖eu (Z z) + eu (R z)‖ ^ p -
        p * slopeCutoff (P z) *
          inner ℝ (recurrenceVectorPower p (eu (Z z))) (eu (matVecMul (matTranspose (K z)) (X z))) =
      F z - G z - p * Q z := by
    obtain ⟨h₁, h₂⟩ := step_cell_vector_expansion M hs e' z.2.1 z.2.2 z.1
    have hF : ‖eu (Z z) + eu (R z) + eu (matVecMul (matTranspose (K z)) (X z)) + eu (W z)‖ ^ p =
        F z := by
      change vecNorm (Z z + R z + matVecMul (matTranspose (K z)) (X z) + W z) ^ p = F z
      exact congrArg (fun x ↦ vecNorm x ^ p) (by exact (congrArg (fun x ↦ x + _ + _) h₁).trans h₂)
    have hG' : ‖eu (Z z) + eu (R z)‖ ^ p = G z := congrArg (fun x ↦ vecNorm x ^ p) h₁
    have hQ' := step_cutoffSlopeTest_pair p (X z) (P z) (K z)
    rw [hF, hG', mul_assoc]
    exact congrArg (fun q ↦ F z - G z - p * q) hQ'.symm
  simpa only [Function.comp_apply, hEq] using hT

end AnomalousScaling.Step
