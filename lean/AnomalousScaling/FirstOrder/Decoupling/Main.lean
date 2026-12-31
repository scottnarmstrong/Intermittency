module

public import AnomalousScaling.Interfaces.Section3
import AnomalousScaling.FirstOrder.Decoupling.Indep
import AnomalousScaling.Proof.Recurrence.Cells

/-!
# Decoupling of the coarse slope, from the generalized statement

AZ Theorem `t.decoupling` (`sections/03-renormalization.tex:316-326`, proof
`sections/13-first-order.tex:527-547`). The statement with one test map per cell follows from the
generalized one (`coarse_slope_decoupling_indep_of_if`, or `coarse_slope_decoupling_indep`): take
`Ω' = PUnit` and, for a pair, the average of the maps of its cells, which has the averaged weight.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

/-- `⟨c • ∑ X_y, B⟩ = c ∑ ⟨X_y, B⟩`. -/
theorem dec_matInner_smul_sum {d : ℕ} {ι : Type*} (s : Finset ι) (c : ℝ) (X : ι → Mat d)
    (B : Mat d) : matInner (c • ∑ y ∈ s, X y) B = c * ∑ y ∈ s, matInner (X y) B := by
  simp only [matInner, matTranspose, Matrix.transpose_smul, Matrix.transpose_sum,
    Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]

/-- The average of maps with the cell weights `E (s + η_y)` has the averaged weight. -/
theorem dec_avg_le {d : ℕ} {ι : Type*} [Fintype ι] {E s : ℝ} (hE : 0 ≤ E) (hs : 0 ≤ s)
    (η : ι → ℝ) (X : ι → Mat d) (h : ∀ y, Book.Ch02.matrixOperatorNorm (X y) ≤ E * (s + η y)) :
    Book.Ch02.matrixOperatorNorm ((Fintype.card ι : ℝ)⁻¹ • ∑ y, X y) ≤
      E * (s + (∑ y, η y) / Fintype.card ι) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have h1 : Book.Ch02.matrixOperatorNorm (N⁻¹ • ∑ y, X y) ≤ N⁻¹ * ∑ y, E * (s + η y) := by
    unfold Book.Ch02.matrixOperatorNorm
    rw [map_smul, map_sum, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN)]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ h y))
      (inv_nonneg.2 hN)
  refine h1.trans ?_
  have hNN : N⁻¹ * N ≤ 1 := by
    rcases eq_or_ne N 0 with h0 | h0
    · simp [h0]
    · rw [inv_mul_cancel₀ h0]
  calc N⁻¹ * ∑ y, E * (s + η y) = E * ((N⁻¹ * N) * s + (∑ y, η y) / N) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        ring
    _ ≤ E * (s + (∑ y, η y) / N) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_of_le_one_left hs hNN) _) hE

/-- **AZ Theorem `t.decoupling` from its generalization**: `Ω' = PUnit` with the Dirac measure,
and the map of a pair is the average of the maps of its cells. -/
theorem coarse_slope_decoupling_of_indep_stmt
    (h : AnomalousScaling.Interfaces.coarseSlopeDecouplingIndepStmt) :
    AnomalousScaling.Interfaces.coarseSlopeDecouplingStmt := by
  intro d hd cstar hcstar κ hκ
  obtain ⟨J₁, H⟩ := h d hd cstar hcstar κ hκ
  refine ⟨J₁, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, hc₀1, H⟩ := H J j J₀ hJ hj hJ₀
  refine ⟨C, c₀, hC, hc₀, hc₀1, fun c hc hcc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hγ₀', H⟩ := H c hc hcc
  refine ⟨γ₀, hγ₀, hγ₀', ?_⟩
  intro γ p hγp M hM hRot n e e' he he' r b hb hmono m L L' hm hL hL' hs Φ hΦm hΦb
  classical
  have hp0 : 0 ≤ p := zero_le_two.trans hγp.2.2.1
  set μ := M.P.toMeasure
  let (i : pairIndex d n L' L m) : Fintype (pairCells d n L' i.1) :=
    @Fintype.ofFinite _ (AnomalousScaling.Proof.finite_pairCells i.1)
  set s : ℝ := (structureFunction M n e e' p L').toReal
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  set η : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → (ℤ → ShellField d) → ℝ :=
    fun _ y ω ↦ Book.Ch02.vecNorm (obsGrand M hs e' y ω) ^ p
  -- the map of a pair: the average of the maps of its cells
  set Ψ : pairIndex d n L' L m → (ℤ → ShellField d) × PUnit → Mat d → Mat d :=
    fun i z A ↦ (Fintype.card (pairCells d n L' i.1) : ℝ)⁻¹ • ∑ y, Φ i y z.1 A with hΨ
  have hΨm : ∀ i A, Measurable[(sigmaLE M L' (cube (latticePt n i.1.2) L')).prod
      (inferInstance : MeasurableSpace PUnit)] fun z ↦ Ψ i z A := by
    intro i A
    let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L' (cube (latticePt n i.1.2) L')
    have h : ∀ y a b, Measurable fun ω ↦ Φ i y ω A a b := fun y a b ↦
      (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (hΦm i y A))
    refine measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ ?_
    simp only [hΨ, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact ((Finset.measurable_sum _ fun y _ ↦ h y a b).const_mul _).comp measurable_fst
  have hcard : ∀ i : pairIndex d n L' L m,
      (Nat.card (pairCells d n L' i.1) : ℝ) = Fintype.card (pairCells d n L' i.1) := fun i ↦ by
    rw [Nat.card_eq_fintype_card]
  have hΨb : ∀ i, ∀ᵐ z ∂μ.prod (Measure.dirac PUnit.unit), ∀ A A' : Mat d,
      Book.Ch02.matrixOperatorNorm (Ψ i z A) ≤
        Real.exp ((p - 1) * Book.Ch02.matrixOperatorNorm (A - 1)) *
          (s + cellAvg (pairCells d n L' i.1) fun y ↦ η i y z.1) ∧
      Book.Ch02.matrixOperatorNorm (Ψ i z A - Ψ i z A') ≤
        p * Real.exp ((p - 2) * (Book.Ch02.matrixOperatorNorm (A - 1) +
            Book.Ch02.matrixOperatorNorm (A - A'))) * Book.Ch02.matrixOperatorNorm (A - A') *
          (s + cellAvg (pairCells d n L' i.1) fun y ↦ η i y z.1) := by
    intro i
    have h := ae_all_iff.2 (hΦb i)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with z hz A A'
    have havg : (cellAvg (pairCells d n L' i.1) fun y ↦ η i y z.1) =
        (∑ y, η i y z.1) / Fintype.card (pairCells d n L' i.1) := by
      rw [cellAvg, finsum_eq_sum_of_fintype, hcard]
    rw [havg]
    refine ⟨dec_avg_le (Real.exp_nonneg _) hs0 _ _ fun y ↦ (hz y A A').1, ?_⟩
    have e : Ψ i z A - Ψ i z A' = (Fintype.card (pairCells d n L' i.1) : ℝ)⁻¹ •
        ∑ y, (Φ i y z.1 A - Φ i y z.1 A') := by
      rw [hΨ, Finset.sum_sub_distrib, smul_sub]
    rw [e]
    exact dec_avg_le (mul_nonneg (mul_nonneg hp0 (Real.exp_nonneg _))
      (Book.Ch02.matrixOperatorNorm_nonneg _)) hs0 _ _ fun y ↦ (hz y A A').2
  obtain ⟨hint, hbd⟩ := H γ p hγp M hM hRot n e e' he he' r b hb hmono m L L' hm hL hL' hs PUnit
    (Measure.dirac PUnit.unit) Ψ hΨm hΨb
  -- the two integrands agree
  set F : (ℤ → ShellField d) × PUnit → ℝ := fun z ↦ (∑ᶠ i, matInner (Ψ i z
      (laggedFactor M hs i z.1)) (coarseSlope M hs i z.1 - ∫ ω, coarseSlope M hs i ω ∂μ)) /
        Nat.card (pairIndex d n L' L m) with hF
  have hFeq : (fun ω ↦ pairCellAvg fun i y ↦ matInner (Φ i y ω (laggedFactor M hs i ω))
      (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂μ)) =
        fun ω ↦ F (ω, PUnit.unit) := by
    funext ω
    rw [AnomalousScaling.Proof.pairCellAvg_eq_pairAvg, hF]
    congr 2
    funext i
    rw [hΨ, dec_matInner_smul_sum, cellAvg, finsum_eq_sum_of_fintype, hcard, div_eq_inv_mul]
  have hg : Measurable fun ω : ℤ → ShellField d ↦ (ω, PUnit.unit) :=
    measurable_id.prodMk measurable_const
  rw [Measure.prod_dirac] at hint hbd
  rw [hFeq]
  refine ⟨(integrable_map_measure hint.aestronglyMeasurable hg.aemeasurable).1 hint, ?_⟩
  rwa [integral_map hg.aemeasurable hint.aestronglyMeasurable] at hbd

end AnomalousScaling.FirstOrder
