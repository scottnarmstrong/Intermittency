module

public import MatrixChaos.Frozen.Defs.euclidNorm
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! # The increment of a length along an independent matrix (Proposition 2.8(i))

If `X` is independent of `𝒢`, `Y` is `𝒢`-measurable and nonzero, and `X` has the law of a matrix
`L` with `log |L u|` of law `ν` for every unit vector `u`, then `log (|X Y| / |Y|)` is independent
of `𝒢` and has the law `ν`. This is the argument of `sections/06-pf-brownian.tex:35` with the frame
`U := Y / |Y|`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Cascade1

variable {d : ℕ} {Ω : Type*}

/-- Proposition 2.8(i) for any random matrix `L` such that `log |L u|` has the law `ν` for each
unit vector `u`: if `X` has the law of `L` and is independent of `𝒢`, and `Y ≠ 0` is
`𝒢`-measurable, then `log (|X Y| / |Y|)` is independent of `𝒢` and has the law `ν`. -/
theorem indep_log_norm {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ) {X : Ω → Matrix (Fin d) (Fin d) ℝ}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {L : Ω₀ → Matrix (Fin d) (Fin d) ℝ}
    (hXL : IdentDistrib X L P P₀) (hXi : Indep (MeasurableSpace.comap X inferInstance) 𝒢 P)
    {Y : Ω → Fin d → ℝ} (hYm : Measurable[𝒢] Y) (hY0 : ∀ᵐ ω ∂P, Y ω ≠ 0) {ν : Measure ℝ}
    (hν : ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 →
      HasLaw (fun ω => Real.log (euclidNorm (L ω *ᵥ u))) ν P₀) :
    Indep (MeasurableSpace.comap
        (fun ω => Real.log (euclidNorm (X ω *ᵥ Y ω) / euclidNorm (Y ω))) inferInstance) 𝒢 P ∧
      HasLaw (fun ω => Real.log (euclidNorm (X ω *ᵥ Y ω) / euclidNorm (Y ω))) ν P := by
  have hX : AEMeasurable X P := hXL.aemeasurable_fst
  -- the frame `U = Y / |Y|` and the function `f x u = log |x u|`
  set U : Ω → Fin d → ℝ := fun ω => (euclidNorm (Y ω))⁻¹ • Y ω with hU
  set f : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) → ℝ :=
    fun z => Real.log (euclidNorm (z.1 *ᵥ z.2)) with hf
  have hnorm : Measurable (euclidNorm : (Fin d → ℝ) → ℝ) := by
    unfold euclidNorm dotProduct
    fun_prop
  have hfm : Measurable f := by
    have hmul : Measurable fun z : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) => z.1 *ᵥ z.2 := by
      refine Measurable.of_eval fun i => ?_
      change Measurable fun z : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) => ∑ j, z.1 i j * z.2 j
      exact Finset.measurable_sum _ fun j _ =>
        (measurable_fst.eval_matrix (i := i) (j := j)).mul measurable_snd.eval
    exact Real.measurable_log.comp (hnorm.comp hmul)
  have hUg : Measurable[𝒢] U := ((hnorm.comp hYm).inv).smul hYm
  have hUm : Measurable U := hUg.mono h𝒢 le_rfl
  have hZ : (fun ω => Real.log (euclidNorm (X ω *ᵥ Y ω) / euclidNorm (Y ω))) =
      fun ω => f (X ω, U ω) := by
    funext ω
    have h : euclidNorm (X ω *ᵥ U ω) = euclidNorm (X ω *ᵥ Y ω) / euclidNorm (Y ω) := by
      have hn : 0 ≤ euclidNorm (Y ω) := Real.sqrt_nonneg _
      simp only [hU, mulVec_smul]
      rw [euclidNorm, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
        Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (inv_nonneg.2 hn),
        div_eq_inv_mul, euclidNorm.eq_def (X ω *ᵥ Y ω)]
    simp only [hf, h]
  have hunit : ∀ᵐ ω ∂P, U ω ⬝ᵥ U ω = 1 := by
    filter_upwards [hY0] with ω hω
    have h0 : 0 ≤ Y ω ⬝ᵥ Y ω := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hne : Y ω ⬝ᵥ Y ω ≠ 0 := fun h => hω (dotProduct_self_eq_zero.1 h)
    simp only [hU, smul_dotProduct, dotProduct_smul, smul_eq_mul, euclidNorm]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt h0, inv_mul_cancel₀ hne]
  have hZm : AEMeasurable (fun ω => f (X ω, U ω)) P :=
    hfm.comp_aemeasurable (hX.prodMk hUm.aemeasurable)
  -- on each `A ∈ 𝒢` the pair `(X, U)` has a product law
  have key : ∀ A, MeasurableSet[𝒢] A → ∀ B : Set ℝ, MeasurableSet B →
      P ((fun ω => f (X ω, U ω)) ⁻¹' B ∩ A) = ν B * P A := by
    intro A hA B hB
    have hpair : AEMeasurable (fun ω => (X ω, U ω)) (P.restrict A) :=
      (hX.prodMk hUm.aemeasurable).restrict
    have hprod : (P.map X).prod ((P.restrict A).map U) =
        (P.restrict A).map fun ω => (X ω, U ω) := by
      refine Measure.prod_eq fun S T hS hT => ?_
      rw [Measure.map_apply_of_aemeasurable hpair (hS.prod hT),
        Measure.map_apply_of_aemeasurable hX hS, Measure.map_apply hUm hT,
        Measure.restrict_apply' (h𝒢 _ hA), Measure.restrict_apply' (h𝒢 _ hA),
        Set.mk_preimage_prod, Set.inter_assoc]
      exact (Indep_iff _ _ _).1 hXi _ _ ⟨S, hS, rfl⟩ ((hUg hT).inter hA)
    have hae : ∀ᵐ u ∂(P.restrict A).map U, (P.map X) ((fun x => (x, u)) ⁻¹' (f ⁻¹' B)) = ν B := by
      have hset : MeasurableSet {u : Fin d → ℝ |
          (P.map X) ((fun x => (x, u)) ⁻¹' (f ⁻¹' B)) = ν B} :=
        measurableSet_eq_fun (measurable_measure_prodMk_right (hfm hB)) measurable_const
      refine (ae_map_iff hUm.aemeasurable hset).2 (ae_restrict_of_ae ?_)
      filter_upwards [hunit] with ω hω
      have hg : Measurable fun x => f (x, U ω) := hfm.comp measurable_prodMk_right
      have hlaw := (hν _ hω).map_eq
      change P₀.map ((fun x => f (x, U ω)) ∘ L) = ν at hlaw
      rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hXL.aemeasurable_snd,
        ← hXL.map_eq] at hlaw
      rw [← hlaw, Measure.map_apply hg hB]
      rfl
    calc P ((fun ω => f (X ω, U ω)) ⁻¹' B ∩ A)
        = (P.restrict A).map (fun ω => (X ω, U ω)) (f ⁻¹' B) := by
          rw [Measure.map_apply_of_aemeasurable hpair (hfm hB),
            Measure.restrict_apply' (h𝒢 _ hA)]
          rfl
      _ = ν B * P A := by
          rw [← hprod, Measure.prod_apply_symm (hfm hB), lintegral_congr_ae hae, lintegral_const,
            Measure.map_apply hUm MeasurableSet.univ, Set.preimage_univ,
            Measure.restrict_apply_univ]
  have hlaw (B : Set ℝ) (hB : MeasurableSet B) :
      P ((fun ω => f (X ω, U ω)) ⁻¹' B) = ν B := by
    simpa only [Set.inter_univ, measure_univ, mul_one] using key _ MeasurableSet.univ B hB
  rw [hZ]
  refine ⟨(Indep_iff _ _ _).2 ?_, hZm, Measure.ext fun B hB => ?_⟩
  · rintro _ A ⟨B, hB, rfl⟩ hA
    rw [key A hA B hB, hlaw B hB]
  · rw [Measure.map_apply_of_aemeasurable hZm hB, hlaw B hB]

end MatrixChaos.Cascade1
