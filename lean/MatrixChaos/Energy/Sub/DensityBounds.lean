module

public import MatrixChaos.Energy.Sub.Moment
public import Mathlib.MeasureTheory.Measure.Prod
import MatrixChaos.Common.Radon.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-! Entrywise moment bounds for the energy field and its increments. -/

public section

open MeasureTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- At each time, every entry is jointly measurable in the outcome and spatial location. -/
theorem measurable_energyDensity_apply (hE : IsJointVersion hX β E)
    (t : ℝ≥0) (i j : Fin d) :
    Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) => energyDensity σS2 σΩ2 β E t p.1 p.2 i j := by
  have hm (i j : Fin d) : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) => E t p.1 p.2 i j :=
    (hE.1 t).eval.eval
  simp only [energyDensity, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply]
  exact Measurable.const_mul (Finset.measurable_fun_sum _ fun k _ => (hm k i).mul (hm k j)) _

omit [MeasurableSpace Ω] in
private theorem abs_energyDensity_rpow_le_trace (t : ℝ≥0)
    (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) {q : ℝ} (hq : 1 ≤ q) :
    |energyDensity σS2 σΩ2 β E t ω x i j| ^ q ≤
      (d : ℝ) ^ (q - 1) * ∑ k, (energyDensity σS2 σΩ2 β E t ω x k k) ^ q := by
  let M := energyDensity σS2 σΩ2 β E t ω x
  have hM : M.PosSemidef := by
    exact (posSemidef_conjTranspose_mul_self (E t ω x)).smul (Real.exp_nonneg _)
  have hlo := Real.rpow_le_rpow (abs_nonneg _) (posSemidef_abs_apply_le_trace hM i j)
    (zero_le_one.trans hq)
  refine hlo.trans ?_
  simpa only [Matrix.trace, Matrix.diag, Finset.card_univ, Fintype.card_fin] using
    Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ) (f := fun k => M k k) hq
      (fun _ _ => hM.diag_nonneg)

/-- The absolute moment of each entry is controlled by the unit-direction moment and the dimension. -/
theorem integral_abs_energyDensity_rpow_le (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk1 : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun ω => |energyDensity σS2 σΩ2 β E t ω x i j| ^ q) P ∧
      (∫ ω, |energyDensity σS2 σΩ2 β E t ω x i j| ^ q ∂P) ≤
        (d : ℝ) ^ q * Real.exp (energyExponent d σS2 β * q * (q - 1) / 2 * t) := by
  classical
  have hdiag (k : Fin d) := integral_energyDensity_quad_rpow hd hS hΩ hne hk hk1 hX hE t x
    (e := Pi.single k 1) (by simp) q
  simp only [single_dotProduct, mulVec_single, op_smul_eq_smul, one_smul, col_apply, one_mul] at hdiag
  have hint := (integrable_finsetSum Finset.univ fun k _ => (hdiag k).1).const_mul
    ((d : ℝ) ^ (q - 1))
  have hm := (measurable_energyDensity_apply hE t i j).comp
    (measurable_id.prodMk (measurable_const (a := x)))
  have hp := (Real.continuous_rpow_const (zero_le_one.trans hq)).comp continuous_abs
  have hb : ∀ ω, |energyDensity σS2 σΩ2 β E t ω x i j| ^ q ≤
      (d : ℝ) ^ (q - 1) * ∑ k, (energyDensity σS2 σΩ2 β E t ω x k k) ^ q :=
    fun ω => abs_energyDensity_rpow_le_trace t ω x i j hq
  have hf : Integrable (fun ω => |energyDensity σS2 σΩ2 β E t ω x i j| ^ q) P := by
    refine hint.mono' (hp.measurable.comp hm).aestronglyMeasurable (.of_forall fun ω => ?_)
    change ‖|energyDensity σS2 σΩ2 β E t ω x i j| ^ q‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hb ω
  refine ⟨hf, (integral_mono hf hint hb).trans_eq ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ => (hdiag k).1]
  simp only [(hdiag _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, show (d : ℝ) ^ (q - 1) * (d : ℝ) = (d : ℝ) ^ q by
    conv_lhs => arg 2; rw [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add (by exact_mod_cast (show 0 < d by omega)), sub_add_cancel]]


/-- A bounded spatial weight preserves the energy moment bound on a finite spatial measure. -/
theorem memLp_weighted_energyDensity (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk1 : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) (t : ℝ≥0)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f) (hfb : ∀ x, |f x| ≤ 1)
    (i j : Fin d) {q : ℝ} (hq : 1 ≤ q) :
    MemLp (fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      f p.2 * energyDensity σS2 σΩ2 β E t p.1 p.2 i j) (ENNReal.ofReal q) (P.prod μ) := by
  let G (p : Ω × EuclideanSpace ℝ (Fin d)) := f p.2 * energyDensity σS2 σΩ2 β E t p.1 p.2 i j
  let C := (d : ℝ) ^ q * Real.exp (energyExponent d σS2 β * q * (q - 1) / 2 * t)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hm : Measurable G := (hfm.comp measurable_snd).mul (measurable_energyDensity_apply hE t i j)
  have hQm : Measurable (fun p => |G p| ^ q) :=
    ((Real.continuous_rpow_const hq0.le).comp continuous_abs).measurable.comp hm
  refine (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (by simp [hq0] : ENNReal.ofReal q ≠ 0) ENNReal.ofReal_ne_top).1 ?_
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le]
  refine (integrable_prod_iff' hQm.aestronglyMeasurable).2 ⟨.of_forall fun x => ?_, ?_⟩
  · have h := (integral_abs_energyDensity_rpow_le hd hS hΩ hne hk hk1 hE t x i j hq).1
    have hg : (fun ω => |G (ω, x)| ^ q) = fun ω =>
        |f x| ^ q * |energyDensity σS2 σΩ2 β E t ω x i j| ^ q := by
      funext ω
      dsimp only [G]
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [hg]
    exact h.const_mul _
  · refine (integrable_const C).mono'
      (hQm.norm.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable ?_
    exact .of_forall fun x => by
      have h := (integral_abs_energyDensity_rpow_le hd hS hΩ hne hk hk1 hE t x i j hq).2
      have hG : ∀ ω, ‖|G (ω, x)| ^ q‖ ≤ |energyDensity σS2 σΩ2 β E t ω x i j| ^ q := by
        intro ω
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        dsimp only [G]
        rw [abs_mul]
        exact Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (mul_le_of_le_one_left (abs_nonneg _) (hfb x)) hq0.le
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
        (integral_abs_energyDensity_rpow_le hd hS hΩ hne hk hk1 hE t x i j hq).1
        (.of_forall hG)) h

end MatrixChaos.Energy
