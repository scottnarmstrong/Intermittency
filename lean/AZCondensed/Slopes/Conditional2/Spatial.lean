module

public import AZCondensed.Frozen.Defs.cube
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Measure.WithDensity
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Model.Basic.Domains
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Normalized spatial averages used for shell moments -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ}

/-- A density relative to uniform spatial sampling on a cube. -/
@[expose] noncomputable def weightedCubeMeasure (z : Vec d) (c : ℤ)
    (w : Vec d → ℝ) : Measure (cube z c) :=
  ((volume (cube z c))⁻¹ • Measure.comap Subtype.val volume).withDensity
    (fun x ↦ (Real.toNNReal (w x.1) : ℝ≥0∞))

theorem integral_weightedCubeMeasure (z : Vec d) (c : ℤ)
    {w : Vec d → ℝ} (hm : Measurable w) (h₀ : ∀ x ∈ cube z c, 0 ≤ w x)
    {F : cube z c → ℝ} {f : Vec d → ℝ}
    (hf : ∀ᵐ x ∂volume.restrict (cube z c), ∀ hx : x ∈ cube z c, F ⟨x, hx⟩ = f x) :
    (∫ x, F x ∂weightedCubeMeasure z c w) =
      volumeAverage (cube z c) (fun x ↦ w x * f x) := by
  let V := cube z c
  have hV : MeasurableSet V := (Model.cube_isDomain z c).1.measurableSet
  have he : (fun x : V ↦ (Real.toNNReal (w x.1) : ℝ) * F x) =ᵐ[Measure.comap Subtype.val volume]
      fun x : V ↦ w x.1 * f x.1 := by
    filter_upwards [(ae_restrict_iff_subtype hV).mp hf] with x hx
    rw [Real.coe_toNNReal _ (h₀ x.1 x.2), hx x.2]
  have hm' : Measurable (fun x : V ↦ Real.toNNReal (w x.1)) :=
    continuous_real_toNNReal.measurable.comp (hm.comp measurable_subtype_coe)
  unfold weightedCubeMeasure
  rw [integral_withDensity_eq_integral_smul hm' F, integral_smul_measure, ENNReal.toReal_inv]
  change (volume V).toReal⁻¹ * (∫ x : V, (Real.toNNReal (w x.1) : ℝ) * F x
    ∂Measure.comap Subtype.val volume) = _
  rw [integral_congr_ae he]
  exact congrArg ((volume V).toReal⁻¹ * ·) (integral_subtype_comap hV (fun x ↦ w x * f x))

theorem weightedCubeMeasure_isProbabilityMeasure (z : Vec d) (c : ℤ)
    {w : Vec d → ℝ} (hm : Measurable w) (h₀ : ∀ x ∈ cube z c, 0 ≤ w x)
    (h₁ : volumeAverage (cube z c) w = 1) :
    IsProbabilityMeasure (weightedCubeMeasure z c w) := by
  have he := integral_weightedCubeMeasure z c hm h₀
    (F := fun _ ↦ 1) (f := fun _ ↦ 1) (Filter.Eventually.of_forall fun _ _ ↦ rfl)
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at he
  simp only [mul_one, h₁] at he
  constructor
  have hn : weightedCubeMeasure z c w Set.univ ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.toReal_top] at he
    norm_num at he
  rw [← ENNReal.ofReal_toReal hn, he, ENNReal.ofReal_one]

theorem cubeVolumeMeasure_isProbabilityMeasure (z : Vec d) (c : ℤ) :
    IsProbabilityMeasure (weightedCubeMeasure z c (fun _ ↦ 1)) := by
  refine weightedCubeMeasure_isProbabilityMeasure z c measurable_const (fun _ _ ↦ zero_le_one) ?_
  rw [volumeAverage, integral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply_univ, inv_mul_cancel₀]
  rw [Prelim.volume_cube_toReal]
  positivity

theorem eLpNorm_matrixOperatorNorm_le_of_entry {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {F : Ω → Mat d} (hF : Measurable F) {B : ℝ} 
    (h : ∀ i j, eLpNorm (fun ω ↦ F ω i j) p μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω ↦ matrixOperatorNorm (F ω)) p μ ≤ ENNReal.ofReal ((d : ℝ) ^ 2 * B) := by
  let Y (i j : Fin d) (ω : Ω) := |F ω i j|
  have hm (i j : Fin d) : Measurable (fun ω ↦ F ω i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hF)
  have hY (i j : Fin d) : eLpNorm (Y i j) p μ ≤ ENNReal.ofReal B := by
    simpa only [Y, ← Real.norm_eq_abs, eLpNorm_norm _ (hm i j).aestronglyMeasurable] using h i j
  have hFM := (Algsuperdiff.Frozen.Assumptions.ShellField.continuous_matrixOperatorNorm.measurable.comp
    hF).aestronglyMeasurable (μ := μ)
  calc
    _ ≤ eLpNorm (∑ i : Fin d, ∑ j : Fin d, Y i j) p μ := by
      apply eLpNorm_mono_real hFM
      intro ω
      simp only [Finset.sum_apply, Y, Function.comp_apply, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
      exact (matrixOperatorNorm_le_matrixFrobeniusNorm _).trans (matrixFrobeniusNorm_le_sum_abs_entries _)
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, eLpNorm (Y i j) p μ :=
      (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun _ _ ↦ eLpNorm_sum_le hp)
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ENNReal.ofReal B :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hY i j
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
      congr 1
      ring

end AZCondensed.Slopes
