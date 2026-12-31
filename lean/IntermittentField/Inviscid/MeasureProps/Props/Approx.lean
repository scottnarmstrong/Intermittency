module

public import IntermittentField.Inviscid.MeasureProps.Props.Basic
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Inviscid.Measure.Trace
public import IntermittentField.Inviscid.MeasureExists.Basic
import IntermittentField.Inviscid.Measure.Assembly.Polar
import IntermittentField.Inviscid.Uniqueness.IntegralMeasurable
import IntermittentField.Inviscid.Uniqueness.Viscous
import IntermittentField.Inviscid.Limit.Dict
import Mathlib.Analysis.Matrix.Order

/-!
# The viscous energy matrices `A^ν(g)` against an energy measure

`ivmeasC_A M ν ω g = (ν/σ̄_0(ν)) ∫_D g JᵗJ` is the matrix of (e.A.measure); for `g ≥ 0` it is positive
semidefinite (`ivprop_A_posSemidef`) and for `0 ≤ g ≤ 1_U` its trace is at most `τ^ν(U)`
(`ivprop_trace_le`). `ivprop_conv` is the defining convergence in terms of `ivprop_S`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- `ω ↦ ∫ g dμ_ω` is measurable for an energy measure. -/
theorem ivprop_measurable_Z (M : ABKModel d) {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : IsEnergyMeasure M 0 μ) {g : Vec d → ℝ} (hg : Continuous g) :
    Measurable fun ω ↦ ∫ᵛ x, g x ∂•μ ω := by
  have hK : IsCompact (closure (cube (0 : Vec d) 0)) := (cube_isDomain 0 0).2.1.isCompact_closure
  exact @ivuniq_measurable_integral (Vec d) _ _ _ (Mat d) _ _ _ _
    (inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ)))
    (inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))) _ _ _ hK _ hμ.2.1 hμ.1 _ hg

/-- The defining convergence (e.A.measure) in terms of the entrywise size. -/
theorem ivprop_conv (M : ABKModel d) {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : IsEnergyMeasure M 0 μ) {g : Vec d → ℝ} (hg : Continuous g) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω,
      ENNReal.ofReal (ivprop_S (ivmeasC_A M ν ω g - ∫ᵛ x, g x ∂•μ ω)) ^ p ∂M.P.toMeasure)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  have h := hμ.2.2 g hg.continuousOn p hp
  have h' := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.rpow_ne_top_of_nonneg hp.le
    ENNReal.ofReal_ne_top) : (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal ((d : ℝ) * d) ^ p ≠ ⊤)
  rw [mul_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ ↦ bot_le) fun ν ↦ ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun ω ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (Book.Ch02.matrixOperatorNorm_nonneg _) hp.le,
    ← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (ivprop_S_le_opNorm _)) hp.le

theorem ivprop_A_symm (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (g : Vec d → ℝ) (a b : Fin d) : ivmeasC_A M ν ω g a b = ivmeasC_A M ν ω g b a := by
  have h (x : Vec d) : ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b =
      ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) b a := by
    rw [← Matrix.transpose_apply (_ * _), Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [ivmeasC_A_apply, h]

/-- `A^ν(g)` is positive semidefinite for `g ≥ 0`. -/
theorem ivprop_A_posSemidef (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    {g : Vec d → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) : (ivmeasC_A M ν ω g).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun x ↦ ?_⟩
  · ext a b
    simp [Matrix.conjTranspose_apply, ivprop_A_symm M ν ω g b a]
  · have := ivmeasB_quad_nonneg M ν ω hg hg0 x
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine this.trans_eq (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
    rw [ivmeasC_A_apply]
    ring

/-- The trace of `A^ν(g)` for `0 ≤ g ≤ 1_U` is at most `τ^ν(U)`. -/
theorem ivprop_trace_le (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    {g : Vec d → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) {U : Set (Vec d)} (hU : MeasurableSet U)
    (hgU : ∀ x, g x ≤ U.indicator (fun _ ↦ (1 : ℝ)) x) :
    ENNReal.ofReal (ivmeasC_A M ν ω g).trace ≤ ivmeasA_tau M ν ω U := by
  have hn (a : Fin d) (y : Vec d) : 0 ≤ g y * ivmeasB_f M ν ω (Pi.single a 1) y :=
    mul_nonneg (hg0 y) (ivmeasB_f_nonneg M ν ω _ y)
  have hA (a : Fin d) : ivmeasC_A M ν ω g a a = ∫ y in cube (0 : Vec d) 0,
      g y * ivmeasB_f M ν ω (Pi.single a 1) y := by
    rw [ivmeasC_A_apply, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [ivmeasB_entry, ivmeasB_f, vecNormSq]
    ring
  have hint (a : Fin d) : IntegrableOn (fun y ↦ g y * ivmeasB_f M ν ω (Pi.single a 1) y)
      (cube (0 : Vec d) 0) := by
    have := ivmeasB_integrable_entry M ν ω a a hg
    rw [← ivmeasA_cube_zero] at this
    refine this.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [ivmeasB_entry, ivmeasB_f, vecNormSq]
    ring
  have h1 (a : Fin d) : ENNReal.ofReal (ivmeasC_A M ν ω g a a) ≤
      ∫⁻ y in cube (0 : Vec d) 0, U.indicator
        (fun y ↦ ENNReal.ofReal (ivmeasB_f M ν ω (Pi.single a 1) y)) y := by
    rw [hA a, ofReal_integral_eq_lintegral_ofReal (hint a) (Filter.Eventually.of_forall (hn a))]
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]
      have := hgU y
      rw [Set.indicator_of_mem hy] at this
      exact ENNReal.ofReal_le_ofReal (by nlinarith [ivmeasB_f_nonneg M ν ω (Pi.single a 1) y])
    · have := hgU y
      rw [Set.indicator_of_notMem hy] at this
      have h0 : g y = 0 := le_antisymm this (hg0 y)
      simp [h0]
  have hmeas (a : Fin d) : AEMeasurable (fun y ↦ ENNReal.ofReal (ivmeasB_f M ν ω (Pi.single a 1) y))
      (volume.restrict (cube (0 : Vec d) 0)) :=
    by rw [ivmeasA_cube_zero]; exact (ivmeasB_integrableOn M ν ω (Pi.single a 1)).aemeasurable.ennreal_ofReal
  unfold Matrix.trace
  simp only [Matrix.diag_apply]
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ (hA a ▸ integral_nonneg fun y ↦ hn a y)]
  refine (Finset.sum_le_sum fun a _ ↦ h1 a).trans ?_
  rw [← lintegral_finsetSum' _ fun a _ ↦ (hmeas a).indicator hU]
  unfold ivmeasA_tau ivmeasA_dens
  refine le_of_eq ?_
  calc _ = ∫⁻ y in cube (0 : Vec d) 0, U.indicator (fun y ↦ ∑ a,
        ENNReal.ofReal (ivmeasB_f M ν ω (Pi.single a 1) y)) y := by
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ U <;> simp [hy]
    _ = _ := by rw [lintegral_indicator hU, Measure.restrict_restrict hU]; rfl

end IntermittentField
