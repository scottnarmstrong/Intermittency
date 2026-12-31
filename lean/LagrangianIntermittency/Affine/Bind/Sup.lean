module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import AnomalousScaling.Prelim.CountGeo.Paths

/-! # The supremum in (e.affine) (`01-statements.tex:571-575`)

For a function `u` continuous on `ℝ^d` the supremum over `x, x'` in a cube of
`|u x - u x' - B·(x-x')|` is finite, and it is a.e. measurable in the sample. -/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Section4.Support
open scoped ENNReal

namespace LagrangianIntermittency.Affine

variable {d : ℕ}

private theorem affBind_continuous_error {u : Vec d → ℝ} (hu : Continuous u) (B : Vec d) :
    Continuous fun p : Vec d × Vec d ↦
      ENNReal.ofReal |u p.1 - u p.2 - vecDot B (p.1 - p.2)| := by
  refine ENNReal.continuous_ofReal.comp (Continuous.abs ?_)
  unfold vecDot
  simp only [Pi.sub_apply]
  fun_prop

theorem affBind_sup_lt_top {u : Vec d → ℝ} (hu : Continuous u) (B y : Vec d) (k : ℤ) :
    (⨆ x ∈ cube y k, ⨆ x' ∈ cube y k,
      ENNReal.ofReal |u x - u x' - vecDot B (x - x')|) < ⊤ := by
  have hsub : cube y k ⊆ Metric.closedBall y ((3 : ℝ) ^ k / 2) := fun x hx ↦ by
    rw [mem_cube_iff_norm_sub_lt] at hx
    exact mem_closedBall_iff_norm.2 hx.le
  have hK := (isCompact_closedBall y ((3 : ℝ) ^ k / 2)).prod
    (isCompact_closedBall y ((3 : ℝ) ^ k / 2))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun p : Vec d × Vec d ↦
    u p.1 - u p.2 - vecDot B (p.1 - p.2)) (by
      unfold vecDot
      simp only [Pi.sub_apply]
      fun_prop)
  refine lt_of_le_of_lt (iSup₂_le fun x hx ↦ iSup₂_le fun x' hx' ↦ ENNReal.ofReal_le_ofReal ?_)
    (ENNReal.ofReal_lt_top (r := C))
  exact (Real.norm_eq_abs _).symm.le.trans (hC (x, x') ⟨hsub hx, hsub hx'⟩)

theorem affBind_aemeasurable_sup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (V : Set (Vec d))
    {u : Ω → Vec d → ℝ} (hu : ∀ ω, Continuous (u ω)) (hum : ∀ x, Measurable fun ω ↦ u ω x)
    {B : Ω → Vec d} (hB : AEMeasurable B μ) :
    AEMeasurable (fun ω ↦ ⨆ x ∈ V, ⨆ x' ∈ V,
      ENNReal.ofReal |u ω x - u ω x' - vecDot (B ω) (x - x')|) μ := by
  obtain ⟨D, hDV, hD, hVD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (V ×ˢ V)).exists_countable_dense_subset
  have e (ω : Ω) : (⨆ x ∈ V, ⨆ x' ∈ V,
        ENNReal.ofReal |u ω x - u ω x' - vecDot (B ω) (x - x')|) =
      ⨆ p ∈ D, ENNReal.ofReal |u ω p.1 - u ω p.2 - vecDot (B ω) (p.1 - p.2)| := by
    refine le_antisymm (iSup₂_le fun x hx ↦ iSup₂_le fun x' hx' ↦ ?_)
      (iSup₂_le fun p hp ↦ le_iSup₂_of_le p.1 (hDV hp).1 (le_iSup₂_of_le p.2 (hDV hp).2 le_rfl))
    refine closure_minimal (t := {p : Vec d × Vec d |
        ENNReal.ofReal |u ω p.1 - u ω p.2 - vecDot (B ω) (p.1 - p.2)| ≤
          ⨆ p ∈ D, ENNReal.ofReal |u ω p.1 - u ω p.2 - vecDot (B ω) (p.1 - p.2)|})
      (fun p hp ↦ ?_)
      (isClosed_le (affBind_continuous_error (hu ω) (B ω)) continuous_const)
      (hVD (Set.mk_mem_prod hx hx'))
    exact le_iSup₂ (f := fun (p : Vec d × Vec d) (_ : p ∈ D) ↦
      ENNReal.ofReal |u ω p.1 - u ω p.2 - vecDot (B ω) (p.1 - p.2)|) p hp
  simp_rw [e]
  refine AEMeasurable.biSup D hD fun p _ ↦ ?_
  have hc : Continuous fun b : Vec d ↦ vecDot b (p.1 - p.2) := by
    unfold vecDot
    fun_prop
  exact ((((hum p.1).sub (hum p.2)).aemeasurable.sub
    (hc.measurable.comp_aemeasurable hB)).norm).ennreal_ofReal

end LagrangianIntermittency.Affine
