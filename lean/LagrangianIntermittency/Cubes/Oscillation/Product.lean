module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.MeasureTheory.Measure.Prod
import IntermittentField.Dissipation.Moments.Osc.Averages
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # The joint average over a finite set of cells and the shells as a product measure

`avg_Q` of *Lagrangian intermittency* (Proposition 4.3) is the uniform probability on the finite
cell set `I`; the norm of `L^r(ℙ ⊗ avg_Q)` is a lower integral on the product. -/

public section

open MeasureTheory AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

open IntermittentField

/-- The uniform measure on a finite set of cells (total mass one if `I` is nonempty). -/
noncomputable def liosc_unif {d : ℕ} (I : Set (Fin d → ℤ)) : Measure I :=
  (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count

/-- The cell average of a nonnegative function, integrated over the shells, is the integral on the
product with the uniform measure of the cells. -/
theorem liosc_lintegral_cellAvg_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {d : ℕ} (I : Set (Fin d → ℤ)) [Fintype I] (f : I → Ω → ℝ)
    (hf : ∀ y, Measurable (f y)) (hf₀ : ∀ y ω, 0 ≤ f y ω) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f y ω) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (f z.2 z.1) ∂μ.prod (liosc_unif I) := by
  have : SFinite (liosc_unif I) := by unfold liosc_unif; infer_instance
  have hm : Measurable fun z : Ω × I ↦ ENNReal.ofReal (f z.2 z.1) :=
    (measurable_from_prod_countable_left (f := fun z : Ω × I ↦ f z.2 z.1) hf).ennreal_ofReal
  rw [lintegral_prod_symm _ hm.aemeasurable, osc_lintegral_cellAvg μ I f hf hf₀]
  unfold liosc_unif
  rw [lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]
  by_cases h0 : Nat.card I = 0
  · have : IsEmpty I :=
      (Nat.card_eq_zero.mp h0).resolve_right (not_infinite_iff_finite.mpr inferInstance)
    simp
  · rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.pos_of_ne_zero h0), ENNReal.ofReal_natCast]

end LagrangianIntermittency
