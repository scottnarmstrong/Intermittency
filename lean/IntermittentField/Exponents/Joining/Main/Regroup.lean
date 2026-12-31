module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Joining, Step 2: grouping the children by their `z_*` (08:226)

`(#s)⁻¹ ∑_{z ∈ s} ∫ F(g z) = ∫ ∑_{m ∈ g(s)} (#{z ∈ s : g z = m} / #s) F(m)`, for measurable `F ≥ 0`: the average over the
children of `∫ M(U_{z_*(z)}; ·)^p` is a weighted sum over the distinct points `z_*`, as in the hypothesis of (e.ex.oscsum).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IntermittentField

theorem exjmain_regroup {Ω ι κ : Type*} [MeasurableSpace Ω] [DecidableEq κ] (μ : Measure Ω) (s : Finset ι)
    (g : ι → κ) (F : κ → Ω → ℝ) (hF : ∀ z ∈ s, Measurable (F (g z))) (hF0 : ∀ m ω, 0 ≤ F m ω) (hs : s.card ≠ 0) :
    ((s.card : ℝ≥0∞))⁻¹ * ∑ z ∈ s, ∫⁻ ω, ENNReal.ofReal (F (g z) ω) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (∑ m ∈ s.image g, (((s.filter fun z ↦ g z = m).card : ℝ) / s.card) * F m ω) ∂μ := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero hs
  rw [← lintegral_finsetSum' s (f := fun z ω ↦ ENNReal.ofReal (F (g z) ω))
    fun z hz ↦ (ENNReal.measurable_ofReal.comp (hF z hz)).aemeasurable, ← lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.2 (by exact_mod_cast hs))]
  refine lintegral_congr fun ω ↦ ?_
  rw [Finset.sum_comp (fun m ↦ ENNReal.ofReal (F m ω)) g, ENNReal.ofReal_sum_of_nonneg fun m _ ↦
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hc.le) (hF0 m ω), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) hc.le), ENNReal.ofReal_div_of_pos hc, nsmul_eq_mul,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm, mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc]

end IntermittentField
