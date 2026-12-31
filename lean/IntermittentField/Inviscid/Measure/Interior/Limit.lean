module

public import IntermittentField.Inviscid.Measure.Interior.Quad
import IntermittentField.Inviscid.Measure.Assembly.Limit
import IntermittentField.Inviscid.Uniqueness.Viscous

/-!
# The limit matrix `∫ χ dMg` in terms of the polarized energies (Step 1 and Step 3 of Theorem 3.1(d))

If the polarized energies `∫ χ dq^{ν_n}_ξ` converge to `J ξ` and the entries of `∫ χ dMg^{ν_{i_k}}`
converge to those of `B`, then `B_{ab} = (J(e_a ± e_b))/4` polarized and `ξ · Bξ = J ξ`
(`ivmeasC_limit`). The energies `∫ χ dq^ν_ξ` are measurable in `ω` (`ivmeasC_measurable_q`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- **Identification of the limit matrix**: the polarized limits `J` of the energies determine the entries
and the quadratic form of the limit `B` of the matrices `ivmeasC_A` along `i_k → ∞`. -/
theorem ivmeasC_limit {M : ABKModel d} {ν : ℕ → {v : ℝ // 0 < v}} {ω : ℤ → ShellField d} {χ : Vec d → ℝ}
    (hχ : Continuous χ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop) {J : Vec d → ℝ}
    (hQ : ∀ ξ, Tendsto (fun n ↦ ∫ x, χ x ∂ivmeasB_q M (ν n) ω ξ) atTop (𝓝 (J ξ))) {B : Mat d}
    (hA : ∀ a b, Tendsto (fun k ↦ ivmeasC_A M (ν (i k)) ω χ a b) atTop (𝓝 (B a b))) :
    (∀ a b, B a b = (J (Pi.single (min a b) 1 + (1 : ℝ) • Pi.single (max a b) 1) -
      J (Pi.single (min a b) 1 + (-1 : ℝ) • Pi.single (max a b) 1)) / 4) ∧
    ∀ ξ, vecDot ξ (matVecMul B ξ) = J ξ := by
  refine ⟨fun a b ↦ tendsto_nhds_unique (hA a b) ?_, fun ξ ↦ tendsto_nhds_unique ?_ ((hQ ξ).comp hi)⟩
  · refine ((((hQ _).sub (hQ _)).div_const 4).comp hi).congr fun k ↦ ?_
    rw [Function.comp_apply, ivmeasC_A_apply, ivmeasB_polar_sort M (ν (i k)) ω a b hχ]
  · have : Tendsto (fun k ↦ vecDot ξ (matVecMul (ivmeasC_A M (ν (i k)) ω χ) ξ)) atTop
        (𝓝 (vecDot ξ (matVecMul B ξ))) := by
      unfold vecDot matVecMul
      exact tendsto_finsetSum _ fun a _ ↦ (tendsto_finsetSum _ fun b _ ↦ (hA a b).mul_const _).const_mul _
    refine this.congr fun k ↦ ?_
    rw [ivmeasC_quad M (ν (i k)) ω hχ ξ]
    rfl

/-- The energies `∫ χ dq^ν_ξ` are measurable in `ω`. -/
theorem ivmeasC_measurable_q (M : ABKModel d) (ν : {v : ℝ // 0 < v}) {χ : Vec d → ℝ} (hχ : Continuous χ)
    (ξ : Vec d) : Measurable fun ω ↦ ∫ x, χ x ∂ivmeasB_q M ν ω ξ := by
  have : ∀ ω, ∫ x, χ x ∂ivmeasB_q M ν ω ξ = vecDot ξ (matVecMul (ivmeasC_A M ν ω χ) ξ) :=
    fun ω ↦ (ivmeasC_quad M ν ω hχ ξ).symm
  simp_rw [this, vecDot, matVecMul, ivmeasC_A_apply]
  exact Finset.measurable_sum _ fun a _ ↦ measurable_const.mul (Finset.measurable_sum _ fun b _ ↦
    (measurable_const.mul (ivuniq_measurable_energyIntegral ν.2 0 hχ a b)).mul measurable_const)

end IntermittentField
