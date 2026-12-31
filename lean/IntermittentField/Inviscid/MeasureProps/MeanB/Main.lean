module

public import IntermittentField.Inviscid.MeasureProps.MeanB.Key
public import IntermittentField.Inviscid.MeasureProps.Mean.Main
import IntermittentField.Inviscid.Uniqueness.Viscous

/-! # (e.A.mean) for an energy measure with vanishing frontier mass

`ivpropB_mean_of_frontier` is `ivpropA_mean_of_frontier` with the Theorem B hypothesis `hB` and the
integrability hypothesis `hint` discharged (07:282–285); only the frontier hypothesis remains. -/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `2 |A_{ab}| ≤ A_{aa} + A_{bb}` for the dissipation matrix. -/
private theorem ivpropB_abs_offdiag (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (a b : Fin d) :
    2 * |ivpropA_diss ν ω a b| ≤ ivpropA_diss ν ω a a + ivpropA_diss ν ω b b := by
  let E : Fin d → Fin d → Vec d → ℝ := fun a b x ↦
    ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b
  have hE (a b : Fin d) : Integrable (E a b) (volume.restrict (cube 0 0)) :=
    ivpropA_integrable_entry ν ω a b
  have key (σ : ℝ) (hσ : σ ^ 2 = 1) : 0 ≤ ivpropA_diss ν ω a a + ivpropA_diss ν ω b b -
      2 * σ * ivpropA_diss ν ω a b := by
    have h0 : 0 ≤ ∫ x in cube (0 : Vec d) 0, (E a a x + E b b x - 2 * σ * E a b x) := by
      refine integral_nonneg fun x ↦ ?_
      have : E a a x + E b b x - 2 * σ * E a b x =
          ∑ i, (gradMatrix ν.2 0 ω x i a - σ * gradMatrix ν.2 0 ω x i b) ^ 2 := by
        simp only [E, Matrix.mul_apply, Matrix.transpose_apply, sub_sq, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, mul_pow, hσ, one_mul]
        simp only [Finset.mul_sum]
        ring_nf
      rw [this]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hs : Integrable (fun x ↦ E a a x + E b b x) (volume.restrict (cube (0 : Vec d) 0)) :=
      (hE a a).add (hE b b)
    rw [integral_sub hs ((hE a b).const_mul (2 * σ)), integral_add (hE a a) (hE b b),
      integral_const_mul] at h0
    exact h0
  have h1 := key 1 (by norm_num)
  have h2 := key (-1) (by norm_num)
  rcases abs_cases (ivpropA_diss ν ω a b) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith only [h1, h2]

/-- **(e.A.mean)** (Theorem 3.1(d), 07:282–285): for an energy measure `μ` of a rotation invariant shell
model with `γ` small and `μ(∂D) = 0` almost surely, `E μ(D) = (1 + δ) I` with
`|δ| ≤ C √γ |log γ|^{7/2}`. -/
theorem ivpropB_mean_of_frontier (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ C γA : ℝ, 0 < C ∧ 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      (∀ᵐ ω ∂M.P.toMeasure, μ ω (frontier (cube 0 0)) = 0) →
      ∃ δ : ℝ, |δ| ≤ C * Real.sqrt γ * |Real.log γ| ^ (7 / 2 : ℝ) ∧ ∀ a b : Fin d,
        Integrable (fun ω ↦ μ ω (cube 0 0) a b) M.P.toMeasure ∧
        ∫ ω, μ ω (cube 0 0) a b ∂M.P.toMeasure = (1 + δ) * (1 : Mat d) a b := by
  obtain ⟨C, γA, hC, hγA, h⟩ := ivpropB_hB d cstar hc
  refine ⟨C, γA, hC, hγA, fun γ hγ hle M hM hrot μ hμ hfront ↦ ?_⟩
  have hdiag := h γ hγ hle M hM
  refine ivpropA_mean_of_frontier M hrot hμ hfront (fun ν a b ↦ ?_) (fun ν a ↦ (hdiag ν a).2)
  refine Integrable.mono' (((hdiag ν a).1.add (hdiag ν b).1).const_mul (1 / 2 : ℝ))
    (ivpropB_measurable_diss ν a b).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have := ivpropB_abs_offdiag ν ω a b
  rw [Real.norm_eq_abs, Pi.add_apply]
  linarith only [this]

end IntermittentField
