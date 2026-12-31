module

public import IntermittentField.Inviscid.Balance.Event.Defs
import IntermittentField.Inviscid.PreA.Affine

/-!
# Uniform convergence of the solutions along `ν_n` against a test function

`sections/07-inviscid.tex:238-239` ("the left side tends to `-∫_D u_ξ ∇·ψ` by the uniform convergence of Theorem
A(a)"). For `u` the inviscid limit (`IsInviscidLimit`), `∫_D u^{ν_n}[ξ] h → ∫_D u h` for a continuous compactly
supported `h`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `ν_n ↓ 0` in the filter of the inviscid limit. -/
theorem ivbal_nu_tendsto (σ₀ : {v : ℝ // 0 < v}) :
    Tendsto (ivbalNu σ₀) atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
  rw [tendsto_comap_iff]
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ (ivbalNu σ₀ n).2⟩
  have : Tendsto (fun n : ℕ ↦ σ₀.1 * (2 : ℝ)⁻¹ ^ n) atTop (𝓝 (σ₀.1 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  simpa [Function.comp_def, ivbalNu, div_eq_mul_inv, inv_pow] using this

/-- **`∫_D u^{ν_n} h → ∫_D u h`** (07:238-239). -/
theorem ivbal_pairing_tendsto {ξ : Vec d} {ω : ℤ → ShellField d} {u : Vec d → ℝ}
    (hu : IsInviscidLimit 0 ξ ω u) (σ₀ : {v : ℝ // 0 < v}) {h : Vec d → ℝ} (hh : Continuous h)
    (hhc : HasCompactSupport h) :
    Tendsto (fun n ↦ ∫ x in cube (0 : Vec d) 0, ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x * h x) atTop
      (𝓝 (∫ x in cube (0 : Vec d) 0, u x * h x)) := by
  set D := cube (0 : Vec d) 0 with hD
  set e : ℕ → ℝ≥0∞ := fun n ↦ eLpNorm (fun x ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x - u x) ⊤ (volume.restrict D)
    with he
  have he0 : Tendsto e atTop (𝓝 0) := hu.2.2.comp (ivbal_nu_tendsto σ₀)
  have hfin : ∀ᶠ n in atTop, e n < ⊤ := he0.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  have hhi : Integrable h (volume.restrict D) := (hh.integrable_of_hasCompactSupport hhc).restrict
  have huh : Integrable (fun x ↦ u x * h x) (volume.restrict D) :=
    ((hu.1.mul hh).integrable_of_hasCompactSupport hhc.mul_left).restrict
  have hsq : Tendsto (fun n ↦ (e n).toReal * ∫ x in D, ‖h x‖) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp he0).mul_const (∫ x in D, ‖h x‖)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun n ↦ norm_nonneg _) ?_ hsq)
  filter_upwards [hfin] with n hn
  have hsol := (ivpre_maxPrinciple (ivbalNu σ₀ n) ω ξ).1
  have hsh : Integrable (fun x ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x * h x) (volume.restrict D) :=
    Integrable.mul_of_top_right hhi hsol
  rw [← integral_sub hsh huh]
  have hm : AEStronglyMeasurable (fun x ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x - u x) (volume.restrict D) :=
    hsol.aestronglyMeasurable.sub hu.1.aestronglyMeasurable.restrict
  have hb : ∀ᵐ x ∂(volume.restrict D), |ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x - u x| ≤ (e n).toReal := by
    have := enorm_ae_le_eLpNormEssSup (fun x ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x - u x) (volume.restrict D)
    filter_upwards [this] with x hx
    have hx' : ‖ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x - u x‖ₑ ≤ e n := by
      rw [he]; dsimp only; rw [eLpNorm_exponent_top hm]; exact hx
    rw [← Real.norm_eq_abs]
    exact (ENNReal.toReal_mono hn.ne hx').trans' (by simp)
  refine (norm_integral_le_of_norm_le (g := fun x ↦ (e n).toReal * ‖h x‖) (hhi.norm.const_mul _) ?_).trans
    (le_of_eq (by rw [integral_const_mul]))
  filter_upwards [hb] with x hx
  rw [← sub_mul, norm_mul, ← Real.norm_eq_abs] at *
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

end IntermittentField
