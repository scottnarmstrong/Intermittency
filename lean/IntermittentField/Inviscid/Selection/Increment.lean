module

public import IntermittentField.Inviscid.Derivative.L1Measurable
import IntermittentField.Inviscid.Derivative.HasDeriv

/-!
# `‖u^ν - u^μ‖_{L¹(D)} ≤ ∫_μ^ν ‖u̇^t‖_{L¹(D)} dt` (07:104)

The fundamental theorem of calculus for `t ↦ u^t - ℓ_e ∈ H¹₀(D)` (`ivderiv_hasDerivAt`), tested against the sign
of the increment.
-/

public section

open MeasureTheory AnomalousScaling Homogenization DivergenceFormProcess.Form Set
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Topology

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `t ↦ ‖u̇^t‖_{L¹(D)}` is continuous on `(0, ∞)`. -/
theorem ivselA_continuousOn_L1 (e : Vec d) (ω : ℤ → ShellField d) : ContinuousOn (ivderiv_L1 e ω) (Ioi 0) :=
  fun _ ht ↦ (ivderiv_continuous_L1.continuousAt.comp (ivderiv_continuousAt_dot e ω ht)).continuousWithinAt

/-- Duality with a sign function: `∫ g f ≤ ∫ |f|` when `|g| ≤ 1`. -/
private theorem ivselA_dual_le {g : Vec d → ℝ} (hg : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0)))
    (hn : lpNorm g ⊤ (volume.restrict (cube (0 : Vec d) 0)) ≤ 1) (f : ScalarL2 (cube (0 : Vec d) 0)) :
    ∫ x in cube (0 : Vec d) 0, g x * f x ≤ ∫ x in cube (0 : Vec d) 0, |f x| := by
  set μ := volume.restrict (cube (0 : Vec d) 0)
  have hgb : ∀ᵐ x ∂μ, |g x| ≤ 1 := by
    filter_upwards [ae_le_lpNorm_exponent_top hg] with x hx
    simpa using hx.trans hn
  have hfi : Integrable (fun x ↦ |f x|) μ := ((Lp.memLp f).integrable one_le_two).abs
  refine integral_mono_ae (hg.integrable_mul (p := ⊤) (q := 1) ((Lp.memLp f).mono_exponent one_le_two)) hfi ?_
  filter_upwards [hgb] with x hx
  calc g x * f x ≤ |g x * f x| := le_abs_self _
    _ = |g x| * |f x| := abs_mul _ _
    _ ≤ 1 * |f x| := by gcongr
    _ = |f x| := one_mul _

/-- The pairing with a function of the unit ball of `L^∞(D)` as a continuous linear functional on `H¹₀(D)`. -/
private theorem ivselA_functional {g : Vec d → ℝ} (hg : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0))) :
    ∃ Λ : ZeroTraceSobolev (cube (0 : Vec d) 0) →L[ℝ] ℝ, ∀ h, Λ h =
      ∫ x in cube (0 : Vec d) 0, g x * ZeroTraceSobolev.toL2 h x := by
  set μ := volume.restrict (cube (0 : Vec d) 0)
  have hg2 : MemLp g 2 μ := hg.mono_exponent le_top
  refine ⟨(innerSL ℝ (hg2.toLp g)).comp ZeroTraceSobolev.toL2, fun h ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg2.coeFn_toLp] with x hx
  simp [hx, mul_comm]

/-- (07:104) `‖u^ν - u^μ‖_{L¹(D)} ≤ ∫_μ^ν ‖u̇^t‖_{L¹(D)} dt` for `0 < μ ≤ ν`. -/
theorem ivselA_increment_L1 (e : Vec d) (ω : ℤ → ShellField d) {μ ν : ℝ} (hμ : 0 < μ) (hμν : μ ≤ ν) :
    ∫ x in cube (0 : Vec d) 0, |ZeroTraceSobolev.toL2 (ivderiv_w e ω ν - ivderiv_w e ω μ) x| ≤
      ∫ t in μ..ν, ivderiv_L1 e ω t := by
  obtain ⟨g, hgm, hgn, hg⟩ := ivderiv_exists_sign (ZeroTraceSobolev.toL2 (ivderiv_w e ω ν - ivderiv_w e ω μ))
  obtain ⟨Λ, hΛ⟩ := ivselA_functional hgm
  have hpos : ∀ t ∈ uIcc μ ν, 0 < t := fun t ht ↦ hμ.trans_le (by rw [uIcc_of_le hμν] at ht; exact ht.1)
  have hderiv : ∀ t ∈ uIcc μ ν, HasDerivAt (ivderiv_w e ω) (ivderiv_dot e ω t) t :=
    fun t ht ↦ ivderiv_hasDerivAt e ω (hpos t ht)
  have hcont : ContinuousOn (ivderiv_dot e ω) (uIcc μ ν) := fun t ht ↦
    (ivderiv_continuousAt_dot e ω (hpos t ht)).continuousWithinAt
  have hint : IntervalIntegrable (ivderiv_dot e ω) volume μ ν := hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hL1c : ContinuousOn (ivderiv_L1 e ω) (uIcc μ ν) :=
    (ivselA_continuousOn_L1 e ω).mono fun t ht ↦ hpos t ht
  have hle : ∀ t ∈ uIcc μ ν, Λ (ivderiv_dot e ω t) ≤ ivderiv_L1 e ω t := fun t _ ↦ by
    rw [hΛ]; exact ivselA_dual_le hgm hgn _
  calc _ = ∫ x in cube (0 : Vec d) 0, g x * ZeroTraceSobolev.toL2 (ivderiv_w e ω ν - ivderiv_w e ω μ) x := hg.symm
    _ = Λ (ivderiv_w e ω ν - ivderiv_w e ω μ) := (hΛ _).symm
    _ = ∫ t in μ..ν, Λ (ivderiv_dot e ω t) := by
        rw [← hftc, ContinuousLinearMap.intervalIntegral_comp_comm _ hint]
    _ ≤ ∫ t in μ..ν, ivderiv_L1 e ω t :=
        intervalIntegral.integral_mono_on hμν (Λ.continuous.comp_continuousOn hcont).intervalIntegrable
          hL1c.intervalIntegrable fun t ht ↦ hle t (by rw [uIcc_of_le hμν]; exact ht)

end IntermittentField
