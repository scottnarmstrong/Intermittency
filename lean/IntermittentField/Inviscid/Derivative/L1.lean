module

public import IntermittentField.Inviscid.Derivative.Pairing
import IntermittentField.Inviscid.Derivative.Inner
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # The `L¹(D)`-norm of `u̇^t` by duality against adjoint solutions (07:74–75)

`‖u̇^t‖_{L¹(D)} = ∫_D g u̇^t` for `g = sign u̇^t`, `|g| ≤ 1`. By `ivderiv_pairing` and Cauchy–Schwarz this is at most
`‖∇v^t_g‖ ‖∇u^t‖`. -/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions DivergenceFormProcess.Form

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The norm `‖u̇^t‖_{L¹(D)}` of the derivative in the viscosity. -/
@[expose] noncomputable def ivderiv_L1 (e : Vec d) (ω : ℤ → ShellField d) (t : ℝ) : ℝ :=
  ∫ x in cube (0 : Vec d) 0, |ZeroTraceSobolev.toL2 (ivderiv_dot e ω t) x|

/-- `‖u̇^t‖_{L¹(D)} ≥ 0`. -/
theorem ivderiv_L1_nonneg (e : Vec d) (ω : ℤ → ShellField d) (t : ℝ) : 0 ≤ ivderiv_L1 e ω t :=
  setIntegral_nonneg (cube_isDomain (0 : Vec d) 0).1.measurableSet fun _ _ ↦ abs_nonneg _

/-- A function with `|g| ≤ 1` a.e. lies in the unit ball of `L^∞`. -/
theorem ivderiv_unitBall {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : AEStronglyMeasurable g μ) (h : ∀ᵐ x ∂μ, |g x| ≤ 1) :
    MemLp g ⊤ μ ∧ lpNorm g ⊤ μ ≤ 1 := by
  have h' : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1 := by filter_upwards [h] with x hx; simpa using hx
  refine ⟨memLp_top_of_bound hg 1 h', ?_⟩
  rw [← toReal_eLpNorm]
  have : eLpNorm g ⊤ μ ≤ 1 := by
    rw [eLpNorm_exponent_top hg]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [h] with x hx
    simpa [Real.enorm_eq_ofReal_abs] using hx
  simpa using ENNReal.toReal_mono (by simp) this

omit [NeZero d] in
/-- The sign of `f ∈ L²(D)` is a test function in the unit ball of `L^∞(D)` with `∫ g f = ∫ |f|`. -/
theorem ivderiv_exists_sign (f : ScalarL2 (cube (0 : Vec d) 0)) :
    ∃ g : Vec d → ℝ, MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0)) ∧
      lpNorm g ⊤ (volume.restrict (cube (0 : Vec d) 0)) ≤ 1 ∧
      ∫ x in cube (0 : Vec d) 0, g x * f x = ∫ x in cube (0 : Vec d) 0, |f x| := by
  have hm : Measurable fun x ↦ f x := (Lp.stronglyMeasurable f).measurable
  let g : Vec d → ℝ := fun x ↦ if 0 < f x then 1 else if f x < 0 then -1 else 0
  have hgm : Measurable g := Measurable.ite (measurableSet_lt measurable_const hm) measurable_const
    (Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const)
  have hg1 : ∀ x, |g x| ≤ 1 := fun x ↦ by
    simp only [g]; split_ifs <;> simp
  obtain ⟨hg, hgn⟩ := ivderiv_unitBall (μ := volume.restrict (cube (0 : Vec d) 0))
    hgm.aestronglyMeasurable (Filter.Eventually.of_forall hg1)
  refine ⟨g, hg, hgn, integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  simp only [g]
  split_ifs with h1 h2
  · rw [one_mul, abs_of_pos h1]
  · rw [neg_one_mul, abs_of_neg h2]
  · have h0 : f x = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    rw [h0, zero_mul, abs_zero]

/-- Duality: if `t ‖∇v^t_g‖² ≤ A` for all `g` in the unit ball of `L^∞` and `t ‖∇u^t‖² ≤ B`, then
`t ‖u̇^t‖_{L¹} ≤ √(A B)`. -/
theorem ivderiv_L1_le_aux (hd : 2 ≤ d) (e : Vec d) (ω : ℤ → ShellField d) {t : ℝ} (ht : 0 < t)
    {A B : ℝ}
    (hA : ∀ (g : Vec d → ℝ) (hg : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0))),
      lpNorm g ⊤ (volume.restrict (cube (0 : Vec d) 0)) ≤ 1 →
        t * ‖ZeroTraceSobolev.gradient (ivpre_adj hd ⟨t, ht⟩ ω g hg)‖ ^ 2 ≤ A)
    (hB : t * ‖ivderiv_grad e ω t‖ ^ 2 ≤ B) :
    t * ivderiv_L1 e ω t ≤ Real.sqrt (A * B) := by
  set f := ZeroTraceSobolev.toL2 (ivderiv_dot e ω t) with hf
  obtain ⟨g, hg, hgn, hgf⟩ := ivderiv_exists_sign f
  have hL1 : ivderiv_L1 e ω t = ∫ x in cube (0 : Vec d) 0, g x * f x := by
    rw [hgf]; rfl
  have hpair := ivderiv_pairing hd e ω ht g hg
  set v := ZeroTraceSobolev.gradient (ivpre_adj hd ⟨t, ht⟩ ω g hg)
  have h1 : ivderiv_L1 e ω t ≤ ‖v‖ * ‖ivderiv_grad e ω t‖ := by
    rw [hL1, hpair]
    exact (neg_le_abs _).trans (ivderiv_abs_integral_le _ _)
  have h2 := hA g hg hgn
  have h3 : (t * ivderiv_L1 e ω t) ^ 2 ≤ A * B := by
    have h4 := ivderiv_L1_nonneg e ω t
    calc (t * ivderiv_L1 e ω t) ^ 2 ≤ (t * (‖v‖ * ‖ivderiv_grad e ω t‖)) ^ 2 := by
          gcongr
      _ = (t * ‖v‖ ^ 2) * (t * ‖ivderiv_grad e ω t‖ ^ 2) := by ring
      _ ≤ A * B := mul_le_mul h2 hB (by positivity) ((by positivity : 0 ≤ t * ‖v‖ ^ 2).trans h2)
  exact (le_abs_self _).trans (Real.abs_le_sqrt h3)

end IntermittentField
