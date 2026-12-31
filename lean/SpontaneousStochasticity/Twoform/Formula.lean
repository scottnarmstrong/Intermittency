module

public import SpontaneousStochasticity.Twoform.Variation
import Mathlib.Data.EReal.Operations

/-! # The unique two-load minimizer and its explicit resolvent formula -/

public section

namespace SpontaneousStochasticity.Twoform

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent TopologicalSpace
open ZeroTraceSobolev Interfaces.Twoform Interfaces.Occupation
open scoped ENNReal

variable {d : ℕ} [NeZero d] {gamma : ℝ} {Q : Opens (Vec d)}

local notation "V" => ZeroTraceSobolev (Q : Set (Vec d))
local notation "P" => LoadPair (Q : Set (Vec d))
local notation "D" => TwoformDomain (Q : Set (Vec d))

private theorem twoform_objective_at_image
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (nu : {r : ℝ // 0 < r})
    (lam : ℝ) (hlam : 0 < lam) (F : P) :
    let K := twoform_streamMultiplier hg j hQ
    ∀ Y : twoform_energySpace hQ K nu lam,
      loadsObjective hg j nu lam F (twoform_energyInclusion hQ K nu lam Y) =
        ((‖Y - twoform_energyAdjoint hQ K nu lam hlam F‖ ^ 2 -
          ‖twoform_energyAdjoint hQ K nu lam hlam F‖ ^ 2 : ℝ) : EReal) := by
  intro K Y
  rw [loadsObjective, twoform_loadsForm_energyInclusion hg j hQ nu lam hlam,
    EReal.coe_ennreal_ofReal, max_eq_left (sq_nonneg _), ← EReal.coe_sub]
  apply congrArg (fun r : ℝ => (r : EReal))
  let W := twoform_energyAdjoint hQ K nu lam hlam F
  have he : inner ℝ W Y = inner ℝ F (twoform_energyInclusion hQ K nu lam Y) :=
    twoform_energyAdjoint_inner hQ K nu lam hlam F Y
  change ‖Y‖ ^ 2 - 2 * inner ℝ F (twoform_energyInclusion hQ K nu lam Y) =
    ‖Y - W‖ ^ 2 - ‖W‖ ^ 2
  rw [norm_sub_sq_real Y W, real_inner_comm W Y, he, add_sub_cancel_right]

private theorem twoform_objective_off_domain
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (nu : {r : ℝ // 0 < r})
    (lam : ℝ) (hlam : 0 < lam) (F Y : P) :
    Y ∉ Set.range (twoform_energyInclusion hQ (twoform_streamMultiplier hg j hQ) nu lam) →
      loadsObjective hg j nu lam F Y = ⊤ := by
  intro hy
  rw [loadsObjective, twoform_loadsForm_off_domain hg j nu lam Y
    (fun h => hy ((twoform_mem_range_energyInclusion_iff hQ _ nu lam hlam Y).2 h)),
    EReal.coe_ennreal_top, EReal.top_sub_coe]

/-- Completing the square in the energy domain gives existence and uniqueness
of the scalar-load minimizer. -/
theorem twoform_energyOperator_minimizer
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (nu : {r : ℝ // 0 < r})
    (lam : ℝ) (hlam : 0 < lam) (F : P) :
    let X := twoform_energyOperator hQ (twoform_streamMultiplier hg j hQ) nu lam hlam F
    (∀ Y, loadsObjective hg j nu lam F X ≤ loadsObjective hg j nu lam F Y) ∧
    (∀ Y, (∀ Z, loadsObjective hg j nu lam F Y ≤ loadsObjective hg j nu lam F Z) → Y = X) := by
  let K := twoform_streamMultiplier hg j hQ
  let J := twoform_energyInclusion hQ K nu lam
  let W := twoform_energyAdjoint hQ K nu lam hlam F
  have hw : loadsObjective hg j nu lam F (J W) = ((-‖W‖ ^ 2 : ℝ) : EReal) := by
    rw [twoform_objective_at_image hg j hQ nu lam hlam, sub_self, norm_zero, zero_pow (by decide), zero_sub]
  change (∀ Y, _ ≤ _) ∧ (∀ Y, (∀ Z, _ ≤ _) → Y = J W)
  constructor
  · intro Y
    change loadsObjective hg j nu lam F (J W) ≤ loadsObjective hg j nu lam F Y
    rw [hw]
    by_cases hY : Y ∈ Set.range J
    · obtain ⟨Z, rfl⟩ := hY
      rw [twoform_objective_at_image hg j hQ nu lam hlam, EReal.coe_le_coe_iff]
      linarith only [sq_nonneg ‖Z - W‖]
    · rw [twoform_objective_off_domain hg j hQ nu lam hlam F Y hY]
      exact le_top
  · intro Y hY
    have hh := hY (J W)
    rw [hw] at hh
    by_cases hy : Y ∈ Set.range J
    · obtain ⟨Z, rfl⟩ := hy
      rw [twoform_objective_at_image hg j hQ nu lam hlam, EReal.coe_le_coe_iff] at hh
      have hz : ‖Z - W‖ ^ 2 = 0 := le_antisymm (by linarith only [hh]) (sq_nonneg _)
      have he : Z = W := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
      rw [he]
    · rw [twoform_objective_off_domain hg j hQ nu lam hlam F Y hy] at hh
      exact False.elim (EReal.coe_ne_top _ (top_le_iff.mp hh))

omit [NeZero d] in
private theorem twoform_inner_gradients (v w : H10Function (Q : Set (Vec d))) :
    inner ℝ (gradient (ofH10Function v)) (gradient (ofH10Function w)) =
      ∫ x in (Q : Set (Vec d)), vecDot (v.toH1Function.grad x) (w.toH1Function.grad x) := by
  rw [twoform_inner_gradient, gradient_ofH10Function]
  apply integral_congr_ae
  filter_upwards [v.toH1Function.coeFn_gradToHilbertVectorL2] with x hx
  rw [hx]
  rfl

/-- The positive-viscosity minimizer in the prescribed form, with its source
and both first-variation equations. -/
theorem loadsFormulaStmt_cond : loadsFormulaStmt := by
  intro d _ gamma hg j M nu lam hlam
  dsimp only
  intro R hR F
  dsimp only
  let Q := triadicCube d M
  let hQ := twoform_triadic_domain (d := d) M
  let K := twoform_streamMultiplier (Q := Q) hg j hQ
  let B := twoLoadOperator lam R R.adjoint
  let z (h : ZeroTraceSobolev (Q : Set (Vec d))) := lam⁻¹ • F.snd - toL2 h
  obtain ⟨v0, h0, hp, hm, hw⟩ := twoform_coupled_solutions hg j M lam hlam nu R hR F
  obtain ⟨v, hV⟩ := killed_exists_h10_lift hQ v0
  obtain ⟨h, hH⟩ := killed_exists_h10_lift hQ h0
  let p : TwoformDomain (Q : Set (Vec d)) := WithLp.toLp 2 (v0, z h0)
  have he : B F = twoform_domainInclusion p :=
    twoform_operator_eq_of_coupled lam R R.adjoint F v0 h0 hp hm
  have hB : B = twoform_energyOperator hQ K nu lam hlam :=
    twoform_viscous_operator_eq_comp_adjoint hg j M lam hlam nu R hR
  obtain ⟨hmin, hunique⟩ := twoform_energyOperator_minimizer hg j hQ nu lam hlam F
  have hv : toL2 v0 = v.toH1Function.toScalarL2 := by rw [← hV, toL2_ofH10Function]
  have hh : toL2 h0 = h.toH1Function.toScalarL2 := by rw [← hH, toL2_ofH10Function]
  have hns : (WithLp.ofLp (B F)).2 = z h0 := by
    rw [he, twoform_domainInclusion_apply]
    rfl
  refine ⟨v, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change v.toH1Function.toScalarL2 + h.toH1Function.toScalarL2 = R (F.fst + F.snd)
    rw [← hv, ← hh]
    exact hp
  · change v.toH1Function.toScalarL2 - h.toH1Function.toScalarL2 = R.adjoint (F.fst - F.snd)
    rw [← hv, ← hh]
    exact hm
  · change B F = _
    rw [he, twoform_domainInclusion_apply]
    simp only [p, WithLp.toLp_fst, WithLp.toLp_snd, z, hv, hh, WithLp.ofLp_snd]
  · change ∀ Y, loadsObjective hg j nu lam F (B F) ≤ _
    rw [hB]
    exact hmin
  · change ∀ Y, (∀ Z, _ ≤ _) → Y = B F
    rw [hB]
    exact hunique
  · change ∃ current, isTwoLoadPoissonCurrent hg j lam v (WithLp.ofLp (B F)).2 (nu.val • h) current
    rw [hns]
    obtain ⟨psi, current, hc, hpsi⟩ := twoform_exists_poisson_current hg j hQ lam v (z h0)
    have hsecond := twoform_poisson_gradient_of_second hQ K nu lam hlam F v0 h0 (fun w => (hw w).2)
    have hgrad : gradient (ofH10Function psi) = gradient (ofH10Function (nu.val • h)) := by
      rw [hpsi, hV, hsecond, map_smul, ← hH, gradient_ofH10Function, gradient_ofH10Function]
      exact (H1Function.gradToHilbertVectorL2_smul nu.val h.toH1Function).symm
    have hp := psi.toH1Function.coeFn_gradToHilbertVectorL2
    have hnh := (nu.val • h).toH1Function.coeFn_gradToHilbertVectorL2
    rw [gradient_ofH10Function, gradient_ofH10Function] at hgrad
    rw [← hgrad] at hnh
    refine ⟨current, hc.1, ?_⟩
    filter_upwards [hc.2, hp, hnh] with x hx h1 h2 i
    have hs := congrArg (fun y : HilbertVec d => y i) (h1.symm.trans h2)
    change psi.toH1Function.grad x i = (nu.val • h).toH1Function.grad x i at hs
    rw [← hs]
    exact hx i
  · intro test
    have hvc := (hw (ofH10Function test)).1
    have hhc := (hw (ofH10Function test)).2
    rw [← hV, ← hH, toL2_ofH10Function, toL2_ofH10Function, twoform_mixed_pairing hg j hQ] at hvc
    rw [← hV, ← hH, toL2_ofH10Function, toL2_ofH10Function, twoform_mixed_pairing hg j hQ] at hhc
    refine ⟨hvc, hhc, ?_⟩
    intro z' psi' current' hc
    let q : TwoformDomain (Q : Set (Vec d)) := WithLp.toLp 2 (ofH10Function test, z')
    have hq : twoform_domainInclusion q =
        WithLp.toLp 2 (test.toH1Function.toScalarL2, z') := by
      rw [twoform_domainInclusion_apply]
      simp only [q, WithLp.toLp_fst, WithLp.toLp_snd, toL2_ofH10Function]
    have hgrad := twoform_poisson_gradient_of_current hg j hQ lam hc
    have heuler := twoform_euler hg j hQ nu lam hlam F v0 h0 (fun w => (hw w).1) q
    change lam * inner ℝ (twoform_domainInclusion p) (twoform_domainInclusion q) + _ = _ at heuler
    have hqfst : q.fst = ofH10Function test := rfl
    rw [← he, hq, ← hV, ← hH, ← hgrad, hqfst, twoform_inner_gradients, twoform_inner_gradients,
      ← add_assoc] at heuler
    exact heuler

end SpontaneousStochasticity.Twoform
