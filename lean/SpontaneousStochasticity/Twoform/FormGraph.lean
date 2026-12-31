module

public import SpontaneousStochasticity.Twoform.EnergySpace
public import SpontaneousStochasticity.Twoform.Legendre

/-! # The value of the extended form on the energy graph -/

public section

namespace SpontaneousStochasticity.Twoform

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent TopologicalSpace
open ZeroTraceSobolev Interfaces.Twoform
open scoped ENNReal

variable {d : ℕ} [NeZero d] {gamma : ℝ} {Q : Opens (Vec d)}

local notation "V" => ZeroTraceSobolev (Q : Set (Vec d))
local notation "G" => HilbertVectorL2 (Q : Set (Vec d))
local notation "D" => TwoformDomain (Q : Set (Vec d))
local notation "P" => LoadPair (Q : Set (Vec d))

/-- The current with the Poisson residual attains the infimum in the two-load
form, and the value is its weighted graph norm squared. -/
theorem twoform_loadsForm_at_lift
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (nu : {r : ℝ // 0 < r})
    (lam : ℝ) (hlam : 0 < lam) (p : D) :
    let K := twoform_streamMultiplier hg j hQ
    loadsForm hg j nu lam (twoform_domainInclusion p) =
      ENNReal.ofReal (‖twoform_energyLift hQ K nu lam p‖ ^ 2) := by
  let K := twoform_streamMultiplier hg j hQ
  let X := twoform_domainInclusion p
  obtain ⟨v, hv⟩ := killed_exists_h10_lift hQ p.fst
  have hp : WithLp.toLp 2 (ofH10Function v, p.snd) = p := by
    rw [hv]
    exact WithLp.ofLp_injective 2 (Prod.eta _)
  have hX : X = WithLp.toLp 2 (v.toH1Function.toScalarL2, p.snd) := by
    change twoform_domainInclusion p = _
    rw [twoform_domainInclusion_apply, ← hv, toL2_ofH10Function]
  obtain ⟨psi, current, hc, hpsi⟩ := twoform_exists_poisson_current hg j hQ lam v p.snd
  have hform := twoform_loadsForm_at_potential hg j nu lam X v (by rw [hX])
  have hsnd : X.ofLp.2 = p.snd := by rw [hX]
  rw [hsnd] at hform
  have hmin : sInf {e | ∃ other : CurrentWithDivergence Q, other.1.2 = lam • p.snd ∧
        e = currentEnergy hg j nu v.toH1Function other} = currentEnergy hg j nu v.toH1Function current := by
    apply le_antisymm
    · exact sInf_le ⟨current, hc.1, rfl⟩
    · apply le_sInf
      rintro _ ⟨other, ho, rfl⟩
      exact twoform_currentEnergy_minimal hg j hQ nu lam hc other ho
  rw [hmin, twoform_currentEnergy_eq hg j hQ,
    twoform_current_eq_of_poisson hg j hQ lam hc, add_sub_cancel_left, hpsi, hp, hv] at hform
  change loadsForm hg j nu lam X = _
  rw [hform, twoform_energyLift_norm_sq hQ K nu lam hlam]
  exact (ENNReal.ofReal_add (mul_nonneg hlam.le (sq_nonneg _))
    (add_nonneg (mul_nonneg nu.property.le (sq_nonneg _))
      (mul_nonneg (inv_nonneg.mpr nu.property.le) (sq_nonneg _)))).symm

/-- The inclusion (J) has precisely the zero-trace first components in its
range. -/
theorem twoform_mem_range_energyInclusion_iff (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) (X : P) :
    X ∈ Set.range (twoform_energyInclusion hQ K nu lam) ↔
      ∃ v : H10Function (Q : Set (Vec d)), v.toH1Function.toScalarL2 = X.ofLp.1 := by
  constructor
  · rintro ⟨Y, rfl⟩
    obtain ⟨p, rfl⟩ := twoform_energyLift_surjective hQ K nu lam Y
    obtain ⟨v, hv⟩ := killed_exists_h10_lift hQ p.fst
    exact ⟨v, (toL2_ofH10Function v).symm.trans (by
      rw [twoform_energyInclusion_lift hQ K nu lam hlam, twoform_domainInclusion_apply, hv])⟩
  · rintro ⟨v, hv⟩
    refine ⟨twoform_energyLift hQ K nu lam (WithLp.toLp 2 (ofH10Function v, X.snd)), ?_⟩
    rw [twoform_energyInclusion_lift hQ K nu lam hlam, twoform_domainInclusion_apply]
    apply WithLp.ofLp_injective 2
    exact Prod.ext ((toL2_ofH10Function v).trans hv) rfl

/-- The energy norm squared is the original form evaluated at the inclusion. -/
theorem twoform_loadsForm_energyInclusion
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (nu : {r : ℝ // 0 < r})
    (lam : ℝ) (hlam : 0 < lam) :
    let K := twoform_streamMultiplier hg j hQ
    ∀ Y : twoform_energySpace hQ K nu lam,
      loadsForm hg j nu lam (twoform_energyInclusion hQ K nu lam Y) =
        ENNReal.ofReal (‖Y‖ ^ 2) := by
  intro K Y
  obtain ⟨p, rfl⟩ := twoform_energyLift_surjective hQ K nu lam Y
  rw [twoform_energyInclusion_lift hQ K nu lam hlam]
  exact twoform_loadsForm_at_lift hg j hQ nu lam hlam p

/-- (J) is injective because the weak gradient only depends on the scalar
almost-everywhere class. -/
theorem twoform_energyInclusion_injective (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) :
    Function.Injective (twoform_energyInclusion hQ K nu lam) := by
  intro Y Z he
  obtain ⟨p, rfl⟩ := twoform_energyLift_surjective hQ K nu lam Y
  obtain ⟨q, rfl⟩ := twoform_energyLift_surjective hQ K nu lam Z
  rw [twoform_energyInclusion_lift hQ K nu lam hlam, twoform_energyInclusion_lift hQ K nu lam hlam,
    twoform_domainInclusion_apply, twoform_domainInclusion_apply] at he
  have hval : toL2 p.fst = toL2 q.fst := congrArg (fun x : P => x.fst) he
  have hsnd : p.snd = q.snd := congrArg (fun x : P => x.snd) he
  obtain ⟨v, hv⟩ := killed_exists_h10_lift hQ p.fst
  obtain ⟨w, hw⟩ := killed_exists_h10_lift hQ q.fst
  rw [← hv, ← hw, toL2_ofH10Function, toL2_ofH10Function] at hval
  have hgrad := twoform_grad_ae_of_value_eq (Q := Q) hval
  have hfst : p.fst = q.fst := by
    rw [← hv, ← hw]
    apply ZeroTraceSobolev.ext
    · simpa only [toL2_ofH10Function] using hval
    · rw [gradient_ofH10Function, gradient_ofH10Function]
      apply Lp.ext
      have hvec : (fun x => WithLp.toLp 2 (v.toH1Function.grad x)) =ᵐ[volume.restrict (Q : Set (Vec d))]
          fun x => WithLp.toLp 2 (w.toH1Function.grad x) :=
        hgrad.mono fun _ hx => congrArg (WithLp.toLp 2) hx
      exact v.toH1Function.coeFn_gradToHilbertVectorL2.trans
        (hvec.trans w.toH1Function.coeFn_gradToHilbertVectorL2.symm)
  exact congrArg (twoform_energyLift hQ K nu lam) (WithLp.ofLp_injective 2 (Prod.ext hfst hsnd))

/-- The Hilbert adjoint of the energy inclusion with the completed energy norm. -/
noncomputable def twoform_energyAdjoint
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (K : G →L[ℝ] G)
    (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) :
    P →L[ℝ] twoform_energySpace hQ K nu lam := by
  let := twoform_energySpace_complete hQ K nu lam hlam
  exact ContinuousLinearMap.adjoint (𝕜 := ℝ)
    (E := twoform_energySpace hQ K nu lam) (F := P) (twoform_energyInclusion hQ K nu lam)

/-- The defining identity for the adjoint of the inclusion. -/
theorem twoform_energyAdjoint_inner
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (K : G →L[ℝ] G)
    (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) (F : P)
    (Y : twoform_energySpace hQ K nu lam) :
    inner ℝ (twoform_energyAdjoint hQ K nu lam hlam F) Y =
      inner ℝ F (twoform_energyInclusion hQ K nu lam Y) := by
  let := twoform_energySpace_complete hQ K nu lam hlam
  let J : twoform_energySpace hQ K nu lam →L[ℝ] P := twoform_energyInclusion hQ K nu lam
  have he := ContinuousLinearMap.adjoint_inner_left (𝕜 := ℝ)
    (E := twoform_energySpace hQ K nu lam) (F := P) J Y F
  simpa only [twoform_energyAdjoint, J] using he

/-- The bounded operator \(JJ^*\) associated with the weighted energy. -/
@[expose] noncomputable def twoform_energyOperator
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (K : G →L[ℝ] G)
    (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) : P →L[ℝ] P :=
  (twoform_energyInclusion hQ K nu lam).comp (twoform_energyAdjoint hQ K nu lam hlam)

private theorem twoform_loadsForm_preimage
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (nu : {r : ℝ // 0 < r})
    (lam : ℝ) (hlam : 0 < lam) (X : P) :
    let K := twoform_streamMultiplier hg j hQ
    let J := twoform_energyInclusion hQ K nu lam
    (loadsForm hg j nu lam X : EReal) = sInf {a : EReal |
      ∃ Y : twoform_energySpace hQ K nu lam, J Y = X ∧ a = ((‖Y‖ ^ 2 : ℝ) : EReal)} := by
  intro K J
  by_cases hx : X ∈ Set.range J
  · obtain ⟨Y, rfl⟩ := hx
    rw [twoform_loadsForm_energyInclusion hg j hQ nu lam hlam,
      EReal.coe_ennreal_ofReal, max_eq_left (sq_nonneg _)]
    apply le_antisymm
    · apply le_sInf
      rintro a ⟨Z, hZ, rfl⟩
      rw [twoform_energyInclusion_injective hQ K nu lam hlam hZ]
    · exact sInf_le ⟨Y, rfl, rfl⟩
  · have ho := fun h => hx ((twoform_mem_range_energyInclusion_iff hQ K nu lam hlam X).2 h)
    rw [twoform_loadsForm_off_domain hg j nu lam X ho, EReal.coe_ennreal_top]
    have he : {a : EReal | ∃ Y, J Y = X ∧ a = ((‖Y‖ ^ 2 : ℝ) : EReal)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro _ ⟨Y, hY, _⟩
      exact hx ⟨Y, hY⟩
    rw [he, sInf_empty]

/-- The closed-form representation for the energy inclusion. -/
theorem twoform_loadsForm_conjugate
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (nu : {r : ℝ // 0 < r})
    (lam : ℝ) (hlam : 0 < lam) (X : P) :
    (loadsForm hg j nu lam X : EReal) =
      twoLoadConjugate (twoform_energyOperator hQ (twoform_streamMultiplier hg j hQ) nu lam hlam) X := by
  let K := twoform_streamMultiplier hg j hQ
  let := twoform_energySpace_complete hQ K nu lam hlam
  unfold twoform_energyOperator twoform_energyAdjoint
  have hh := twoform_conjugate_comp_adjoint (H := P) (K := twoform_energySpace hQ K nu lam)
    (twoform_energyInclusion hQ K nu lam) X
  exact (twoform_loadsForm_preimage hg j hQ nu lam hlam X).trans hh.symm

end SpontaneousStochasticity.Twoform
