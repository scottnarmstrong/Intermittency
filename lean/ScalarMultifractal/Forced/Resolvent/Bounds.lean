module

public import SpontaneousStochasticity.Interfaces.Energyform
import LagrangianIntermittency.InviscidRes.Linf.Main
import LagrangianIntermittency.InviscidRes.Null.Main
import ScalarMultifractal.Forced.Resolvent.Basic
import SpontaneousStochasticity.Credit.Discharge.FormInterfaces1
import SpontaneousStochasticity.Credit.Discharge.PathInterfaces1

/-!
# The viscous resolvent on the whole space: energy and maximum bounds, change of the discount

`sections/14-forced.tex:9-16`: the energy identity, `(e.fo.energy)` with the constant `1/(4λ)`, the
bound `|θ^ν| ≤ λ⁻¹ ‖f‖_∞` of `(e.fo.repr)`, and the comparison of the resolvent for `λ` with a
resolvent for `λ = 1`.
-/

public section

open MeasureTheory Homogenization
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The energy identity of the viscous resolvent, `ν‖∇u‖² ≤ (4λ)⁻¹‖f‖²`, and `|u| ≤ λ⁻¹ c` if
`|f| ≤ c`. -/
theorem viscousResolvent_bounds (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ)
    (ν : {v : ℝ // 0 < v}) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (hu : isWholeSpaceWeakResolvent hγ j ν lam f u) :
    lam * ‖u.1‖ ^ 2 + ν.1 * ‖u.2‖ ^ 2 = (∫ x, f x * u.1 x) ∧
    ν.1 * ‖u.2‖ ^ 2 ≤ (4 * lam)⁻¹ * ‖f‖ ^ 2 ∧
    ∀ c : ℝ, (∀ᵐ x, |f x| ≤ c) → ∀ᵐ x, |u.1 x| ≤ lam⁻¹ * c := by
  have he := Energyform.dissResolventEnergyStmt_holds d hd γ hγ j ν lam hlam f u hu
  refine ⟨he, ?_, fun c hc ↦ ?_⟩
  · have hi : (∫ x, f x * u.1 x) = inner ℝ f u.1 :=
      setIntegral_univ.symm.trans (scalarInner_eq_integral _ _).symm
    have h1 : lam * ‖u.1‖ ^ 2 + ν.1 * ‖u.2‖ ^ 2 ≤ ‖f‖ * ‖u.1‖ :=
      (he.trans hi).le.trans (real_inner_le_norm _ _)
    rw [le_inv_mul_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * lam),
      sq_nonneg (‖f‖ - 2 * lam * ‖u.1‖)]
  · obtain ⟨S, hS⟩ := ((Invariance.dissInvarianceIiStmt_holds.2 d hd γ hγ).1 j ν).exists
    have hc' : ∀ᵐ x ∂volume.restrict (Set.univ : Set (Vec d)), ‖f x‖ ≤ c := ae_restrict_of_ae hc
    have hf : MemLp f ⊤ (volume.restrict (Set.univ : Set (Vec d))) :=
      memLp_top_of_bound (Lp.aestronglyMeasurable _) c hc'
    have : NeZero (volume.restrict (Set.univ : Set (Vec d))) := by
      rw [Measure.restrict_univ]; infer_instance
    have hc0 : 0 ≤ c := let ⟨x, hx⟩ := hc'.exists; (norm_nonneg _).trans hx
    have hfc : (eLpNorm f ⊤ (volume.restrict (Set.univ : Set (Vec d)))).toReal ≤ c := by
      rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hc0 (eLpNormEssSup_le_of_ae_bound hc')
    have hL := LagrangianIntermittency.InviscidRes.lrlinf_laplace_bound S ⟨lam, hlam⟩ f
      (LagrangianIntermittency.InviscidRes.lrlinf_orbit_bound ⊤ S (fun g ↦ (hS g).1)
        (fun t N hN hN0 ↦ LagrangianIntermittency.InviscidRes.lrnull_viscous hd hγ j ν _ t N hN hN0)
          f hf)
    rw [← viscousResolvent_eq_resolvent hd hlam hu S hS] at hL
    have hL' : ∀ᵐ x ∂volume.restrict (Set.univ : Set (Vec d)), |u.1 x| ≤ lam⁻¹ * c :=
      hL.mono fun x hx ↦ hx.trans (mul_le_mul_of_nonneg_left hfc (inv_nonneg.2 hlam.le))
    exact ((ae_restrict_iff' .univ).1 hL').mono fun x hx ↦ hx trivial

/-- Change of the discount: if `u` solves the equation for `λ` and `f`, and `u'` the equation for
`1` and `f - (λ - 1) v`, then `u - u'` is controlled in `L²` and in energy by `|λ - 1| ‖u - v‖`. -/
theorem viscousResolvent_shift (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ)
    (ν : {v : ℝ // 0 < v}) {lam : ℝ} (f v : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (u u' : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (hu : isWholeSpaceWeakResolvent hγ j ν lam f u)
    (hu' : isWholeSpaceWeakResolvent hγ j ν 1 (f - (lam - 1) • v) u') :
    ‖u.1 - u'.1‖ ≤ |lam - 1| * ‖u.1 - v‖ ∧
      ν.1 * ‖u.2 - u'.2‖ ^ 2 ≤ (lam - 1) ^ 2 * ‖u.1 - v‖ ^ 2 := by
  have h := viscousResolvent_sub (viscousResolvent_changeDiscount 1 hu) hu'
  have hload : ‖f - (lam - 1) • u.1 - (f - (lam - 1) • v)‖ = |lam - 1| * ‖u.1 - v‖ := by
    rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
  constructor
  · have hN := viscousResolvent_norm_le hd one_pos h
    rwa [hload, inv_one, one_mul] at hN
  · have hE := (viscousResolvent_bounds hd hγ j ν one_pos _ _ h).2.1
    rw [hload, mul_pow, sq_abs] at hE
    refine hE.trans (mul_le_of_le_one_left (by positivity) (by norm_num))

end ScalarMultifractal.Forced
