module

public import SpontaneousStochasticity.Twoform.Coupled
public import SpontaneousStochasticity.Twoform.FormGraph

/-! # The first variation of the two-load energy -/

public section

namespace SpontaneousStochasticity.Twoform

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent TopologicalSpace
open ZeroTraceSobolev Interfaces.Twoform Interfaces.Occupation
open scoped ENNReal

variable {d : ℕ} [NeZero d] {gamma : ℝ} {Q : Opens (Vec d)}

local notation "V" => ZeroTraceSobolev (Q : Set (Vec d))
local notation "H" => ScalarL2 (Q : Set (Vec d))
local notation "G" => HilbertVectorL2 (Q : Set (Vec d))
local notation "D" => TwoformDomain (Q : Set (Vec d))
local notation "P" => LoadPair (Q : Set (Vec d))

omit [NeZero d] in
/-- Gradient uniqueness from its pairing with every zero-trace gradient. -/
theorem twoform_gradient_eq_of_pairing {u v : V}
    (h : ∀ w : V, inner ℝ (gradient u) (gradient w) = inner ℝ (gradient v) (gradient w)) :
    gradient u = gradient v := by
  have he := h (u - v)
  have hz : inner ℝ (gradient u - gradient v) (gradient u - gradient v) = 0 := by
    simpa only [map_sub, inner_sub_left, he] using sub_eq_zero.mpr he
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

/-- For any representative yielding a Poisson current, its residual agrees
with the canonical gradient of the Poisson solution. -/
theorem twoform_poisson_gradient_of_current
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (lam : ℝ)
    {v psi : H10Function (Q : Set (Vec d))} {z : H} {current : CurrentWithDivergence Q}
    (h : isTwoLoadPoissonCurrent hg j lam v z psi current) :
    gradient (ofH10Function psi) = gradient (twoform_poisson hQ (twoform_streamMultiplier hg j hQ)
      lam (WithLp.toLp 2 (ofH10Function v, z))) := by
  apply twoform_gradient_eq_of_pairing
  intro w
  obtain ⟨test, rfl⟩ := killed_exists_h10_lift hQ w
  have ht := twoform_current_pairing current test
  rw [twoform_current_eq_of_poisson hg j hQ lam h, h.1, inner_add_left] at ht
  rw [twoform_poisson_spec]
  change _ = inner ℝ (lam • z) (toL2 (ofH10Function test)) - _
  exact eq_sub_of_add_eq' ht

/-- The bilinear energy as an inner product of two energy lifts. -/
theorem twoform_energy_inner (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) (p q : D) :
    inner ℝ (twoform_energyLift hQ K nu lam p) (twoform_energyLift hQ K nu lam q) =
      lam * inner ℝ (twoform_domainInclusion p) (twoform_domainInclusion q) +
        (nu.val * inner ℝ (gradient p.fst) (gradient q.fst) +
          nu.val⁻¹ * inner ℝ (gradient (twoform_poisson hQ K lam p))
            (gradient (twoform_poisson hQ K lam q))) := by
  change inner ℝ (twoform_energyEmbedding hQ K nu lam p) (twoform_energyEmbedding hQ K nu lam q) = _
  simp only [twoform_energyEmbedding_apply, WithLp.prod_inner_apply,
    WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, Real.mul_self_sqrt hlam.le, mul_add, Real.mul_self_sqrt nu.property.le,
    Real.mul_self_sqrt (inv_nonneg.mpr nu.property.le)]

/-- The second coupled equation identifies the residual as the gradient of
the viscosity-scaled adjoint potential. -/
theorem twoform_poisson_gradient_of_second (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam)
    (F : P) (v h : V)
    (hh : ∀ w : V, lam * inner ℝ (toL2 h) (toL2 w) +
      inner ℝ (nu.val • gradient h + K (gradient v)) (gradient w) = inner ℝ F.snd (toL2 w)) :
    gradient (twoform_poisson hQ K lam (WithLp.toLp 2 (v, lam⁻¹ • F.snd - toL2 h))) =
      gradient (nu.val • h) := by
  apply twoform_gradient_eq_of_pairing
  intro w
  have hscale : lam • (lam⁻¹ • F.snd - toL2 h) = F.snd - lam • toL2 h := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  rw [twoform_poisson_spec, WithLp.toLp_fst, WithLp.toLp_snd, hscale, map_smul,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have hw := hh w
  rw [inner_add_left, real_inner_smul_left] at hw
  linarith only [hw]

omit [NeZero d] in
/-- The scalar components of the two-load operator from the identities for
the sum and difference of the Sobolev potentials. -/
theorem twoform_operator_eq_of_coupled (lam : ℝ) (R S : H →L[ℝ] H) (F : P) (v h : V)
    (hp : toL2 v + toL2 h = R (F.fst + F.snd))
    (hm : toL2 v - toL2 h = S (F.fst - F.snd)) :
    twoLoadOperator lam R S F = twoform_domainInclusion (WithLp.toLp 2 (v, lam⁻¹ • F.snd - toL2 h)) := by
  rw [twoform_operator_apply, twoform_domainInclusion_apply, ← hp, ← hm]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have he₁ : toL2 v + toL2 h + (toL2 v - toL2 h) = (2 : ℝ) • toL2 v := by
    rw [two_smul]
    abel
  have he₂ : toL2 v + toL2 h - (toL2 v - toL2 h) = (2 : ℝ) • toL2 h := by
    rw [two_smul]
    abel
  rw [he₁, he₂, smul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, one_smul]

/-- Testing the first coupled equation and the Poisson equation gives the
first variation on the unweighted domain. -/
theorem twoform_euler
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (nu : {r : ℝ // 0 < r})
    (lam : ℝ) (hlam : 0 < lam) (F : P) (v h : V)
    (hv : ∀ w : V, lam * inner ℝ (toL2 v) (toL2 w) +
      inner ℝ (nu.val • gradient v +
        twoform_streamMultiplier hg j hQ (gradient h)) (gradient w) = inner ℝ F.fst (toL2 w))
    (q : D) :
    let K := twoform_streamMultiplier hg j hQ
    let p : D := WithLp.toLp 2 (v, lam⁻¹ • F.snd - toL2 h)
    lam * inner ℝ (twoform_domainInclusion p) (twoform_domainInclusion q) +
        (nu.val * inner ℝ (gradient v) (gradient q.fst) +
          inner ℝ (gradient h) (gradient (twoform_poisson hQ K lam q))) =
      inner ℝ F (twoform_domainInclusion q) := by
  intro K p
  have hs := twoform_poisson_spec hQ K lam q h
  have hskew := twoform_stream_skew hg j hQ (gradient q.fst) (gradient h)
  change inner ℝ (K (gradient q.fst)) (gradient h) = _ at hskew
  rw [real_inner_comm (gradient h), real_inner_smul_left,
    real_inner_comm (toL2 h), hskew, sub_neg_eq_add] at hs
  rw [twoform_domainInclusion_apply, twoform_domainInclusion_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
  change lam * (inner ℝ (toL2 v) (toL2 q.fst) +
    inner ℝ (lam⁻¹ • F.snd - toL2 h) q.snd) + _ = _
  rw [inner_sub_left, real_inner_smul_left, hs]
  have he := hv q.fst
  rw [inner_add_left, real_inner_smul_left] at he
  have hi : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
  simp only [mul_add, mul_sub, ← mul_assoc, hi, one_mul]
  linarith only [he]

/-- The adjoint of the energy inclusion sends the load to the coupled
solution in its energy norm. -/
theorem twoform_energyAdjoint_eq
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (nu : {r : ℝ // 0 < r})
    (lam : ℝ) (hlam : 0 < lam) (F : P) (v h : V)
    (hv : ∀ w : V, lam * inner ℝ (toL2 v) (toL2 w) +
      inner ℝ (nu.val • gradient v +
        twoform_streamMultiplier hg j hQ (gradient h)) (gradient w) = inner ℝ F.fst (toL2 w))
    (hh : ∀ w : V, lam * inner ℝ (toL2 h) (toL2 w) +
      inner ℝ (nu.val • gradient h +
        twoform_streamMultiplier hg j hQ (gradient v)) (gradient w) = inner ℝ F.snd (toL2 w)) :
    let K := twoform_streamMultiplier hg j hQ
    twoform_energyAdjoint hQ K nu lam hlam F =
      twoform_energyLift hQ K nu lam (WithLp.toLp 2 (v, lam⁻¹ • F.snd - toL2 h)) := by
  intro K
  let p : D := WithLp.toLp 2 (v, lam⁻¹ • F.snd - toL2 h)
  apply ext_inner_right ℝ
  intro W
  obtain ⟨q, rfl⟩ := twoform_energyLift_surjective hQ K nu lam W
  rw [twoform_energyAdjoint_inner, twoform_energyInclusion_lift hQ K nu lam hlam,
    twoform_energy_inner hQ K nu lam hlam, twoform_poisson_gradient_of_second hQ K nu lam hlam _ _ _ hh,
    map_smul, real_inner_smul_left, ← mul_assoc, inv_mul_cancel₀ nu.property.ne', one_mul]
  exact (twoform_euler hg j hQ nu lam hlam F v h hv q).symm

/-- The first representation on the two scalar (L^2) loads. -/
theorem twoform_viscous_operator_eq_comp_adjoint
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (M : ℕ+) (lam : ℝ) (hlam : 0 < lam) (nu : {r : ℝ // 0 < r})
    (R : ScalarL2 (triadicCube d M : Set (Vec d)) →L[ℝ] ScalarL2 (triadicCube d M : Set (Vec d)))
    (hR : isViscousKilledOperator hg j M lam hlam.le nu R) :
    let hQ := twoform_triadic_domain (d := d) M
    let K := twoform_streamMultiplier (Q := triadicCube d M) hg j hQ
    twoLoadOperator lam R R.adjoint = twoform_energyOperator hQ K nu lam hlam := by
  intro hQ K
  ext F : 1
  obtain ⟨v, h, hp, hm, hw⟩ := twoform_coupled_solutions hg j M lam hlam nu R hR F
  have he := twoform_energyAdjoint_eq hg j hQ nu lam hlam F v h (fun w => (hw w).1) (fun w => (hw w).2)
  change twoLoadOperator lam R R.adjoint F = twoform_energyInclusion hQ K nu lam (twoform_energyAdjoint hQ K nu lam hlam F)
  rw [he, twoform_energyInclusion_lift hQ K nu lam hlam]
  exact twoform_operator_eq_of_coupled (Q := triadicCube d M) lam R R.adjoint F v h hp hm

end SpontaneousStochasticity.Twoform
