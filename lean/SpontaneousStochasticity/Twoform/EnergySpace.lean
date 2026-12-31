module

public import SpontaneousStochasticity.Twoform.Poisson
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # The Hilbert space of the two-load energy -/

public section

namespace SpontaneousStochasticity.Twoform

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent TopologicalSpace
open ZeroTraceSobolev Interfaces.Twoform
open scoped ENNReal NNReal

variable {d : ℕ} [NeZero d] {gamma : ℝ} {Q : Opens (Vec d)}

local notation "V" => ZeroTraceSobolev (Q : Set (Vec d))
local notation "H" => ScalarL2 (Q : Set (Vec d))
local notation "G" => HilbertVectorL2 (Q : Set (Vec d))
local notation "D" => TwoformDomain (Q : Set (Vec d))
local notation "P" => LoadPair (Q : Set (Vec d))
local notation "W" => WithLp 2 (G × G)
local notation "E" => WithLp 2 (P × W)

omit [NeZero d] in
/-- The diagonal inclusion from the unweighted domain to the two scalar loads. -/
noncomputable def twoform_domainInclusion : D →L[ℝ] P :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
    ((toL2.comp (WithLp.fstL 2 ℝ V H)).prod (WithLp.sndL 2 ℝ V H))

omit [NeZero d] in
theorem twoform_domainInclusion_apply (p : D) :
    twoform_domainInclusion p = WithLp.toLp 2 (toL2 p.fst, p.snd) := by
  simp only [twoform_domainInclusion, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    WithLp.fstL_apply, WithLp.sndL_apply]
  rfl

omit [NeZero d] in
theorem twoform_domainInclusion_norm_sq (p : D) :
    ‖twoform_domainInclusion p‖ ^ 2 = ‖toL2 p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := by
  rw [twoform_domainInclusion_apply, WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- The energy embeds as the graph of the two weighted gradients over the
weighted potential and source. -/
noncomputable def twoform_energyEmbedding (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (nu : {r : ℝ // 0 < r}) (lam : ℝ) : D →L[ℝ] E :=
  let gradV := Real.sqrt nu.val • (gradient.comp (WithLp.fstL 2 ℝ V H))
  let gradP := Real.sqrt nu.val⁻¹ • (gradient.comp (twoform_poisson hQ K lam))
  let gradients := (WithLp.prodContinuousLinearEquiv 2 ℝ G G).symm.toContinuousLinearMap.comp
    (gradV.prod gradP)
  (WithLp.prodContinuousLinearEquiv 2 ℝ P W).symm.toContinuousLinearMap.comp
    ((Real.sqrt lam • twoform_domainInclusion).prod gradients)

theorem twoform_energyEmbedding_apply (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (nu : {r : ℝ // 0 < r}) (lam : ℝ) (p : D) :
    twoform_energyEmbedding hQ K nu lam p = WithLp.toLp 2
      (Real.sqrt lam • twoform_domainInclusion p, WithLp.toLp 2
        (Real.sqrt nu.val • gradient p.fst,
          Real.sqrt nu.val⁻¹ • gradient (twoform_poisson hQ K lam p))) := by
  simp only [twoform_energyEmbedding, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    smul_apply, WithLp.fstL_apply]
  rfl

theorem twoform_energyEmbedding_norm_sq (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) (p : D) :
    ‖twoform_energyEmbedding hQ K nu lam p‖ ^ 2 =
      lam * ‖twoform_domainInclusion p‖ ^ 2 + (nu.val * ‖gradient p.fst‖ ^ 2 +
        nu.val⁻¹ * ‖gradient (twoform_poisson hQ K lam p)‖ ^ 2) := by
  simp only [twoform_energyEmbedding_apply, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.toLp_fst, WithLp.toLp_snd, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hlam.le, Real.sq_sqrt nu.property.le,
    Real.sq_sqrt (inv_nonneg.mpr nu.property.le)]

private theorem twoform_energyEmbedding_lower (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) (p : D) :
    Real.sqrt (min lam nu.val) * ‖p‖ ≤ ‖twoform_energyEmbedding hQ K nu lam p‖ := by
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt (le_min hlam.le nu.property.le), twoform_energyEmbedding_norm_sq _ _ _ _ hlam,
    WithLp.prod_norm_sq_eq_of_L2 p, ZeroTraceSobolev.norm_sq_eq, twoform_domainInclusion_norm_sq]
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left lam nu.val) (sq_nonneg ‖toL2 p.fst‖)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_left lam nu.val) (sq_nonneg ‖p.snd‖)
  have h₃ := mul_le_mul_of_nonneg_right (min_le_right lam nu.val) (sq_nonneg ‖gradient p.fst‖)
  have h₄ := mul_nonneg (inv_nonneg.mpr nu.property.le)
    (sq_nonneg ‖gradient (twoform_poisson hQ K lam p)‖)
  simp only [mul_add]
  linarith only [h₁, h₂, h₃, h₄]

/-- The range of the energy embedding carries the inner product of the
weighted form, with both scalar loads in their original (L^2) carrier. -/
@[expose] noncomputable def twoform_energySpace
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (K : G →L[ℝ] G)
    (nu : {r : ℝ // 0 < r}) (lam : ℝ) : Submodule ℝ E :=
  LinearMap.range (twoform_energyEmbedding hQ K nu lam).toLinearMap

theorem twoform_energySpace_closed (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) :
    IsClosed (twoform_energySpace hQ K nu lam : Set E) := by
  let T := twoform_energyEmbedding hQ K nu lam
  have hc : 0 < Real.sqrt (min lam nu.val) := Real.sqrt_pos.2 (lt_min hlam nu.property)
  let c : ℝ≥0 := ⟨(Real.sqrt (min lam nu.val))⁻¹, inv_nonneg.mpr hc.le⟩
  have hanti : AntilipschitzWith c T := T.antilipschitz_of_bound fun p => by
    change ‖p‖ ≤ (Real.sqrt (min lam nu.val))⁻¹ * ‖T p‖
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hc).2 (by simpa only [mul_comm] using
      twoform_energyEmbedding_lower hQ K nu lam hlam p)
  exact hanti.isClosed_range T.uniformContinuous

/-- Completeness of the positive-viscosity energy domain. -/
theorem twoform_energySpace_complete (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) :
    CompleteSpace (twoform_energySpace hQ K nu lam) :=
  (twoform_energySpace_closed hQ K nu lam hlam).isComplete.completeSpace_coe

/-- Inclusion of the form domain (J) into the pair of unweighted scalar
(L^2) spaces. -/
noncomputable def twoform_energyInclusion
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (K : G →L[ℝ] G)
    (nu : {r : ℝ // 0 < r}) (lam : ℝ) :
    twoform_energySpace hQ K nu lam →L[ℝ] P :=
  (Real.sqrt lam)⁻¹ • (WithLp.fstL 2 ℝ P W).comp (twoform_energySpace hQ K nu lam).subtypeL

/-- Regard an unweighted form-domain element as an element of the energy graph. -/
@[expose] noncomputable def twoform_energyLift
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (K : G →L[ℝ] G)
    (nu : {r : ℝ // 0 < r}) (lam : ℝ) (p : D) : twoform_energySpace hQ K nu lam :=
  ⟨twoform_energyEmbedding hQ K nu lam p, ⟨p, rfl⟩⟩

theorem twoform_energyInclusion_lift
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (K : G →L[ℝ] G)
    (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) (p : D) :
    twoform_energyInclusion hQ K nu lam (twoform_energyLift hQ K nu lam p) =
      twoform_domainInclusion p := by
  have hs := (Real.sqrt_pos.mpr hlam).ne'
  simp only [twoform_energyInclusion, smul_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, WithLp.fstL_apply, twoform_energyLift, twoform_energyEmbedding_apply,
    WithLp.toLp_fst, smul_smul, inv_mul_cancel₀ hs, one_smul]

theorem twoform_energyLift_surjective
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (K : G →L[ℝ] G)
    (nu : {r : ℝ // 0 < r}) (lam : ℝ) :
    Function.Surjective (twoform_energyLift hQ K nu lam) := by
  rintro ⟨_, p, rfl⟩
  exact ⟨p, rfl⟩

theorem twoform_energyLift_norm_sq (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))
    (K : G →L[ℝ] G) (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) (p : D) :
    ‖twoform_energyLift hQ K nu lam p‖ ^ 2 =
      lam * ‖twoform_domainInclusion p‖ ^ 2 + (nu.val * ‖gradient p.fst‖ ^ 2 +
        nu.val⁻¹ * ‖gradient (twoform_poisson hQ K lam p)‖ ^ 2) :=
  twoform_energyEmbedding_norm_sq hQ K nu lam hlam p

omit [NeZero d] in
theorem twoform_triadic_domain (M : ℕ+) :
    IsOpenBoundedConvexDomain (triadicCube d M : Set (Vec d)) :=
  killed_openCube_domain 0 ((3 : ℝ) ^ M.val)

end SpontaneousStochasticity.Twoform
