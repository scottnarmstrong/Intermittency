module

public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.AlphaShiftedWeakSolution
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.PartDomainTransport
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationCarrier
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Perturbation bounds for scalar Dirichlet forms on a bounded domain -/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form Homogenization MeasureTheory Set ZeroTraceSobolev
open scoped Matrix.Norms.Elementwise RealInnerProductSpace

variable {d : ℕ} {Q : Set (Vec d)}

private noncomputable def matrixAction (d : ℕ) :
    Mat d →L[ℝ] (HilbertVec d →L[ℝ] HilbertVec d) := by
  let L : Mat d →ₗ[ℝ] (HilbertVec d →L[ℝ] HilbertVec d) :=
    { toFun := HilbertVec.applyMat
      map_add' := fun a b => by
        apply ContinuousLinearMap.ext
        intro x
        simp only [HilbertVec.applyMat_apply, add_matVecMul, add_apply]
        exact map_add (HilbertVec.continuousLinearEquivVec d).symm _ _
      map_smul' := fun c a => by
        apply ContinuousLinearMap.ext
        intro x
        simp only [HilbertVec.applyMat_apply, smul_matVecMul, smul_apply, RingHom.id_apply]
        exact map_smul (HilbertVec.continuousLinearEquivVec d).symm _ _ }
  exact ⟨L, L.continuous_of_finiteDimensional⟩

private theorem matrixAction_apply (a : Mat d) : matrixAction d a = HilbertVec.applyMat a :=
  rfl

private theorem cube_pairing_eq_operator_inner {a : CoeffField d} {nu Λ : ℝ}
    (h : IsEllipticFieldOn nu Λ Q a) (F G : HilbertVectorL2 Q) :
    coefficientPairing a Q F G = inner ℝ (hilbertCoeffOperator h F) G := by
  rw [coefficientPairing_eq_integral_inner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_hilbertCoeffOperator_apply h F] with x hx
  rw [hx]

private theorem cube_operator_diff_bound {a b : CoeffField d} {nu₁ nu₂ Λ₁ Λ₂ : ℝ}
    (ha : IsEllipticFieldOn nu₁ Λ₁ Q a) (hb : IsEllipticFieldOn nu₂ Λ₂ Q b)
    {C c : ℝ} (hC : 0 ≤ C) (hmat : ∀ M, ‖matrixAction d M‖ ≤ C * ‖M‖)
    (hab : ∀ x ∈ Q, ‖a x - b x‖ ≤ c) (F : HilbertVectorL2 Q) :
    ‖hilbertCoeffOperator ha F - hilbertCoeffOperator hb F‖ ≤ C * c * ‖F‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (hilbertCoeffOperator ha F) (hilbertCoeffOperator hb F),
    ae_hilbertCoeffOperator_apply ha F, ae_hilbertCoeffOperator_apply hb F,
    ae_restrict_mem (measurableSet_of_isEllipticFieldOn ha)] with x hx hxa hxb hxQ
  rw [hx, Pi.sub_apply, hxa, hxb, ← matrixAction_apply, ← matrixAction_apply,
    ← sub_apply, ← map_sub]
  exact ((matrixAction d (a x - b x)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right
      ((hmat _).trans (mul_le_mul_of_nonneg_left (hab x hxQ) hC)) (norm_nonneg _))

private theorem cube_norm_gradient_le (u : ZeroTraceSobolev Q) : ‖gradient u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ZeroTraceSobolev.norm_sq_eq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The form is Lipschitz in the supremum distance of its coefficient fields on
the domain. The common mass term cancels, including at zero shift. -/
theorem viscousCube_shiftedBilin_sub_norm_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Q : Set (Vec d)} {a b : CoeffField d} {nu₁ nu₂ Λ₁ Λ₂ : ℝ}
      (ha : IsEllipticFieldOn nu₁ Λ₁ Q a) (hb : IsEllipticFieldOn nu₂ Λ₂ Q b)
      {c : ℝ}, 0 ≤ c → (∀ x ∈ Q, ‖a x - b x‖ ≤ c) → ∀ lam : ℝ,
      ‖shiftedBilin ha lam - shiftedBilin hb lam‖ ≤ C * c := by
  obtain ⟨C, hC, hmat⟩ := SemilinearMapClass.bound_of_continuous (matrixAction d)
    (matrixAction d).continuous
  refine ⟨C, hC.le, ?_⟩
  intro Q a b nu₁ nu₂ Λ₁ Λ₂ ha hb c hc hab lam
  have hc' : 0 ≤ C * c := mul_nonneg hC.le hc
  apply ContinuousLinearMap.opNorm_le_bound _ hc'
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc' (norm_nonneg _))
  intro v
  simp only [sub_apply, shiftedBilin_apply, add_sub_add_left_eq_sub]
  rw [cube_pairing_eq_operator_inner ha, cube_pairing_eq_operator_inner hb, ← inner_sub_left]
  calc
    _ ≤ ‖hilbertCoeffOperator ha (gradient u) - hilbertCoeffOperator hb (gradient u)‖ *
        ‖gradient v‖ := abs_real_inner_le_norm _ _
    _ ≤ C * c * ‖u‖ * ‖v‖ :=
      mul_le_mul
        ((cube_operator_diff_bound ha hb hC.le hmat hab (gradient u)).trans
          (mul_le_mul_of_nonneg_left (cube_norm_gradient_le u) hc'))
        (cube_norm_gradient_le v) (norm_nonneg _) (by positivity)

/-- Poincaré's inequality makes the form coercive in the full graph norm, with
a constant proportional to the positive viscosity for every nonnegative shift. -/
theorem viscousCube_shiftedBilin_coercive_bound [NeZero d] (hQ : IsOpenBoundedConvexDomain Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : CoeffField d} {nu Λ lam : ℝ},
      0 < nu → 0 ≤ lam → ∀ (h : IsEllipticFieldOn nu Λ Q a) (u : ZeroTraceSobolev Q),
      (nu / C) * ‖u‖ * ‖u‖ ≤ shiftedBilin h lam u u := by
  obtain ⟨P, hP, hpoi⟩ := ZeroTraceSobolev.exists_poincare_constant hQ
  refine ⟨P ^ 2 + 1, by positivity, ?_⟩
  intro a nu Λ lam hnu hlam h u
  have hnorm : ‖u‖ ^ 2 ≤ (P ^ 2 + 1) * ‖gradient u‖ ^ 2 := by
    have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hP (norm_nonneg _))).mpr (hpoi u)
    rw [ZeroTraceSobolev.norm_sq_eq]
    calc
      _ ≤ (P * ‖gradient u‖) ^ 2 + ‖gradient u‖ ^ 2 := add_le_add_left hs _
      _ = _ := by ring
  have henergy := mul_norm_gradient_sq_le_coefficientPairing h u
  have hmass : 0 ≤ lam * inner ℝ (toL2 u) (toL2 u) := mul_nonneg hlam (real_inner_self_nonneg)
  rw [mul_assoc, ← pow_two, shiftedBilin_apply]
  calc
    _ ≤ (nu / (P ^ 2 + 1)) * ((P ^ 2 + 1) * ‖gradient u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = nu * ‖gradient u‖ ^ 2 := by field_simp
    _ ≤ _ := henergy.trans (le_add_of_nonneg_left hmass)

end SpontaneousStochasticity.Viscous
