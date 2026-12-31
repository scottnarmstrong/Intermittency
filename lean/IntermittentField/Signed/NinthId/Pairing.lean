module

public import IntermittentField.Signed.Ninth.Defs
public import IntermittentField.Signed.Rep.Conv
import IntermittentField.Signed.Top.Ibp
import IntermittentField.Signed.Rep.Linear
import IntermittentField.Inviscid.Cells.Mean
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-!
# Identification of `T_{A_*} e`: the pairing of `𝟙_D J^ν_0 e eᵀ` with a test supported in `A_*`

`sections/07-inviscid.tex:297-299`. For a test function `φ` supported in `A_*` the pairing `cnlim_L` of the test
`φ e_j ⊗ e_i` is the pairing `⟨Ψ, 𝟙_D J^ν_0⟩` with `Ψ_{ik} = δ_{i i₀} e_j e_k φ` (`cnid_L_eq_funPairing`), and the
limit pairing `signedGradientPairing` of `Ψ` is `-e_j ∫ u⁰_0[e] ∂_{i₀} φ` (`cnid_signedGradientPairing_eq`), when
`u⁰_0` is linear in `ξ`.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix

namespace IntermittentField

variable {d : ℕ}

local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

/-- The test matrix `Ψ_{ik} = δ_{i i₀} e_j e_k φ`. -/
noncomputable def cnid_testMatrix (e : Vec d) (i₀ j : Fin d) (φ : TF d) : CnTest d :=
  fun i k ↦ if i = i₀ then (e j * e k) • φ else 0

private theorem cnid_testMatrix_apply (e : Vec d) (i₀ j i k : Fin d) (φ : TF d) (x : EuclideanSpace ℝ (Fin d)) :
    cnid_testMatrix e i₀ j φ i k x = if i = i₀ then (e j * e k) * φ x else 0 := by
  unfold cnid_testMatrix
  split_ifs <;> rfl

private theorem cnid_single_single_apply (i₀ j i k : Fin d) (φ : TF d) (x : EuclideanSpace ℝ (Fin d)) :
    (Pi.single i₀ (Pi.single j φ) : Fin d → Fin d → TF d) i k x = if i = i₀ ∧ k = j then φ x else 0 := by
  by_cases h : i = i₀ <;> by_cases h' : k = j <;> simp [h, h']

/-- `cnlim_L` of the test `φ` in the entry `(i₀, j)` is the pairing of `𝟙_D J^ν_0` with `cnid_testMatrix`,
for `φ` supported in `A_*`. -/
theorem cnid_L_eq_funPairing [NeZero d] (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (i₀ j : Fin d) {φ : TF d} (hφ : tsupport φ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)) :
    cnlim_L e ν ω (Pi.single i₀ (Pi.single j φ)) =
      MatrixChaos.funPairing (MatrixChaos.testMatrix (cnid_testMatrix e i₀ j φ))
        (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix ν.2 0 ω) (WithLp.ofLp x)) := by
  unfold cnlim_L MatrixChaos.funPairing
  congr 1
  funext x
  simp only [MatrixChaos.frob_eq_sum_entries, MatrixChaos.testMatrix, Matrix.of_apply,
    cnid_testMatrix_apply, cnid_single_single_apply, Matrix.vecMulVec_apply]
  by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) (-2)
  · have hD : WithLp.ofLp x ∈ cube (0 : Vec d) 0 := ivcells_cube_two_subset hx
    simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hD]
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single i₀ (fun b _ hb ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hb]) (by simp),
      Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp only [and_self, ite_true]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · have : φ x = 0 := by
      by_contra h
      exact hx (hφ (subset_tsupport _ h))
    simp [Set.indicator_of_notMem hx, this]

/-- The partial derivative of a test function is continuous with compact support. -/
theorem cnid_fderiv_cont (φ : TF d) (i : Fin d) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (fun y ↦ φ y) x (EuclideanSpace.single i 1)) ∧
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun y ↦ φ y) x (EuclideanSpace.single i 1)) :=
  ⟨(φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const,
    φ.hasCompactSupport.fderiv_apply ℝ _⟩

/-- **The limit pairing**: for `u⁰_0` linear in `ξ` and `φ` supported in `A_*`,
`⟨Ψ, 𝟙_D J⁰_0⟩ = -e_j ∫ u⁰_0[e] ∂_{i₀} φ` for `Ψ = cnid_testMatrix`. -/
theorem cnid_signedGradientPairing_eq [NeZero d] (e : Vec d) (ω : ℤ → ShellField d)
    (hlin : ∀ ξ : Vec d, inviscidSolution 0 ξ ω = ∑ k, ξ k • inviscidSolution 0 (Pi.single k 1) ω)
    (i₀ j : Fin d) {φ : TF d} (hφ : tsupport φ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)) :
    signedGradientPairing ω (MatrixChaos.testMatrix (cnid_testMatrix e i₀ j φ)) =
      -(e j * ∫ x : EuclideanSpace ℝ (Fin d), inviscidSolution 0 e ω (WithLp.ofLp x) *
        fderiv ℝ (fun y ↦ φ y) x (EuclideanSpace.single i₀ 1)) := by
  obtain ⟨hdc, hdcs⟩ := cnid_fderiv_cont φ i₀
  set dφ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ fderiv ℝ (fun y ↦ φ y) x (EuclideanSpace.single i₀ 1)
    with hdφ
  let w : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun k x ↦
    inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) - vecDot (Pi.single k 1 : Vec d) (WithLp.ofLp x)
  have hw : ∀ k, Continuous (w k) := fun k ↦ (sgrep_hasCompactSupport (Pi.single k 1) ω).1
  have hwi : ∀ k, Integrable fun x ↦ w k x * dφ x := fun k ↦
    ((hw k).mul hdc).integrable_of_hasCompactSupport hdcs.mul_left
  have hu : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ inviscidSolution 0 e ω (WithLp.ofLp x) :=
    (sgrep_inviscidSolution_spec 0 e ω).1.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).continuous
  have hℓ : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ vecDot e (WithLp.ofLp x) := by
    unfold vecDot; fun_prop
  have hui : Integrable fun x ↦ inviscidSolution 0 e ω (WithLp.ofLp x) * dφ x :=
    (hu.mul hdc).integrable_of_hasCompactSupport hdcs.mul_left
  have hℓi : Integrable fun x ↦ vecDot e (WithLp.ofLp x) * dφ x :=
    (hℓ.mul hdc).integrable_of_hasCompactSupport hdcs.mul_left
  -- the derivative term
  have h1 : ∀ i k : Fin d, ∫ x, w k x * fderiv ℝ (fun y ↦ MatrixChaos.testMatrix (cnid_testMatrix e i₀ j φ) y i k)
      x (EuclideanSpace.single i 1) = if i = i₀ then (e j * e k) * ∫ x, w k x * dφ x else 0 := by
    intro i k
    by_cases hi : i = i₀
    · subst hi
      simp only [MatrixChaos.testMatrix, Matrix.of_apply, cnid_testMatrix_apply, ite_true]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have : fderiv ℝ (fun y ↦ (e j * e k) * φ y) x = (e j * e k) • fderiv ℝ (fun y ↦ φ y) x :=
        fderiv_const_mul (φ.contDiff.differentiable (by simp) x) _
      simp only [this, hdφ, _root_.smul_apply, smul_eq_mul]
      ring
    · simp [MatrixChaos.testMatrix, cnid_testMatrix_apply, hi]
  have h2 : ∀ k : Fin d, ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0,
      MatrixChaos.testMatrix (cnid_testMatrix e i₀ j φ) x k k = if k = i₀ then (e j * e k) * ∫ x, φ x else 0 := by
    intro k
    simp only [MatrixChaos.testMatrix, Matrix.of_apply, cnid_testMatrix_apply]
    split_ifs with hk
    · rw [← integral_const_mul]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have : φ x = 0 := by
        by_contra h
        exact hx (ivcells_cube_two_subset (hφ (subset_tsupport _ h)))
      simp [this]
    · simp
  have h1' : ∀ i k : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), (inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) -
      vecDot (Pi.single k 1 : Vec d) (WithLp.ofLp x)) *
        fderiv ℝ (fun y ↦ MatrixChaos.testMatrix (cnid_testMatrix e i₀ j φ) y i k) x
          (EuclideanSpace.single i 1) = if i = i₀ then (e j * e k) * ∫ x, w k x * dφ x else 0 := h1
  have hW : ∀ x : EuclideanSpace ℝ (Fin d), inviscidSolution 0 e ω (WithLp.ofLp x) -
      vecDot e (WithLp.ofLp x) = ∑ k, e k * w k x := fun x ↦ by
    rw [hlin e]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp [vecDot, Pi.single_apply]
  have hA : ∑ k, e k * ∫ x, w k x * dφ x = (∫ x, inviscidSolution 0 e ω (WithLp.ofLp x) * dφ x) +
      e i₀ * ∫ x, φ x := by
    have : ∑ k, e k * ∫ x, w k x * dφ x = ∫ x, ∑ k, e k * (w k x * dφ x) := by
      rw [integral_finsetSum _ fun k _ ↦ (hwi k).const_mul _]
      exact Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
    rw [this]
    have e2 : ∀ x, ∑ k, e k * (w k x * dφ x) = inviscidSolution 0 e ω (WithLp.ofLp x) * dφ x -
        vecDot e (WithLp.ofLp x) * dφ x := fun x ↦ by
      rw [← sub_mul, hW x, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [e2]
    rw [integral_sub hui hℓi, sgtop_integral_vecDot_fderiv e φ i₀]
    ring
  unfold signedGradientPairing
  simp only [h1', h2]
  simp only [apply_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_neg_distrib, neg_zero,
    Finset.sum_const_zero, Finset.sum_ite_irrel]
  have : ∑ k, e j * e k * ∫ x, w k x * dφ x = e j * ∑ k, e k * ∫ x, w k x * dφ x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [this, hA]
  ring

end IntermittentField
