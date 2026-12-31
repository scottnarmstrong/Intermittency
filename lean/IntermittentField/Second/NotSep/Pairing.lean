module

public import IntermittentField.Frozen.Defs.signedGradientPairing
public import MatrixChaos.Frozen.Defs.jacobian
import IntermittentField.Exponents.Projections.Face
import MatrixChaos.Composition.Signed.Ibp.Bridge

/-! # Theorem 3.15(d)(1): the signed gradient pairing kills divergence-free tests

For every realization `ω`, `⟨𝟙_D J⁰₀, w eᵀ⟩ = 0` for every divergence-free `w ∈ C_c^∞` supported in
`D = □_0` (`01-statements.tex:451-454`). -/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix

namespace IntermittentField.NotSep

variable {d : ℕ}

section Divergence

variable {w : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}

private theorem fderiv_coord (hw : ContDiff ℝ (⊤ : ℕ∞) w) (i : Fin d)
    (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ w y i) x v = fderiv ℝ w x v i := by
  have := hasFDerivAt_pi'.1 ((hw.differentiable (by simp)) x).hasFDerivAt i
  simp [this.fderiv]

private theorem contDiff_coord (hw : ContDiff ℝ (⊤ : ℕ∞) w) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ w y i) := contDiff_pi.1 hw i

variable [NeZero d]

/-- For every realization `ω`, the pairing with `w eᵀ` vanishes when `w` is a divergence-free
test field supported in `D`: `⟨𝟙_D J⁰₀, w eᵀ⟩ = 0`. -/
theorem signedGradientPairing_vecMulVec_eq_zero (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hc : HasCompactSupport w) (hs : tsupport w ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0)
    (hdiv : ∀ x, (MatrixChaos.jacobian w x).trace = 0) (ω : ℤ → ShellField d) (e : Fin d → ℝ) :
    signedGradientPairing ω (fun x ↦ Matrix.vecMulVec (w x) e) = 0 := by
  have hgc : ∀ i, HasCompactSupport (fun y ↦ w y i) := fun i ↦
    hc.comp_left (g := fun v : Fin d → ℝ ↦ v i) rfl
  have h1 : ∀ i k x, fderiv ℝ (fun y ↦ Matrix.vecMulVec (w y) e i k) x (EuclideanSpace.single i 1)
      = fderiv ℝ w x (EuclideanSpace.single i 1) i * e k := by
    intro i k x
    simp only [Matrix.vecMulVec_apply]
    rw [fderiv_mul_const ((contDiff_coord hw i).differentiable (by simp) x),
      _root_.smul_apply, fderiv_coord hw, smul_eq_mul, mul_comm]
  have hG : ∀ k, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) -
        vecDot (Pi.single k 1) (WithLp.ofLp x)) := fun k ↦ by
    refine ((continuous_inviscidSolution 0 _ ω).comp (PiLp.continuous_ofLp 2 _)).sub ?_
    unfold vecDot
    fun_prop
  have hJc : ∀ i, Continuous (fun x ↦ fderiv ℝ w x (EuclideanSpace.single i 1) i) := fun i ↦
    (continuous_apply i).comp ((hw.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hJs : ∀ i, HasCompactSupport (fun x ↦ fderiv ℝ w x (EuclideanSpace.single i 1) i) := fun i ↦
    ((hc.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) ↦
      L (EuclideanSpace.single i 1) i) (by simp))
  have hI : ∀ k i, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) -
        vecDot (Pi.single k 1) (WithLp.ofLp x)) *
      (fderiv ℝ w x (EuclideanSpace.single i 1) i * e k)) := fun k i ↦
    ((hG k).mul ((hJc i).mul_const _)).integrable_of_hasCompactSupport
      (by
        have h : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) ↦
            fderiv ℝ w x (EuclideanSpace.single i 1) i * e k) := (hJs i).mul_right
        exact h.mul_left)
  have hA : ∀ k, ∑ i, ∫ x, (inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) -
        vecDot (Pi.single k 1) (WithLp.ofLp x)) *
      (fderiv ℝ w x (EuclideanSpace.single i 1) i * e k) = 0 := fun k ↦ by
    rw [← integral_finsetSum _ fun i _ ↦ hI k i]
    have : ∀ x : EuclideanSpace ℝ (Fin d), ∑ i, (inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) -
        vecDot (Pi.single k 1) (WithLp.ofLp x)) *
      (fderiv ℝ w x (EuclideanSpace.single i 1) i * e k) = 0 := fun x ↦ by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      have := hdiv x
      simp only [Matrix.trace, MatrixChaos.jacobian, Matrix.diag_apply, Matrix.of_apply] at this
      simp [this]
    simp [this]
  have hB : ∑ k, ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0, Matrix.vecMulVec (w x) e k k = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hY : ∀ x : EuclideanSpace ℝ (Fin d), MatrixChaos.jacobian WithLp.ofLp x = 1 := fun x ↦ by
      ext i j
      rw [MatrixChaos.jacobian, Matrix.of_apply, (PiLp.hasFDerivAt_ofLp (𝕜 := ℝ) 2 x).fderiv]
      simp [Matrix.one_apply]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp only [Matrix.vecMulVec_apply]
      have h0 : ∫ x, w x k = 0 := by
        simpa only [hY, Matrix.transpose_one, Matrix.one_mulVec, dotProduct_single, mul_one] using
          MatrixChaos.integral_dotProduct_jacobian_transpose_eq_zero (Y := WithLp.ofLp)
            (PiLp.contDiff_ofLp (𝕜 := ℝ)) (hw.of_le (by simp)) hc hdiv (Pi.single k 1)
      rw [integral_mul_const, h0, zero_mul]
    · intro x hx
      have : w x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hs h)
      simp [this]
  unfold signedGradientPairing
  simp only [h1, hB, add_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [Finset.sum_neg_distrib, hA k, neg_zero]
