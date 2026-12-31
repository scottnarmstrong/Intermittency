module

public import IntermittentField.Exponents.Replacement.Identity
import AnomalousScaling.TwoLevel.Defs.Skew
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.Exports.HarmonicP3

/-!
# The flux of a constant skew matrix vanishes

Step 2 of the proof of Lemma 8.3 with a skew shift `H_α` per cube (`sections/03-moments.tex:41`): for a
constant antisymmetric `H`, a smooth cutoff `η` with compact support in `D`, `u, v ∈ H¹(D)` and
`w = u - v ∈ H¹₀(D)`,
`∫_D ∇η · H [(v - c)∇u + (w - c')∇v] = 0`.
This is `∇η · H ∇φ` for `φ = uv - ½v² - cu - c'v`, but no product rule is needed: the pairing
`∫ (H∇u)·∇ψ` vanishes for every `ψ ∈ H¹₀(D)` (`AnomalousScaling.TwoLevel.two_skew`, for constant `H`),
and is applied to `ψ = η(v - c)` and `ψ = η(w - c')`.
-/

public section

open MeasureTheory Homogenization

namespace IntermittentField

variable {d : ℕ}

/-- For a constant antisymmetric matrix, `∫_D (H∇φ)·∇ψ = 0` for `φ ∈ H¹(D)` and `ψ ∈ H¹₀(D)`. -/
private theorem exrepl_skew_pairing {D : Set (Vec d)} (hD : IsOpenBoundedConvexDomain D) {H : Mat d}
    (hH : matTranspose H = -H) (φ : H1Function D) (ψ : H10Function D) :
    ∫ p in D, vecDot (matVecMul H (φ.grad p)) (ψ.toH1Function.grad p) = 0 := by
  have h := AnomalousScaling.TwoLevel.two_skew hD (K := fun _ ↦ H) (fun i j ↦ contDiff_const)
    (fun _ ↦ hH) φ 0 ψ
  have hz : ∀ p, DivergenceFormProcess.Decay.skewFieldDiv (fun _ : Vec d ↦ H) p = 0 := fun p ↦ by
    funext j
    simp [DivergenceFormProcess.Decay.skewFieldDiv, euclideanCoordDeriv]
  simp [h, hz, vecDot_zero_left]

/-- A constant antisymmetric matrix has vanishing quadratic form and polarization. -/
private theorem exrepl_skew_polar {H : Mat d} (hH : matTranspose H = -H) (x y : Vec d) :
    vecDot x (matVecMul H y) + vecDot y (matVecMul H x) = 0 := by
  have hs : symmPart H = (0 : ℝ) • (1 : Mat d) := by
    have := AnomalousScaling.FirstOrder.foSymmPart_sub (A := H) hH
    rw [sub_self] at this
    rw [← this]
    ext i j
    simp [symmPart]
  simpa using exrepl_polar hs x y

/-- **The flux of a constant skew matrix vanishes**: for `w = u - v ∈ H¹₀(D)` and a smooth cutoff `η`
with compact support in `D`, `∫_D ∇η · H [(v - c)∇u + (w - c')∇v] = 0`. -/
theorem exrepl_skew_flux_zero {D : Set (Vec d)} (hD : IsOpenBoundedConvexDomain D) {H : Mat d}
    (hH : matTranspose H = -H) {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (hηD : tsupport η ⊆ D) (u v : H1Function D) (w : H10Function D)
    (hw : w.toH1Function = u - v) (c c' : ℝ) :
    ∫ p in D, vecDot (exreplGrad η p)
      ((v p - c) • matVecMul H (u.grad p) + (w p - c') • matVecMul H (v.grad p)) = 0 := by
  have hfin : IsFiniteMeasure (volume.restrict D) := hD.isBoundedDomain.isFiniteMeasure_restrict_volume
  have hfinc : IsFiniteMeasureOnCompacts (volume.restrict D) := inferInstance
  let cst : ℝ → H1Function D := fun c ↦
    H1Function.ofContDiffOnIsOpenBoundedConvexDomain hD (contDiff_const (c := c))
  have hcst : ∀ c p, (cst c) p = c := fun c p ↦ rfl
  have hcg : ∀ c p, (cst c).grad p = 0 := fun c p ↦ by
    funext i
    change fderiv ℝ (fun _ : Vec d ↦ c) p (basisVec i) = 0
    simp
  let v1 : H1Function D := v - cst c
  let w1 : H1Function D := w.toH1Function - cst c'
  have hv1 : ∀ p, v1 p = v p - c := fun p ↦ by
    rw [H1Function.sub_toFun]
    exact congrArg _ (hcst c p)
  have hw1 : ∀ p, w1 p = w p - c' := fun p ↦ by
    rw [H1Function.sub_toFun]
    exact congrArg _ (hcst c' p)
  have hv1g : ∀ p, v1.grad p = v.grad p := fun p ↦ by
    rw [H1Function.sub_grad]
    beta_reduce
    rw [hcg, sub_zero]
  have hw1g : ∀ p, w1.grad p = w.toH1Function.grad p := fun p ↦ by
    rw [H1Function.sub_grad]
    beta_reduce
    rw [hcg, sub_zero]
  have hwg : ∀ p, w.toH1Function.grad p = u.grad p - v.grad p := fun p ↦ by
    rw [hw, H1Function.sub_grad]
  let ψ1 := v1.mulContDiffHasCompactSupportToH10 hD hη hηc hηD
  let ψ2 := w1.mulContDiffHasCompactSupportToH10 hD hη hηc hηD
  have hg1 := WeakPoissonEquationOn.mulContDiffHasCompactSupportToH10_grad_ae v1 hD hη hηc hηD
  have hg2 := WeakPoissonEquationOn.mulContDiffHasCompactSupportToH10_grad_ae w1 hD hη hηc hηD
  have hL : ∀ φ : H1Function D, MemLp (fun p ↦ matVecMul H (φ.grad p)) 2 (volume.restrict D) :=
    fun φ ↦ MemLp.of_eval fun i ↦ memLp_finsetSum Finset.univ fun j _ ↦
      (MemLp.eval φ.grad_memVectorL2 j).const_mul (H i j)
  have hi1 := exrepl_integrable_dot (hL u) ψ1.toH1Function.grad_memVectorL2
  have hi2 := exrepl_integrable_dot (hL v) ψ2.toH1Function.grad_memVectorL2
  have h1 := exrepl_skew_pairing hD hH u ψ1
  have h2 := exrepl_skew_pairing hD hH v ψ2
  have hsum : ∫ p in D, (vecDot (matVecMul H (u.grad p)) (ψ1.toH1Function.grad p) +
      vecDot (matVecMul H (v.grad p)) (ψ2.toH1Function.grad p)) = 0 := by
    rw [integral_add hi1 hi2, h1, h2, add_zero]
  rw [← hsum]
  refine integral_congr_ae ?_
  filter_upwards [hg1, hg2] with p e1 e2
  have e1' : ψ1.toH1Function.grad p = η p • v.grad p + (v p - c) • exreplGrad η p := by
    funext j
    rw [e1]
    simp [exreplGrad, hv1, hv1g]
  have e2' : ψ2.toH1Function.grad p =
      η p • (u.grad p - v.grad p) + (w p - c') • exreplGrad η p := by
    funext j
    rw [e2]
    simp [exreplGrad, hw1, hw1g, hwg]
  have hp := exrepl_skew_polar hH (u.grad p) (v.grad p)
  have hq := exrepl_skew_polar hH (v.grad p) (v.grad p)
  have hs : ∀ x y z : Vec d, vecDot x (y - z) = vecDot x y - vecDot x z := fun x y z ↦ by
    simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [e1', e2']
  simp only [vecDot_add_left, vecDot_add_right, vecDot_smul_left, vecDot_smul_right, hs,
    vecDot_comm (exreplGrad η p), vecDot_comm (matVecMul H (u.grad p)) (v.grad p),
    vecDot_comm (matVecMul H (v.grad p)) (u.grad p), vecDot_comm (matVecMul H (v.grad p)) (v.grad p)]
  linear_combination (-η p) * hp + (η p) / 2 * hq

end IntermittentField
