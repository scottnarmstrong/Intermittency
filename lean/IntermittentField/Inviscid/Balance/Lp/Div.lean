module

public import IntermittentField.Inviscid.Balance.Flux.Path
import IntermittentField.Inviscid.PreA.Affine
import IntermittentField.Inviscid.Negative.Path.Solution
import IntermittentField.Inviscid.Balance.Viscous
import IntermittentField.Inviscid.Balance.Flux.Norm
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Measurability.Cutoff
import SpontaneousStochasticity.DomainTheorem.LocalSobolev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The flux is divergence free (Lemma 7.3, `∇·j_ξ = 0`)

`sections/07-inviscid.tex:211-215`. Testing the equation `-∇·((ν + 𝐤_0)∇u^ν) = 0` with `φ ∈ C^∞_c(D)` and using that
`𝐤_0` is skew gives `⟨𝟙_D J^ν ξ, 𝐤_0ᵗ∇φ⟩ = ∫_D (𝐤_0∇u^ν)·∇φ = -ν ∫_D ∇u^ν·∇φ = ν ∫_D u^ν Δφ` (`ivbal_pair_grad`),
which is at most `ν ‖u^ν‖_∞ ‖Δφ‖_{L¹}` and tends to `0`. `ivbal_div_free`: `j_ξ(∇φ) = 0`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open SpontaneousStochasticity Algsuperdiff.Section4.Support
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Distributions

namespace IntermittentField

variable {d : ℕ} [NeZero d]

local notation "D" => cube (0 : Vec d) 0

/-- The second derivative `∂_i ∂_i φ`. -/
noncomputable abbrev ivbalLap (φ : Vec d → ℝ) (i : Fin d) (x : Vec d) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ φ y (basisVec i)) x (basisVec i)

omit [NeZero d] in
/-- A smooth compactly supported function is in `H^s(ℝ^d)` for every `s`. -/
theorem ivbal_smooth_hasSobolevNormLE {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (s : ℝ) : ∃ C, HasSobolevNormLE s f C := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Vec d)
  let b : ContDiffBump (0 : Vec d) := ⟨|R| + 1, |R| + 2, by positivity, by linarith [abs_nonneg R]⟩
  let ζ : 𝓓((⊤ : TopologicalSpace.Opens (Vec d)), ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, fun _ _ ↦ trivial⟩
  obtain ⟨C, hC⟩ := SpontaneousStochasticity.DomainTheorem.domain_memLocalSobolev_of_smooth
    (U := ⊤) (u := f) s hf.contDiffOn (Filter.EventuallyEq.refl _ _) ζ
  refine ⟨C, ivflux_hasSobolevNormLE_congr hC (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  by_cases hx : x ∈ Function.support f
  · have : ζ x = 1 := b.one_of_mem_closedBall (by
      have := hR (subset_tsupport _ hx)
      rw [Metric.mem_closedBall] at this ⊢
      linarith [le_abs_self R])
    simp [this]
  · simp [Function.notMem_support.1 hx]

/-- **The pairing with a gradient** (07:211-215): `∫_D (𝐤_0∇u^ν)·∇φ = ν ∫_D u^ν Δφ`, hence at most
`ν ‖u^ν‖_∞ ‖Δφ‖_{L¹}` with `‖u^ν‖_∞ ≤ ½√d|ξ|` (maximum principle). -/
theorem ivbal_pair_grad (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    ‖∫ x in D, vecDot (matVecMul (coeffField 0 0 ω x) (ivbalGrad ν ω ξ x)) (fun i ↦ fderiv ℝ φ x (basisVec i))‖ ≤
      ν.1 * (1 / 2 * Real.sqrt d * vecNorm ξ) * ∑ i, ∫ x in D, ‖ivbalLap φ i x‖ := by
  have hU : IsOpenBoundedConvexDomain D := isOpenBoundedConvexDomain_cube_zero 0
  have hDm := (cube_isDomain (0 : Vec d) 0).1.measurableSet
  obtain ⟨U, W, hsol, -, -, hfU, hgae⟩ := ivneg_affine_solution ν ω ξ
  let one : H1Function D := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU (f := fun _ ↦ (1 : ℝ)) contDiff_const
  let z := one.mulContDiffHasCompactSupportToH10 hU hφ hc hs
  have hz := hsol z
  have hg := WeakPoissonEquationOn.mulContDiffHasCompactSupportToH10_grad_ae one hU hφ hc hs
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top⟩
  let ψ : Vec d → Vec d := fun x i ↦ fderiv ℝ φ x (basisVec i)
  have hψc i : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ fderiv ℝ φ x (basisVec i) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hψs i : HasCompactSupport fun x ↦ fderiv ℝ φ x (basisVec i) := hc.fderiv_apply ℝ _
  have hψL : MemVectorL2 D ψ := by
    refine MemLp.of_eval fun i ↦ ?_
    exact ((hψc i).continuous.memLp_of_hasCompactSupport (hψs i)).restrict _ |>.mono_exponent le_top
  have hzg : (fun x ↦ z.toH1Function.grad x) =ᵐ[volume.restrict D] ψ := by
    filter_upwards [hg] with x hx
    funext j
    have h1 : one.grad x j = 0 := by
      simp [one, H1Function.ofContDiffOnIsOpenBoundedConvexDomain,
        H1Function.ofContDiffOnIsSobolevRegularDomain]
    have h2 : one x = 1 := by
      simp [one, H1Function.ofContDiffOnIsOpenBoundedConvexDomain,
        H1Function.ofContDiffOnIsSobolevRegularDomain]
    have := congrFun hx j
    rw [h1, h2] at this
    simpa [ψ] using this
  have hI1 : IntegrableOn (fun x ↦ vecDot (U.grad x) (ψ x)) D volume :=
    integrableOn_vecDot_of_memVectorL2 U.grad_memVectorL2 hψL
  have hI2 : IntegrableOn (fun x ↦ vecDot (matVecMul (coeffField 0 0 ω x) (U.grad x)) (ψ x)) D volume := by
    let b : Fin d → Vec d → ℝ := fun j x ↦ ∑ i, coeffField 0 0 ω x i j * fderiv ℝ φ x (basisVec i)
    have hbc (j : Fin d) : Continuous (b j) :=
      continuous_finsetSum _ fun i _ ↦ ((continuous_coeffField (d := d) 0 0 ω).matrix_elem i j).mul (hψc i).continuous
    have hbs (j : Fin d) : HasCompactSupport (b j) := by
      refine (hc.fderiv (𝕜 := ℝ)).mono' fun x hx ↦ subset_closure ?_
      by_contra h0
      apply hx
      simp [b, Function.notMem_support.mp h0]
    have hCe : (fun x ↦ vecDot (matVecMul (coeffField 0 0 ω x) (U.grad x)) (ψ x)) =
        fun x ↦ ∑ j, U.grad x j * b j x := by
      funext x
      simp only [ψ, b, vecDot, matVecMul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [IntegrableOn, hCe]
    exact integrable_finsetSum _ fun j _ ↦
      (U.gradMemL2 j).integrable_mul (((hbc j).memLp_of_hasCompactSupport (p := 2) (hbs j)).restrict _)
  have hsplit : ∀ x, vecDot (matVecMul (coeffField ν.1 0 ω x) (U.grad x)) (ψ x) =
      ν.1 * vecDot (U.grad x) (ψ x) + vecDot (matVecMul (coeffField 0 0 ω x) (U.grad x)) (ψ x) := by
    intro x
    have hm : matVecMul (coeffField ν.1 0 ω x) (U.grad x) =
        ν.1 • U.grad x + matVecMul (coeffField 0 0 ω x) (U.grad x) := by
      rw [ivbridge_coeffField_split]
      change Matrix.mulVec (ν.1 • (1 : Mat d) + coeffField 0 0 ω x) _ = _ + Matrix.mulVec _ _
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hm, vecDot_add_left, vecDot_smul_left]
  have hz' : ∫ x in D, (ν.1 * vecDot (U.grad x) (ψ x) +
      vecDot (matVecMul (coeffField 0 0 ω x) (U.grad x)) (ψ x)) = 0 := by
    have h0 : ∫ x in D, vecDot ((0 : Vec d → Vec d) x) (z.toH1Function.grad x) = 0 := by simp [vecDot]
    rw [h0, neg_zero] at hz
    refine Eq.trans (integral_congr_ae ?_) hz
    filter_upwards [hzg] with x hx
    rw [hx, hsplit]
  rw [integral_add (hI1.const_mul ν.1) hI2, integral_const_mul] at hz'
  -- integration by parts
  have hpart : ∫ x in D, vecDot (U.grad x) (ψ x) = -∑ i, ∫ x in D, U.toFun x * ivbalLap φ i x := by
    have hi i : IntegrableOn (fun x ↦ U.grad x i * ψ x i) D volume :=
      (U.gradMemL2 i).integrable_mul (((hψc i).continuous.memLp_of_hasCompactSupport (p := 2) (hψs i)).restrict _)
    simp only [vecDot]
    rw [integral_finsetSum _ fun i _ ↦ hi i, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := U.hasWeakGradient i (fun x ↦ fderiv ℝ φ x (basisVec i)) (hψc i) (hψs i)
      ((tsupport_fderiv_apply_subset ℝ (basisVec i)).trans hs)
    change ∫ x in D, U.grad x i * fderiv ℝ φ x (basisVec i) = -∫ x in D, U.toFun x * ivbalLap φ i x
    linarith only [this]
  -- the bound
  obtain ⟨hM, hS⟩ := ivpre_maxPrinciple ν ω ξ
  have hUb : ∀ᵐ x ∂volume.restrict D, ‖U.toFun x‖ ≤ 1 / 2 * Real.sqrt d * vecNorm ξ := by
    filter_upwards [ae_le_lpNorm_exponent_top hM, hfU] with x hx h2
    rw [h2]
    exact hx.trans hS
  have hLc i : Continuous (ivbalLap φ i) :=
    ((hψc i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hLs i : HasCompactSupport (ivbalLap φ i) := (hψs i).fderiv_apply ℝ _
  have hLi i : IntegrableOn (fun x ↦ ‖ivbalLap φ i x‖) D volume :=
    ((hLc i).norm.integrable_of_hasCompactSupport (hLs i).norm).integrableOn
  have hterm i : ‖∫ x in D, U.toFun x * ivbalLap φ i x‖ ≤
      (1 / 2 * Real.sqrt d * vecNorm ξ) * ∫ x in D, ‖ivbalLap φ i x‖ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hLi i).const_mul _) ?_
    filter_upwards [hUb] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hcongr : ∫ x in D, vecDot (matVecMul (coeffField 0 0 ω x) (ivbalGrad ν ω ξ x)) (fun i ↦ fderiv ℝ φ x (basisVec i)) =
      ∫ x in D, vecDot (matVecMul (coeffField 0 0 ω x) (U.grad x)) (ψ x) := by
    refine integral_congr_ae ?_
    filter_upwards [hgae] with x hx
    have hx' : ivbalGrad ν ω ξ x = U.grad x := hx.symm
    simp only [ψ, hx']
  rw [hcongr]
  have hI2 : ∫ x in D, vecDot (matVecMul (coeffField 0 0 ω x) (U.grad x)) (ψ x) =
      ν.1 * ∑ i, ∫ x in D, U.toFun x * ivbalLap φ i x := by
    rw [hpart] at hz'
    linarith only [hz']
  rw [hI2, norm_mul, Real.norm_eq_abs, abs_of_pos ν.2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) ν.2.le
  exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (Finset.mul_sum _ _ _).symm

omit [NeZero d] in
/-- The gradient of `φ ∈ C^∞_c(D)` is an admissible test field of (e.inv.flux). -/
theorem ivbal_grad_admissible (γ : ℝ) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D) : ivbalAdmissible γ fun x i ↦ fderiv ℝ φ x (basisVec i) := by
  refine ⟨fun i ↦ ivbal_smooth_hasSobolevNormLE ((hφ.fderiv_right (by simp)).clm_apply contDiff_const)
    (hc.fderiv_apply ℝ _) _, HasCompactSupport.intro hc fun x hx ↦ ?_, ?_⟩
  · have : fderiv ℝ φ x = 0 := Function.notMem_support.1 fun h ↦ hx (support_fderiv_subset ℝ h)
    ext i
    simp [this]
  · refine (closure_minimal (fun x hx ↦ support_fderiv_subset ℝ ?_) (isClosed_tsupport φ)).trans hs
    intro h
    exact hx (by ext i; simp [h])

/-- **`∇·j_ξ = 0` in `𝓓'(D)`** (07:211-215): on `Ω₂`, the flux of (e.inv.flux) vanishes on the gradient of every
`φ ∈ C^∞_c(D)`. -/
theorem ivbal_div_free (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (ξ : Vec d) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    ivbalFlux M.gamma σ₀ ω ξ (fun x i ↦ fderiv ℝ φ x (basisVec i)) = 0 := by
  have hlim := (ivbalFlux_spec M hγ σ₀ hω ξ _).1 (ivbal_grad_admissible M.gamma hφ hc hs)
  refine tendsto_nhds_unique hlim ?_
  have hν : Tendsto (fun k ↦ (ivbalNu σ₀ k).1) atTop (𝓝 0) := by
    simp only [ivbalNu]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine squeeze_zero_norm (a := fun k ↦ (ivbalNu σ₀ k).1 * (1 / 2 * Real.sqrt d * vecNorm ξ) *
    ∑ i, ∫ x in D, ‖ivbalLap φ i x‖) (fun k ↦ ivbal_pair_grad (ivbalNu σ₀ k) ω ξ hφ hc hs) ?_
  simpa using (hν.mul_const (1 / 2 * Real.sqrt d * vecNorm ξ)).mul_const (∑ i, ∫ x in D, ‖ivbalLap φ i x‖)

end IntermittentField
