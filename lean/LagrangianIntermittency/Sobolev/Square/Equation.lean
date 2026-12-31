module

public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Exports.LagrangianP2Reg
public import LagrangianIntermittency.Sobolev.Square.Product
import LagrangianIntermittency.Paths.Measurable.Solution
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.TwoLevel.B3.Equations

/-!
# The equation of `u²` (Step 1 of Proposition 4.4(d), 07:48–51, `e.diff.square`)

Let `u = u_m[ξ]` be `continuousSolution`, `∇u` its representative `solutionGrad`, and
`ℓ_ξ = ξ · x`. In `□_m`: `u - ℓ_ξ` and `u² - ℓ_ξ²` are in `H¹₀`, `∇(u²) = 2u∇u`, `2uφ ∈ H¹₀` for
`φ ∈ H¹₀ ∩ L^∞`, and for such `φ`
`∫ ∇φ · a_m ∇(u²) = -∫ 2ν |∇u|² φ`. Neither `|ξ| = 1` nor any property of the sample is used.
-/

public section

open MeasureTheory Homogenization Filter DivergenceFormProcess.Form AnomalousScaling
  Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace LagrangianIntermittency.Sobolev

variable {d : ℕ}

/-- Changing an `H¹` function on a null set. -/
private theorem ljsq_h1_congr {U : Set (Vec d)} (w : H1Function U) {f : Vec d → ℝ}
    {g : Vec d → Vec d} (hf : f =ᵐ[volume.restrict U] w.toFun)
    (hg : g =ᵐ[volume.restrict U] w.grad) : ∃ h : H1Function U, h.toFun = f ∧ h.grad = g := by
  have hgi : ∀ i, (fun x ↦ g x i) =ᵐ[volume.restrict U] fun x ↦ w.grad x i := fun i ↦
    hg.mono fun x hx ↦ congrFun hx i
  refine ⟨⟨f, g, (memLp_congr_ae hf).2 w.memL2, fun i ↦ (memLp_congr_ae (hgi i)).2 (w.gradMemL2 i),
    fun i φ hφ hc hs ↦ ?_⟩, rfl, rfl⟩
  have h1 : ∫ x in U, f x * fderiv ℝ φ x (basisVec i) =
      ∫ x in U, w.toFun x * fderiv ℝ φ x (basisVec i) :=
    integral_congr_ae (hf.mono fun x hx ↦ by simp only [hx])
  have h2 : ∫ x in U, g x i * φ x = ∫ x in U, w.grad x i * φ x :=
    integral_congr_ae ((hgi i).mono fun x hx ↦ by simp only [hx])
  rw [h1, h2]
  exact w.hasWeakGradient i φ hφ hc hs

/-- The square `ℓ_ξ²` of the linear function as an `H¹` function on a bounded open convex set
(`ℓ_ξ` itself is AZ's `TwoLevel.twoRemAffine`). -/
private theorem ljsq_exists_linear_sq {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (ξ : Vec d) : ∃ q : H1Function U, q.toFun = (fun x ↦ vecDot ξ x ^ 2) ∧
      q.grad = fun x ↦ (2 * vecDot ξ x) • ξ := by
  let L : Vec d →L[ℝ] ℝ := ∑ i, ξ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
  have hL : (fun x ↦ vecDot ξ x) = L := by
    funext x
    simp [L, vecDot]
  have hLs : ContDiff ℝ 1 (fun x ↦ vecDot ξ x) := hL ▸ L.contDiff
  refine ⟨H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU (hLs.pow 2), rfl, ?_⟩
  funext x i
  change fderiv ℝ (fun y ↦ vecDot ξ y ^ 2) x (basisVec i) = (2 * vecDot ξ x) * ξ i
  have h : HasFDerivAt (fun y ↦ vecDot ξ y) L x := by
    rw [hL]
    exact L.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ vecDot ξ y ^ 2) ((2 * vecDot ξ x) • L) x := by
    simpa using h.pow 2
  rw [h2.fderiv]
  simp [L, basisVec_apply]

variable [NeZero d] (M : ABKModel d) (m : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d)

/-- `u - ℓ_ξ ∈ H¹₀(□_m)`, with gradient `∇u - ξ`. -/
theorem ljsq_exists_h10_sub :
    ∃ v : H10Function (cube (0 : Vec d) m),
      v.toH1Function.toFun = (fun x ↦ continuousSolution M m ξ ω x - vecDot ξ x) ∧
      v.toH1Function.grad = fun x ↦ solutionGrad (cube 0 m) (cube_isDomain 0 m)
        (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x - ξ := by
  have hU := isOpenBoundedConvexDomain_cube_zero (d := d) m
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain (0 : Vec d) m).2.1
  obtain ⟨w, hval, hgrad⟩ :=
    (solutionZeroTrace (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω) ha ξ
      0).exists_h10Function hU
  obtain ⟨-, -, hae⟩ := Paths.isContinuousRep_continuousSolution M m ξ ω
  have hv : (fun x ↦ continuousSolution M m ξ ω x - vecDot ξ x)
      =ᵐ[volume.restrict (cube 0 m)] w.toH1Function.toFun := by
    filter_upwards [hae, w.toH1Function.coeFn_toScalarL2] with x h1 h2
    rw [h1, ← h2, hval]
    simp [TwoLevel.solutionFun]
  have hg : (fun x ↦ solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω) ha ξ 0 x - ξ)
      =ᵐ[volume.restrict (cube 0 m)] w.toH1Function.grad := by
    filter_upwards [w.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 (U := cube (0 : Vec d) m)
        w.toH1Function.gradToHilbertVectorL2] with x h1 h2
    simp only [solutionGrad, ← hgrad, add_sub_cancel_left]
    rw [h2, h1]
    rfl
  obtain ⟨f, hf, hfg⟩ := ljsq_h1_congr w.toH1Function hv hg
  obtain ⟨z, hz⟩ := ljsq_h10_of_ae_eq hU f w (hf ▸ hv)
  exact ⟨z, hz ▸ hf, hz ▸ hfg⟩

/-- `u ∈ H¹(□_m)` with gradient `solutionGrad`, and it solves `-∇ · a_m ∇u = 0`. -/
theorem ljsq_exists_h1 :
    ∃ u : H1Function (cube (0 : Vec d) m),
      u.toFun = continuousSolution M m ξ ω ∧
      u.grad = solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 ∧
      IsScalarForcedWeakSolution (coeffField M.nu m ω) (cube 0 m) (fun _ ↦ 0) u := by
  have hU := isOpenBoundedConvexDomain_cube_zero (d := d) m
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain (0 : Vec d) m).2.1
  obtain ⟨v, hv, hvg⟩ := ljsq_exists_h10_sub M m ξ ω
  let l := TwoLevel.twoRemAffine (0 : Vec d) m ξ
  have hl : l.toFun = fun x ↦ vecDot ξ x := TwoLevel.twoRemAffine_toFun 0 m ξ
  have hlg : l.grad = fun _ ↦ ξ := TwoLevel.twoRemAffine_grad 0 m ξ
  have hfun : (l + v.toH1Function).toFun = continuousSolution M m ξ ω := by
    funext x
    simp [hl, hv]
  have hgr : (l + v.toH1Function).grad = solutionGrad (cube 0 m) (cube_isDomain 0 m)
      (coeffField M.nu m ω) ha ξ 0 := by
    funext x
    simp [hlg, hvg]
  refine ⟨_, hfun, hgr, MemLp.zero, fun ψ ↦ ?_⟩
  have heq := (eq_solution_iff (cube (0 : Vec d) m) (cube_isDomain 0 m) (coeffField M.nu m ω) ha ξ 0
    _).1 rfl (ZeroTraceSobolev.ofH10Function ψ)
  have h0 : ∫ x in cube (0 : Vec d) m, vecDot ((0 : VectorL2 (cube (0 : Vec d) m)) x)
      (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function ψ)) x)
        = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube (0 : Vec d) m))] with x hx
    rw [hx]
    simp [vecDot]
  rw [h0, neg_zero] at heq
  simp only [zero_mul, integral_zero]
  rw [← heq]
  refine integral_congr_ae ?_
  filter_upwards [ψ.toH1Function.coeFn_gradToHilbertVectorL2,
    coeFn_hilbertVectorL2ToVectorL2 (U := cube (0 : Vec d) m)
      ψ.toH1Function.gradToHilbertVectorL2] with x h1 h2
  rw [hgr, ZeroTraceSobolev.gradient_ofH10Function, h2, h1]
  rfl

/-- `u` is bounded on `□_m` (it is continuous on `ℝ^d`). -/
theorem ljsq_exists_abs_le :
    ∃ B : ℝ, ∀ x ∈ cube (0 : Vec d) m, |continuousSolution M m ξ ω x| ≤ B := by
  obtain ⟨hc, -, -⟩ := Paths.isContinuousRep_continuousSolution M m ξ ω
  obtain ⟨B, hB⟩ := (cube_isDomain (0 : Vec d) m).2.1.isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨B, fun x hx ↦ hB x (subset_closure hx)⟩

private theorem ljsq_ae_abs_le :
    ∃ B : ℝ, ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m), |continuousSolution M m ξ ω x| ≤ B := by
  obtain ⟨B, hB⟩ := ljsq_exists_abs_le M m ξ ω
  exact ⟨B, (ae_restrict_mem (cube_isDomain (0 : Vec d) m).1.measurableSet).mono hB⟩

/-- `u² - ℓ_ξ² ∈ H¹₀(□_m)`, with gradient `2u∇u - 2ℓ_ξ ξ`. -/
theorem ljsq_exists_h10_sq_sub :
    ∃ z : H10Function (cube (0 : Vec d) m),
      z.toH1Function.toFun = (fun x ↦ continuousSolution M m ξ ω x ^ 2 - vecDot ξ x ^ 2) ∧
      z.toH1Function.grad = fun x ↦ (2 * continuousSolution M m ξ ω x) •
        solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x -
        (2 * vecDot ξ x) • ξ := by
  have hU := isOpenBoundedConvexDomain_cube_zero (d := d) m
  obtain ⟨v, hv, hvg⟩ := ljsq_exists_h10_sub M m ξ ω
  obtain ⟨u, hu, hug, -⟩ := ljsq_exists_h1 M m ξ ω
  let l := TwoLevel.twoRemAffine (0 : Vec d) m ξ
  have hl : l.toFun = fun x ↦ vecDot ξ x := TwoLevel.twoRemAffine_toFun 0 m ξ
  have hlg : l.grad = fun _ ↦ ξ := TwoLevel.twoRemAffine_grad 0 m ξ
  obtain ⟨B, hB⟩ := ljsq_ae_abs_le M m ξ ω
  obtain ⟨C, hC⟩ := (cube_isDomain (0 : Vec d) m).2.1.isCompact_closure.exists_bound_of_continuousOn
    (f := fun x ↦ vecDot ξ x) (by unfold vecDot; fun_prop)
  have hlC : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m), |vecDot ξ x| ≤ C :=
    (ae_restrict_mem hU.isOpen.measurableSet).mono fun x hx ↦ hC x (subset_closure hx)
  obtain ⟨z, hz, hzg⟩ := ljsq_exists_h10_mul hU v (u + l) (B := B + C) (C := B + C)
    (by
      filter_upwards [hB, hlC] with x h1 h2
      rw [hv]
      exact (abs_sub _ _).trans (add_le_add h1 h2))
    (by
      filter_upwards [hB, hlC] with x h1 h2
      rw [H1Function.add_toFun, hu, hl]
      exact (abs_add_le _ _).trans (add_le_add h1 h2))
  refine ⟨z, ?_, ?_⟩
  · rw [hz, hv]
    funext x
    rw [H1Function.add_toFun, hu, hl]
    ring
  · rw [hzg, hv, hvg]
    funext x i
    simp only [H1Function.add_toFun, H1Function.add_grad, hu, hug, hl, hlg, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- `u² ∈ H¹(□_m)` with `∇(u²) = 2u∇u`. -/
theorem ljsq_exists_h1_sq :
    ∃ w : H1Function (cube (0 : Vec d) m),
      w.toFun = (fun x ↦ continuousSolution M m ξ ω x ^ 2) ∧
      w.grad = fun x ↦ (2 * continuousSolution M m ξ ω x) •
        solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x := by
  obtain ⟨z, hz, hzg⟩ := ljsq_exists_h10_sq_sub M m ξ ω
  obtain ⟨q, hq, hqg⟩ := ljsq_exists_linear_sq (isOpenBoundedConvexDomain_cube_zero (d := d) m) ξ
  refine ⟨z.toH1Function + q, ?_, ?_⟩
  · funext x
    simp [hz, hq]
  · funext x
    simp [hzg, hqg]

/-- `2uφ ∈ H¹₀(□_m)` for `φ ∈ H¹₀(□_m) ∩ L^∞`, with the product-rule gradient. -/
theorem ljsq_exists_h10_two_mul (φ : H10Function (cube (0 : Vec d) m)) {C : ℝ}
    (hφ : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m), |φ.toH1Function.toFun x| ≤ C) :
    ∃ ψ : H10Function (cube (0 : Vec d) m),
      ψ.toH1Function.toFun =
        (fun x ↦ 2 * continuousSolution M m ξ ω x * φ.toH1Function.toFun x) ∧
      ψ.toH1Function.grad = fun x ↦
        (2 * continuousSolution M m ξ ω x) • φ.toH1Function.grad x +
        (2 * φ.toH1Function.toFun x) •
          solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
            (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x := by
  have hU := isOpenBoundedConvexDomain_cube_zero (d := d) m
  obtain ⟨u, hu, hug, -⟩ := ljsq_exists_h1 M m ξ ω
  obtain ⟨B, hB⟩ := ljsq_ae_abs_le M m ξ ω
  obtain ⟨z, hz, hzg⟩ := ljsq_exists_h10_mul hU φ (u + u) (C := B + B) hφ
    (by
      filter_upwards [hB] with x h1
      rw [H1Function.add_toFun, hu]
      exact (abs_add_le _ _).trans (add_le_add h1 h1))
  refine ⟨z, ?_, ?_⟩
  · rw [hz]
    funext x
    rw [H1Function.add_toFun, hu]
    ring
  · rw [hzg]
    funext x i
    simp only [H1Function.add_toFun, H1Function.add_grad, hu, hug, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

/-- `f = 2ν|∇u|² ∈ L¹(□_m)`. -/
theorem ljsq_integrable_dissipation :
    IntegrableOn (fun x ↦ 2 * M.nu * vecNormSq
      (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x))
      (cube (0 : Vec d) m) := by
  obtain ⟨u, -, hug, -⟩ := ljsq_exists_h1 M m ξ ω
  rw [← hug]
  refine Integrable.const_mul ?_ _
  simp only [vecNormSq, vecDot]
  exact integrable_finsetSum _ fun i _ ↦ (u.gradMemL2 i).integrable_mul (u.gradMemL2 i)

/-- **The equation of `u²`** (`e.diff.square`): for `φ ∈ H¹₀(□_m) ∩ L^∞`,
`∫ ∇φ · a_m ∇(u²) = -∫ 2ν|∇u|² φ`, both integrands being integrable. -/
theorem ljsq_diff_square (φ : H10Function (cube (0 : Vec d) m)) {C : ℝ}
    (hφ : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m), |φ.toH1Function.toFun x| ≤ C) :
    let g : Vec d → Vec d := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
    let u : Vec d → ℝ := continuousSolution M m ξ ω
    IntegrableOn (fun x ↦ vecDot (matVecMul (coeffField M.nu m ω x) ((2 * u x) • g x))
        (φ.toH1Function.grad x)) (cube (0 : Vec d) m) ∧
    IntegrableOn (fun x ↦ 2 * M.nu * vecNormSq (g x) * φ.toH1Function.toFun x)
        (cube (0 : Vec d) m) ∧
    ∫ x in cube (0 : Vec d) m, vecDot (matVecMul (coeffField M.nu m ω x) ((2 * u x) • g x))
        (φ.toH1Function.grad x) =
      -∫ x in cube (0 : Vec d) m, 2 * M.nu * vecNormSq (g x) * φ.toH1Function.toFun x := by
  intro g u
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain (0 : Vec d) m).2.1
  obtain ⟨w, -, hwg⟩ := ljsq_exists_h1_sq M m ξ ω
  obtain ⟨u1, -, hug, -, heq⟩ := ljsq_exists_h1 M m ξ ω
  obtain ⟨ψ, -, hψg⟩ := ljsq_exists_h10_two_mul M m ξ ω φ hφ
  have hA : IntegrableOn (fun x ↦ vecDot (matVecMul (coeffField M.nu m ω x) ((2 * u x) • g x))
      (φ.toH1Function.grad x)) (cube (0 : Vec d) m) := by
    have hflux : ∀ i, MemLp (fun x ↦ matVecMul (coeffField M.nu m ω x) (w.grad x) i) 2
        (volume.restrict (cube (0 : Vec d) m)) := fun i ↦ by
      simp only [matVecMul]
      exact memLp_finsetSum _ fun j _ ↦ (ha.1 i j).fun_mul (w.gradMemL2 j)
    have hw' : w.grad = fun x ↦ (2 * u x) • g x := hwg
    simp only [vecDot]
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have h := (hflux i).integrable_mul (φ.toH1Function.gradMemL2 i)
    rw [hw'] at h
    exact h
  have hB : IntegrableOn (fun x ↦ 2 * M.nu * vecNormSq (g x) * φ.toH1Function.toFun x)
      (cube (0 : Vec d) m) :=
    (ljsq_integrable_dissipation M m ξ ω).mul_bdd (c := C)
      φ.toH1Function.memL2.aestronglyMeasurable hφ
  refine ⟨hA, hB, eq_neg_of_add_eq_zero_left ?_⟩
  have htest := heq ψ
  simp only [zero_mul, integral_zero] at htest
  rw [← integral_add hA hB, ← htest]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hskew : vecDot (matVecMul (coeffField M.nu m ω x) (g x)) (g x) =
      M.nu * vecNormSq (g x) := by
    have h1 : matVecMul (1 : Mat d) (g x) = g x := by
      funext i
      simp [matVecMul, Matrix.one_apply]
    rw [vecDot_comm, ← vecDot_matVecMul_symmPart, FirstOrder.osa_symmPart_coeffField,
      smul_matVecMul, h1, vecDot_smul_right]
    rfl
  change _ = vecDot (matVecMul (coeffField M.nu m ω x) (u1.grad x)) (ψ.toH1Function.grad x)
  rw [hψg, hug]
  change _ = vecDot (matVecMul (coeffField M.nu m ω x) (g x))
    ((2 * u x) • φ.toH1Function.grad x + (2 * φ.toH1Function.toFun x) • g x)
  dsimp only
  rw [matVecMul_smul, vecDot_smul_left, vecDot_add_right, vecDot_smul_right, vecDot_smul_right,
    hskew]
  ring

end LagrangianIntermittency.Sobolev
