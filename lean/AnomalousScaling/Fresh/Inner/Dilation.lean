module

public import AnomalousScaling.Model.Core.Cells
public import AnomalousScaling.Frozen.Defs.solutionFun
import AnomalousScaling.Fresh.Inner.ScaleLaw
import AnomalousScaling.Fresh.Inner.Moments
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Model.Core.Facts
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
import Homogenization.Book.Ch01.Theorems.NormScaling

/-! # Dilation of the inner matrix

The solution with affine boundary slope has the same gradient after
normalizing its value by the spatial dilation factor.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Pointwise ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Fresh

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem quasiMeasurePreserving_dilation {r : ℝ} (hr : 0 < r)
    {U V : Set (Vec d)} (hV : V = r • U) :
    Measure.QuasiMeasurePreserving (fun x : Vec d ↦ r • x) (volume.restrict U) (volume.restrict V) :=
  ⟨measurable_const_smul r, by
    rw [map_smul_volume_restrict hr, ← hV]
    exact Measure.smul_absolutelyContinuous⟩

omit [NeZero d] in
private theorem gradient_ofH10_ae {U : Set (Vec d)} (u : H10Function U) :
    hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function u)) =ᵐ[
        volume.restrict U] u.toH1Function.grad := by
  rw [ZeroTraceSobolev.gradient_ofH10Function]
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 u.toH1Function.gradToHilbertVectorL2,
    u.toH1Function.coeFn_gradToHilbertVectorL2] with x h₁ h₂
  rw [h₁, h₂]
  rfl

/-- Gradient and value transport of a zero-trace function under `V = r • U`: some `v ∈ H¹₀(U)`
has `∇v = (∇w)(r •)` and `v = r⁻¹ w(r •)` a.e. on `U`. -/
private theorem exists_zeroTrace_dilation_value {r : ℝ} (hr : 0 < r) {U V : Set (Vec d)}
    (hV : V = r • U) (hVc : IsOpenBoundedConvexDomain V) (w : ZeroTraceSobolev V) :
    ∃ v : ZeroTraceSobolev U,
      (∀ᵐ x ∂volume.restrict U,
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x =
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) (r • x)) ∧
      ∀ᵐ x ∂volume.restrict U,
        ZeroTraceSobolev.toL2 v x = r⁻¹ * ZeroTraceSobolev.toL2 w (r • x) := by
  subst V
  obtain ⟨u, hu1, hu2⟩ := ZeroTraceSobolev.exists_h10Function hVc w
  let v : H10Function U := r⁻¹ • u.unscale hr
  have hg (x : Vec d) : v.toH1Function.grad x = u.toH1Function.grad (r • x) := by
    ext i
    change (r⁻¹ • (u.toH1Function.unscale hr).grad x) i = _
    rw [H1Function.unscale_grad, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hf (x : Vec d) : v.toH1Function.toFun x = r⁻¹ * u.toH1Function.toFun (r • x) := rfl
  have hq := quasiMeasurePreserving_dilation (U := U) hr rfl
  refine ⟨ZeroTraceSobolev.ofH10Function v, ?_, ?_⟩
  · have h := gradient_ofH10_ae u
    rw [ZeroTraceSobolev.gradient_ofH10Function, hu2] at h
    filter_upwards [gradient_ofH10_ae v, hq.ae h] with x h₁ h₂
    exact h₁.trans ((hg x).trans h₂.symm)
  · rw [ZeroTraceSobolev.toL2_ofH10Function, ← hu1]
    filter_upwards [v.toH1Function.coeFn_toScalarL2, hq.ae u.toH1Function.coeFn_toScalarL2]
      with x h₁ h₂
    rw [h₁, h₂, hf]

private theorem exists_zeroTrace_dilation {r : ℝ} (hr : 0 < r) {U V : Set (Vec d)}
    (hV : V = r • U) (hVc : IsOpenBoundedConvexDomain V) (w : ZeroTraceSobolev V) :
    ∃ v : ZeroTraceSobolev U,
      ∀ᵐ x ∂volume.restrict U,
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x =
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) (r • x) := by
  subst V
  obtain ⟨u, -, hu⟩ := ZeroTraceSobolev.exists_h10Function hVc w
  let v : H10Function U := r⁻¹ • u.unscale hr
  have hv (x : Vec d) : v.toH1Function.grad x = u.toH1Function.grad (r • x) := by
    ext i
    change (r⁻¹ • (u.toH1Function.unscale hr).grad x) i = _
    rw [H1Function.unscale_grad, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  refine ⟨ZeroTraceSobolev.ofH10Function v, ?_⟩
  have h := (gradient_ofH10_ae u)
  rw [ZeroTraceSobolev.gradient_ofH10Function, hu] at h
  filter_upwards [gradient_ofH10_ae v, (quasiMeasurePreserving_dilation (U := U) hr rfl).ae h]
    with x h₁ h₂
  exact h₁.trans ((hv x).trans h₂.symm)

/-- **Gradient of the affine-slope solution under dilation.** If `V = r • U` (both open bounded
convex domains), `b x = c • a (r • x)` and `ξ` is the boundary slope, then the gradient of the
solution of `-∇·b(ξ + ∇v) = 0` on `U` is the dilated gradient of the solution on `V`:
`solutionGrad U b ξ 0 x = solutionGrad V a ξ 0 (r • x)` for a.e. `x ∈ U`. -/
theorem inner_solutionGrad_dilation {r c : ℝ} (hr : 0 < r)
    {U V : Set (Vec d)} (hV : V = r • U)
    (hUc : IsOpenBoundedConvexDomain U) (hVc : IsOpenBoundedConvexDomain V)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hVdom : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty)
    {a b : CoeffField d} (ha : IsUniformlyElliptic V a) (hb : IsUniformlyElliptic U b)
    (hab : ∀ x : Vec d, b x = c • a (r • x)) (ξ : Vec d) :
    ∀ᵐ x ∂volume.restrict U,
      solutionGrad U hU b hb ξ 0 x = solutionGrad V hVdom a ha ξ 0 (r • x) := by
  let w := solutionZeroTrace V hVdom a ha ξ 0
  obtain ⟨v, hgrad⟩ := exists_zeroTrace_dilation hr hV hVc w
  have hz {W : Set (Vec d)} (φ : ZeroTraceSobolev W) :
      ∫ x in W, vecDot ((0 : VectorL2 W) x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict W)] with x hx
    rw [hx]
    simp [vecDot]
  have hw := (eq_solution_iff V hVdom a ha ξ 0 w).1 rfl
  have hv : IsWeakSolution U b ξ 0 v := by
    intro φ
    rw [hz φ, neg_zero]
    have hback : U = r⁻¹ • V := by
      rw [hV, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    obtain ⟨ψ, hψ⟩ := exists_zeroTrace_dilation (inv_pos.mpr hr) hback hUc φ
    have htest := hw ψ
    rw [hz ψ, neg_zero] at htest
    let f : Vec d → ℝ := fun y ↦ vecDot (matVecMul (a y)
      (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) y))
      (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) y)
    have htest' : r ^ d * ∫ x in U,
        vecDot (matVecMul (a (r • x))
          (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) (r • x)))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) (r • x)) = 0 := by
      calc
        _ = ∫ y in V, vecDot (matVecMul (a y)
            (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) y))
            (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) y) := by
          change r ^ d • (∫ x in U, f (r • x)) = ∫ y in V, f y
          rw [hV]
          exact (Book.Ch01.setIntegral_smul_set_eq_comp_smul_of_pos hr U f).symm
        _ = 0 := htest
    have hI := (mul_eq_zero.mp htest').resolve_left (pow_ne_zero _ hr.ne')
    have hψ' := (quasiMeasurePreserving_dilation hr hV).ae hψ
    calc
      _ = ∫ x in U, c * vecDot (matVecMul (a (r • x))
          (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) (r • x)))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) (r • x)) := by
        refine integral_congr_ae ?_
        filter_upwards [hgrad, hψ'] with x hx hy
        rw [hab, hx, hy, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
          smul_matVecMul, vecDot_smul_left]
      _ = 0 := by rw [integral_const_mul, hI, mul_zero]
  have heq := (eq_solution_iff U hU b hb ξ 0 v).2 hv
  filter_upwards [hgrad] with x hx
  simp only [solutionGrad, ← heq, w] at hx ⊢
  exact congrArg (ξ + ·) hx

/-- **Value of the affine-slope solution under dilation.** In the hypotheses of
`inner_solutionGrad_dilation`, `F(U, ξ, 0; b) = r⁻¹ F(V, ξ, 0; a)(r •)` a.e. on `U`, where
`F = ℓ_ξ + (F - ℓ_ξ)` is `TwoLevel.solutionFun` (the constant `c` does not enter). -/
theorem solutionFun_dilation_ae {r c : ℝ} (hr : 0 < r)
    {U V : Set (Vec d)} (hV : V = r • U)
    (hUc : IsOpenBoundedConvexDomain U) (hVc : IsOpenBoundedConvexDomain V)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hVdom : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty)
    {a b : CoeffField d} (ha : IsUniformlyElliptic V a) (hb : IsUniformlyElliptic U b)
    (hab : ∀ x : Vec d, b x = c • a (r • x)) (ξ : Vec d) :
    ∀ᵐ x ∂volume.restrict U,
      TwoLevel.solutionFun U hU b hb ξ 0 x =
        r⁻¹ * TwoLevel.solutionFun V hVdom a ha ξ 0 (r • x) := by
  obtain ⟨v, hgrad, hval⟩ := exists_zeroTrace_dilation_value hr hV hVc
    (solutionZeroTrace V hVdom a ha ξ 0)
  have hG := inner_solutionGrad_dilation hr hV hUc hVc hU hVdom ha hb hab ξ
  have hweak : IsWeakSolution U b ξ 0 v := by
    intro φ
    refine Eq.trans (integral_congr_ae ?_)
      (((eq_solution_iff U hU b hb ξ 0 _).1 rfl) φ)
    filter_upwards [hG, hgrad] with x h₁ h₂
    simp only [solutionGrad, add_right_inj] at h₁
    rw [h₂, h₁]
  obtain rfl := (eq_solution_iff U hU b hb ξ 0 v).2 hweak
  filter_upwards [hval] with x hx
  have hl : vecDot ξ x = r⁻¹ * vecDot ξ (r • x) := by
    simp [vecDot, Finset.mul_sum, mul_left_comm, hr.ne']
  simp only [TwoLevel.solutionFun, hx, hl, mul_add]

omit [NeZero d] in
/-- **The origin-centred triadic cubes dilate by powers of `3`:** `cube 0 (k + l) = 3 ^ l • cube 0 k`
(Minkowski scalar multiple of a set). -/
theorem zero_cube_dilation (k l : ℤ) :
    cube (0 : Vec d) (k + l) = (3 : ℝ) ^ l • cube (0 : Vec d) k := by
  simp only [cube, zero_vadd]
  ext x
  have hp := zpow_pos (by norm_num : (0 : ℝ) < 3) l
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hp.ne', mem_openCubeSet_originCube_iff,
    mem_openCubeSet_originCube_iff, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  simp only [Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun i ↦ and_congr ?_ ?_
  · rw [← div_eq_inv_mul, lt_div_iff₀ hp, mul_assoc]
  · rw [← div_eq_inv_mul, div_lt_iff₀ hp, mul_assoc]

private theorem innerMatrix_dilation {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) (l : ℤ)
    (ω η : ℤ → ShellField d)
    (h : ∀ x : Vec d, coeffField (ν * c) 0 η x =
      c • coeffField ν l ω ((3 : ℝ) ^ l • x)) :
    innerMatrix hν l 0 ω = innerMatrix (mul_pos hν hc) 0 0 η := by
  have hl := cube_isDomain (0 : Vec d) l
  have h0 := cube_isDomain (0 : Vec d) 0
  have ha := coeffField_isUniformlyElliptic hν l ω hl.2.1
  have hb := coeffField_isUniformlyElliptic (mul_pos hν hc) 0 η h0.2.1
  have hV : cube (0 : Vec d) l = (3 : ℝ) ^ l • cube (0 : Vec d) 0 := by
    simpa only [zero_add] using zero_cube_dilation (d := d) 0 l
  have hS : cube (0 : Vec d) (l - 2) = (3 : ℝ) ^ l • cube (0 : Vec d) (0 - 2) := by
    have he : l - 2 = 0 - 2 + l := by omega
    rw [he, zero_cube_dilation]
  have hr := zpow_pos (by norm_num : (0 : ℝ) < 3) l
  apply Matrix.mulVec_injective
  funext ξ
  have hbig := (eq_innerMatrix_iff hν l 0 ω _).1 rfl ξ
  have hsmall := (eq_innerMatrix_iff (mul_pos hν hc) 0 0 η _).1 rfl ξ
  change matVecMul (innerMatrix hν l 0 ω) ξ = matVecMul (innerMatrix (mul_pos hν hc) 0 0 η) ξ
  rw [hbig, hsmall, cubeAverage, cubeAverage]
  have hg := inner_solutionGrad_dilation hr hV (isOpenBoundedConvexDomain_cube_zero 0)
    (isOpenBoundedConvexDomain_cube_zero l) h0 hl ha hb h ξ
  funext i
  simp only [volumeAverageVec]
  conv_lhs => rw [hS]
  rw [Book.Ch01.volumeAverage_smul_set_comp_smul_of_pos hr]
  unfold volumeAverage
  congr 1
  exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
    (cube_sub_two_subset (0 : Vec d) 0) hg).mono fun x hx ↦ congrFun hx.symm i)

theorem integral_innerMatrix_dilation (M : ABKModel d) (l : ℤ) {ν : ℝ} (hν : 0 < ν) :
    (∫ ω, innerMatrix hν l 0 ω ∂M.P.toMeasure) =
      ∫ ω, innerMatrix (mul_pos hν (show 0 < (3 : ℝ) ^ (-(M.gamma * l)) by positivity))
        0 0 ω ∂M.P.toMeasure := by
  obtain ⟨T, hT, hscale⟩ := cutoff_rescaling M l ν
  let t := (3 : ℝ) ^ (-(M.gamma * l))
  have ht : 0 < t := by positivity
  have hE : (fun ω ↦ innerMatrix hν l 0 ω) =ᵐ[M.P.toMeasure]
      (fun ω ↦ innerMatrix (mul_pos hν ht) 0 0 (T ω)) :=
    hscale.mono fun ω h ↦ innerMatrix_dilation hν ht l ω (T ω) h
  refine (integral_congr_ae hE).trans ?_
  have hs : AEStronglyMeasurable (innerMatrix (mul_pos hν ht) 0 0)
      (M.P.toMeasure.map T) := by
    rw [hT.map_eq]
    exact (integrable_innerMatrix M (mul_pos hν ht) 0 0).aestronglyMeasurable
  simpa only [hT.map_eq] using (integral_map hT.measurable.aemeasurable hs).symm

end AnomalousScaling.Fresh
