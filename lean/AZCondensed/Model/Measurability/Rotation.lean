module

public import AZCondensed.Frozen.Defs.solutionGrad
public import AZCondensed.Frozen.eq_solution_iff
public import Mathlib.LinearAlgebra.UnitaryGroup
import Homogenization.Ambient.CoefficientFieldHilbert
import Homogenization.Geometry.ConvexDomain
import Homogenization.Sobolev.H1.Translation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Rotation of zero-trace Dirichlet gradients

Adapted from `AnomalousScaling/Prelim/Defs/Rotation.lean` and
`AnomalousScaling/Prelim/Pullback/Solution.lean`.
-/

public section

open MeasureTheory Homogenization Filter DivergenceFormProcess.Form
open scoped Pointwise Topology ENNReal

namespace AZCondensed.Model

variable {d : ℕ}

/-- `a^{R,y} = Rᵗ a(R(· + y)) R`. -/
@[expose] def rotationPullCoeff (R : Mat d) (a : CoeffField d) : CoeffField d :=
  fun x ↦ matTranspose R * a (matVecMul R x) * R

/-- `Rᵗ R = 1` for `R ∈ O(d)`. -/
private theorem orthogonal_transpose_mul {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    matTranspose R * R = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hR

/-- `R Rᵗ = 1` for `R ∈ O(d)`. -/
private theorem orthogonal_mul_transpose {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    R * matTranspose R = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hR

/-- `Rᵗ ∈ O(d)`. -/
private theorem orthogonal_transpose_mem {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    matTranspose R ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).2 (orthogonal_transpose_mul hR)

private theorem matVecMul_transpose_matVecMul {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) : matVecMul (matTranspose R) (matVecMul R x) = x := by
  change (matTranspose R).mulVec (R.mulVec x) = x
  rw [Matrix.mulVec_mulVec, orthogonal_transpose_mul hR, Matrix.one_mulVec]

private theorem matVecMul_matVecMul_transpose {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) : matVecMul R (matVecMul (matTranspose R) x) = x := by
  change R.mulVec ((matTranspose R).mulVec x) = x
  rw [Matrix.mulVec_mulVec, orthogonal_mul_transpose hR, Matrix.one_mulVec]

/-- Orthogonal matrices preserve the Euclidean pairing. -/
theorem rotation_vecDot {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x y : Vec d) : vecDot (matVecMul R x) (matVecMul R y) = vecDot x y := by
  change dotProduct (R.mulVec x) (R.mulVec y) = dotProduct x y
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    show R.transpose * R = 1 from orthogonal_transpose_mul hR, Matrix.one_mulVec]

private theorem measurableEmbedding_matVecMul {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) : MeasurableEmbedding (matVecMul R) := by
  have hc : ∀ A : Mat d, Continuous (matVecMul A) := fun A ↦
    (Matrix.mulVecLin A).continuous_of_finiteDimensional
  exact (Homeomorph.mk ⟨matVecMul R, matVecMul (matTranspose R), matVecMul_transpose_matVecMul hR,
    matVecMul_matVecMul_transpose hR⟩ (hc R) (hc _)).measurableEmbedding

/-- An orthogonal matrix preserves Lebesgue measure. -/
theorem measurePreserving_rotation {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    MeasurePreserving (matVecMul R) volume volume := by
  have hdet : |R.det| = 1 := by
    have h := congrArg Matrix.det (orthogonal_transpose_mul hR)
    rw [Matrix.det_mul, Matrix.det_one, show (matTranspose R).det = R.det from
      Matrix.det_transpose R] at h
    rcases mul_self_eq_one_iff.1 h with h | h <;> simp [h]
  have hne : R.det ≠ 0 := by
    intro h
    rw [h] at hdet
    simp at hdet
  refine ⟨(measurableEmbedding_matVecMul hR).measurable, ?_⟩
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi hne
  rw [abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_smul] at h
  exact h

private theorem measurePreserving_restrict_of_preimage {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {U V : Set (Vec d)} (hV : V = matVecMul R ⁻¹' U) :
    MeasurePreserving (matVecMul R) (volume.restrict V) (volume.restrict U) := by
  subst hV
  exact (measurePreserving_rotation hR).restrict_preimage_emb
    (measurableEmbedding_matVecMul hR) U

/-- Change of variables `y = Rx` between `V = R⁻¹U` and `U`. -/
theorem setIntegral_comp_rotation {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {U V : Set (Vec d)} (hV : V = matVecMul R ⁻¹' U) (f : Vec d → ℝ) :
    ∫ x in V, f (matVecMul R x) = ∫ y in U, f y :=
  (measurePreserving_restrict_of_preimage hR hV).integral_comp
    (measurableEmbedding_matVecMul hR) f

/-- The chain rule for `f ∘ R` in coordinates. -/
private theorem fderiv_comp_matVecMul (R : Mat d) {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : Vec d) (i : Fin d) :
    fderiv ℝ (fun y ↦ f (matVecMul R y)) x (basisVec i) =
      ∑ j, R j i * fderiv ℝ f (matVecMul R x) (basisVec j) := by
  let L : Vec d →L[ℝ] Vec d := (Matrix.mulVecLin R).toContinuousLinearMap
  have h : HasFDerivAt (fun y ↦ f (matVecMul R y)) ((fderiv ℝ f (matVecMul R x)).comp L) x :=
    ((hf.differentiable (by simp)) (matVecMul R x)).hasFDerivAt.comp x L.hasFDerivAt
  have hL : L (basisVec i) = ∑ j, R j i • basisVec j := by
    funext k
    change R.mulVec (Pi.single i 1) k = _
    simp [Finset.sum_apply, Pi.smul_apply, basisVec_apply]
  rw [h.fderiv, ContinuousLinearMap.comp_apply, hL, map_sum]
  simp only [map_smul, smul_eq_mul]

private theorem contDiff_comp_matVecMul (R : Mat d) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ f (matVecMul R x) :=
  hf.comp (Matrix.mulVecLin R).toContinuousLinearMap.contDiff

private theorem hasCompactSupport_comp_matVecMul {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {f : Vec d → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport fun x ↦ f (matVecMul R x) := by
  have hc : ∀ A : Mat d, Continuous (matVecMul A) := fun A ↦
    (Matrix.mulVecLin A).continuous_of_finiteDimensional
  exact hf.comp_homeomorph (Homeomorph.mk ⟨matVecMul R, matVecMul (matTranspose R),
    matVecMul_transpose_matVecMul hR, matVecMul_matVecMul_transpose hR⟩ (hc R) (hc _))

private theorem tsupport_comp_matVecMul_subset (R : Mat d) (f : Vec d → ℝ) :
    tsupport (fun x ↦ f (matVecMul R x)) ⊆ matVecMul R ⁻¹' tsupport f :=
  tsupport_comp_subset_preimage f
    (Matrix.mulVecLin R).continuous_of_finiteDimensional

private theorem memL2_pullGrad {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {U V : Set (Vec d)} (hV : V = matVecMul R ⁻¹' U) (u : H1Function U) :
    GradMemL2On V (fun x ↦ matVecMul (matTranspose R) (u.grad (matVecMul R x))) := fun i ↦ by
  refine memLp_finsetSum Finset.univ fun j _ ↦ MemLp.const_mul ?_ _
  exact (u.gradMemL2 j).comp_measurePreserving (measurePreserving_restrict_of_preimage hR hV)

/-- `u ∘ R ∈ H¹(R⁻¹U)` for `u ∈ H¹(U)`, with gradient `Rᵗ ∇u(R·)`. -/
private def rotateH1 {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {U V : Set (Vec d)} (hV : V = matVecMul R ⁻¹' U) (u : H1Function U) : H1Function V where
  toFun x := u (matVecMul R x)
  grad x := matVecMul (matTranspose R) (u.grad (matVecMul R x))
  memL2 := u.memL2.comp_measurePreserving (measurePreserving_restrict_of_preimage hR hV)
  gradMemL2 := memL2_pullGrad hR hV u
  hasWeakGradient i φ hφ hφc hφV := by
    set ψ : Vec d → ℝ := fun y ↦ φ (matVecMul (matTranspose R) y) with hψ
    have hψd : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_comp_matVecMul _ hφ
    have hψc : HasCompactSupport ψ :=
      hasCompactSupport_comp_matVecMul (orthogonal_transpose_mem hR) hφc
    have hψU : tsupport ψ ⊆ U := fun y hy ↦ by
      have h := hφV (tsupport_comp_matVecMul_subset _ φ hy)
      rwa [hV, Set.mem_preimage, matVecMul_matVecMul_transpose hR] at h
    have hφψ : φ = fun x ↦ ψ (matVecMul R x) := by
      funext x
      simp only [hψ, matVecMul_transpose_matVecMul hR]
    have hd : ∀ x, fderiv ℝ φ x (basisVec i) =
        ∑ j, R j i * fderiv ℝ ψ (matVecMul R x) (basisVec j) := fun x ↦ by
      conv_lhs => rw [hφψ]
      exact fderiv_comp_matVecMul R hψd x i
    have hint1 : ∀ j, Integrable (fun y ↦ R j i * (u y * fderiv ℝ ψ y (basisVec j)))
        (volume.restrict U) := fun j ↦ by
      refine Integrable.const_mul ?_ _
      refine u.memL2.integrable_mul (Continuous.memLp_of_hasCompactSupport (p := 2) ?_ ?_)
      · exact (hψd.continuous_fderiv (by simp)).clm_apply continuous_const
      · exact hψc.fderiv_apply ℝ _
    have hint2 : ∀ j, Integrable (fun y ↦ R j i * (u.grad y j * ψ y))
        (volume.restrict U) := fun j ↦
      ((u.gradMemL2 j).integrable_mul
        (hψd.continuous.memLp_of_hasCompactSupport (p := 2) hψc)).const_mul _
    calc ∫ x in V, u (matVecMul R x) * fderiv ℝ φ x (basisVec i)
        = ∫ y in U, ∑ j, R j i * (u y * fderiv ℝ ψ y (basisVec j)) := by
          rw [← setIntegral_comp_rotation hR hV]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          simp only [hd, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = -∫ y in U, ∑ j, R j i * (u.grad y j * ψ y) := by
          rw [integral_finsetSum _ fun j _ ↦ hint1 j, integral_finsetSum _ fun j _ ↦ hint2 j,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul, integral_const_mul, u.hasWeakGradient j ψ hψd hψc hψU, mul_neg]
      _ = -∫ x in V, matVecMul (matTranspose R) (u.grad (matVecMul R x)) i * φ x := by
          rw [← setIntegral_comp_rotation hR hV]
          refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
          change _ = (∑ j, R j i * u.grad (matVecMul R x) j) * φ x
          simp only [Finset.sum_mul, hφψ]
          exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `u ∘ R ∈ H¹₀(R⁻¹U)` for `u ∈ H¹₀(U)`. -/
private def rotateH10 {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {U V : Set (Vec d)} (hV : V = matVecMul R ⁻¹' U) (u : H10Function U) : H10Function V where
  toH1Function := rotateH1 hR hV u.toH1Function
  approx n x := u.approx n (matVecMul R x)
  approx_smooth n := contDiff_comp_matVecMul R (u.approx_smooth n)
  approx_hasCompactSupport n :=
    hasCompactSupport_comp_matVecMul hR (u.approx_hasCompactSupport n)
  approx_support_subset n := by
    rw [hV]
    exact (tsupport_comp_matVecMul_subset R _).trans
      (Set.preimage_mono (u.approx_support_subset n))
  tendsto_approx := by
    have hmp := measurePreserving_restrict_of_preimage hR hV
    refine u.tendsto_approx.congr fun n ↦ ?_
    exact (eLpNorm_comp_measurePreserving
      (((u.approx_smooth n).continuous.aestronglyMeasurable).sub
        u.toH1Function.memL2.aestronglyMeasurable) hmp).symm
  tendsto_approx_grad i := by
    have hmp := measurePreserving_restrict_of_preimage hR hV
    set f : ℕ → Fin d → Vec d → ℝ := fun n j y ↦
      fderiv ℝ (u.approx n) y (basisVec j) - u.toH1Function.grad y j with hf
    have hfm : ∀ n j, AEStronglyMeasurable (f n j) (volume.restrict U) := fun n j ↦
      ((((u.approx_smooth n).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable).sub
          (u.toH1Function.gradMemL2 j).aestronglyMeasurable
    have hlim : Tendsto (fun n ↦ ∑ j, ‖R j i‖ₑ * eLpNorm (f n j) 2 (volume.restrict U))
        atTop (𝓝 0) := by
      have h := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) ↦
        ENNReal.Tendsto.const_mul (a := ‖R j i‖ₑ) (u.tendsto_approx_grad j) (Or.inr (by simp))
      simpa only [mul_zero, Finset.sum_const_zero] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun n ↦ ?_
    have heq : (fun x ↦ fderiv ℝ (fun y ↦ u.approx n (matVecMul R y)) x (basisVec i) -
          (rotateH1 hR hV u.toH1Function).grad x i) =
        ∑ j, R j i • fun x ↦ f n j (matVecMul R x) := by
      funext x
      change _ - ∑ j, R j i * u.toH1Function.grad (matVecMul R x) j = _
      rw [fderiv_comp_matVecMul R (u.approx_smooth n), Finset.sum_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [hf, Pi.smul_apply, smul_eq_mul, mul_sub]
    rw [heq]
    refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [eLpNorm_const_smul]
    exact (congrArg _ (eLpNorm_comp_measurePreserving (hfm n j) hmp)).le


private theorem exists_zeroTrace_rotation [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {U V : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hV : V = matVecMul R ⁻¹' U)
    (w : ZeroTraceSobolev U) :
    ∃ w' : ZeroTraceSobolev V,
      ∀ᵐ x ∂volume.restrict V,
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w') x =
          matVecMul (matTranspose R)
            (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) (matVecMul R x)) := by
  obtain ⟨u, -, hu⟩ := ZeroTraceSobolev.exists_h10Function hU w
  let v := rotateH10 hR hV u
  have hmp := measurePreserving_restrict_of_preimage hR hV
  refine ⟨ZeroTraceSobolev.ofH10Function v, ?_⟩
  rw [ZeroTraceSobolev.gradient_ofH10Function, ← hu]
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
    v.toH1Function.coeFn_gradToHilbertVectorL2,
    hmp.quasiMeasurePreserving.ae
      (coeFn_hilbertVectorL2ToVectorL2 u.toH1Function.gradToHilbertVectorL2),
    hmp.quasiMeasurePreserving.ae u.toH1Function.coeFn_gradToHilbertVectorL2] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  simp only [hilbertifyVecField, HilbertVec.toVec_ofVec]
  rfl

private theorem gradient_rotation_pairing [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {U V : Set (Vec d)}
    (hVc : IsOpenBoundedConvexDomain V)
    (hV : V = matVecMul R ⁻¹' U) {a : CoeffField d} {ξ : Vec d}
    {w : ZeroTraceSobolev U} {w' : ZeroTraceSobolev V}
    (hw : IsWeakSolution U a ξ 0 w)
    (hw' : ∀ᵐ x ∂volume.restrict V, hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w') x =
      matVecMul (matTranspose R) (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) (matVecMul R x))) :
    IsWeakSolution V (rotationPullCoeff R a) (matVecMul (matTranspose R) ξ) 0 w' := by
  intro v
  have hback : U = matVecMul (matTranspose R) ⁻¹' V := by
    ext z
    rw [hV, Set.mem_preimage, Set.mem_preimage, matVecMul_matVecMul_transpose hR]
  obtain ⟨v₀, hv₀⟩ := exists_zeroTrace_rotation (orthogonal_transpose_mem hR) hVc hback v
  have hmp := measurePreserving_restrict_of_preimage hR hV
  have hv : ∀ᵐ x ∂volume.restrict V,
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x =
        matVecMul (matTranspose R)
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v₀) (matVecMul R x)) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hv₀] with x hx
    rw [hx, matVecMul_transpose_matVecMul hR,
      show matTranspose (matTranspose R) = R from Matrix.transpose_transpose R,
      matVecMul_transpose_matVecMul hR]
  have hflux (x q : Vec d) : matVecMul (rotationPullCoeff R a x) (matVecMul (matTranspose R) q) =
      matVecMul (matTranspose R) (matVecMul (a (matVecMul R x)) q) := by
    change (matTranspose R * a (matVecMul R x) * R).mulVec ((matTranspose R).mulVec q) =
      (matTranspose R).mulVec ((a (matVecMul R x)).mulVec q)
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, orthogonal_mul_transpose hR,
      Matrix.mul_one, Matrix.mulVec_mulVec]
  have hI : (∫ x in V, vecDot (matVecMul (rotationPullCoeff R a x)
      (matVecMul (matTranspose R) ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w') x))
      (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)) =
      ∫ x in U, vecDot (matVecMul (a x)
        (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v₀) x) := by
    rw [← setIntegral_comp_rotation hR hV]
    apply integral_congr_ae
    filter_upwards [hw', hv] with x h1 h2
    have hadd (p q : Vec d) : matVecMul (matTranspose R) p + matVecMul (matTranspose R) q =
        matVecMul (matTranspose R) (p + q) := (Matrix.mulVec_add _ _ _).symm
    rw [h1, h2, hadd, hflux, rotation_vecDot (orthogonal_transpose_mem hR)]
  have hzero {S : Set (Vec d)} (t : ZeroTraceSobolev S) :
      (∫ x in S, vecDot ((0 : VectorL2 S) x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t) x)) = 0 := by
    rw [← integral_zero (μ := volume.restrict S) (α := Vec d) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero (E := Vec d) (p := 2) (μ := volumeMeasureOn S)] with x hx
    rw [hx, Pi.zero_apply, vecDot_zero_left]
  rw [hI, hw v₀, hzero, hzero]

/-- Pulling a zero-forcing Dirichlet solution back by an orthogonal matrix
transforms its gradient by the transpose matrix. -/
theorem solutionGrad_rotation [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {U V : Set (Vec d)}
    (hUc : IsOpenBoundedConvexDomain U) (hVc : IsOpenBoundedConvexDomain V)
    (hV : V = matVecMul R ⁻¹' U)
    (hU : IsOpen U ∧ Bornology.IsBounded U) (hC : IsOpen V ∧ Bornology.IsBounded V)
    {a : CoeffField d} (ha : IsUniformlyElliptic U a)
    (ha' : IsUniformlyElliptic V (rotationPullCoeff R a)) (ξ : Vec d) :
    ∀ᵐ x ∂volume.restrict V, solutionGrad V hC (rotationPullCoeff R a) ha'
      (matVecMul (matTranspose R) ξ) 0 x =
        matVecMul (matTranspose R) (solutionGrad U hU a ha ξ 0 (matVecMul R x)) := by
  let w := solutionZeroTrace U hU a ha ξ 0
  have hw := (eq_solution_iff U hU a ha ξ 0 w).1 rfl
  obtain ⟨w', hw'⟩ := exists_zeroTrace_rotation hR hUc hV w
  have hsol := gradient_rotation_pairing hR hVc hV hw hw'
  have he := (eq_solution_iff V hC _ ha' _ 0 w').2 hsol
  filter_upwards [hw'] with x hx
  rw [solutionGrad, solutionGrad, ← he, hx]
  exact (Matrix.mulVec_add _ _ _).symm

end AZCondensed.Model
