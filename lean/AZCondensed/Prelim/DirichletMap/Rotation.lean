module

public import AZCondensed.Frozen.Defs.solutionFun
public import AZCondensed.Frozen.rotCube_isDomain
public import AZCondensed.Model.Basic.Domains
import AZCondensed.Frozen.eq_solution_iff
import Homogenization.Ambient.CoefficientFieldHilbert
import Homogenization.Geometry.ConvexDomain
import Homogenization.Sobolev.H1.Translation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Orthogonal coordinate changes for the Dirichlet map

Adapted from `AnomalousScaling/Prelim/Defs/Rotation.lean` and
`AnomalousScaling/Prelim/Pullback/Solution.lean`.
The Sobolev pullback preserves zero trace and transports the weak equation.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter
open scoped Pointwise ENNReal Topology

namespace AZCondensed.DirichletMap

variable {d : ℕ}

/-- `a^{R,y} = Rᵗ a(R(· + y)) R`. -/
@[expose] def rigidPull (R : Mat d) (y : Vec d) (a : CoeffField d) : CoeffField d :=
  fun x ↦ matTranspose R * a (matVecMul R (x + y)) * R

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
private theorem vecDot_matVecMul_orthogonal {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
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
private theorem measurePreserving_matVecMul_orthogonal {R : Mat d}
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
  exact (measurePreserving_matVecMul_orthogonal hR).restrict_preimage_emb
    (measurableEmbedding_matVecMul hR) U

/-- Change of variables `y = Rx` between `V = R⁻¹U` and `U`. -/
private theorem setIntegral_comp_matVecMul {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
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
          rw [← setIntegral_comp_matVecMul hR hV]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          simp only [hd, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = -∫ y in U, ∑ j, R j i * (u.grad y j * ψ y) := by
          rw [integral_finsetSum _ fun j _ ↦ hint1 j, integral_finsetSum _ fun j _ ↦ hint2 j,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul, integral_const_mul, u.hasWeakGradient j ψ hψd hψc hψU, mul_neg]
      _ = -∫ x in V, matVecMul (matTranspose R) (u.grad (matVecMul R x)) i * φ x := by
          rw [← setIntegral_comp_matVecMul hR hV]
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

private theorem continuous_pullMat (A : Mat d) : Continuous (matVecMul A) :=
  (Matrix.mulVecLin A).continuous_of_finiteDimensional

/-- The rigid motion `x ↦ R(x + y)` as a homeomorphism. -/
private def rigidHomeo {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (y : Vec d) :
    Vec d ≃ₜ Vec d :=
  (Homeomorph.addRight y).trans
    (Homeomorph.mk ⟨matVecMul R, matVecMul (matTranspose R), matVecMul_transpose_matVecMul hR,
      matVecMul_matVecMul_transpose hR⟩ (continuous_pullMat R) (continuous_pullMat _))

/-- `x ↦ R(x + y)` preserves Lebesgue measure between `V` and `U` when `V` is the preimage of
`U`. -/
theorem measurePreserving_cubeMotion {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (y : Vec d) {U V : Set (Vec d)} (hV : V = (fun x ↦ matVecMul R (x + y)) ⁻¹' U) :
    MeasurePreserving (fun x ↦ matVecMul R (x + y)) (volume.restrict V) (volume.restrict U) := by
  subst hV
  exact ((measurePreserving_matVecMul_orthogonal hR).comp
    (measurePreserving_add_right volume y)).restrict_preimage_emb
      (rigidHomeo hR y).measurableEmbedding U

/-- `□_l` is the preimage of `R(y + □_l)` under `x ↦ R(x + y)`. -/
theorem cube_zero_eq_preimage_rotCube {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (y : Vec d) (l : ℤ) :
    cube (0 : Vec d) l = (fun x ↦ matVecMul R (x + y)) ⁻¹' rotCube R y l := by
  have h : rotCube R y l = (fun x ↦ matVecMul R (x + y)) '' cube (0 : Vec d) l := by
    rw [rotCube, cube, cube, zero_vadd, ← Set.image_vadd, Set.image_image]
    simp only [vadd_eq_add, add_comm y]
  rw [h]
  exact ((rigidHomeo hR y).injective.preimage_image _).symm

/-- Uniform ellipticity is preserved by `a ↦ a^{R,y}`. -/
theorem isUniformlyElliptic_rigidPull {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {y : Vec d} {U V : Set (Vec d)} (hV : V = (fun x ↦ matVecMul R (x + y)) ⁻¹' U)
    {a : CoeffField d} (ha : IsUniformlyElliptic U a) :
    IsUniformlyElliptic V (rigidPull R y a) := by
  have hmp := measurePreserving_cubeMotion hR y hV
  refine ⟨fun i j ↦ ?_, ?_⟩
  · have h : (fun x ↦ rigidPull R y a x i j) =
        ∑ k, ∑ m, (R m i * R k j) • fun x ↦ a (matVecMul R (x + y)) m k := by
      funext x
      simp only [rigidPull, Matrix.mul_apply, matTranspose, Matrix.transpose_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h]
    exact memLp_finsetSum' _ fun k _ ↦ memLp_finsetSum' _ fun m _ ↦
      ((ha.1 m k).comp_measurePreserving hmp).const_smul _
  · obtain ⟨lam, hlam, hco⟩ := ha.2
    refine ⟨lam, hlam, ?_⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae hco] with x hx ζ
    have h1 : vecNormSq (matVecMul R ζ) = vecNormSq ζ := vecDot_matVecMul_orthogonal hR ζ ζ
    have h2 : matVecMul (rigidPull R y a x) ζ = matVecMul (matTranspose R)
        (matVecMul (a (matVecMul R (x + y))) (matVecMul R ζ)) := by
      change (matTranspose R * a (matVecMul R (x + y)) * R).mulVec ζ =
        (matTranspose R).mulVec ((a (matVecMul R (x + y))).mulVec (R.mulVec ζ))
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h2, ← h1, ← vecDot_matVecMul_orthogonal hR ζ, matVecMul_matVecMul_transpose hR]
    exact hx _

/-- The rotated cube is a bounded open convex set. -/
private theorem isOpenBoundedConvexDomain_rotCube {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (y : Vec d) (l : ℤ) : IsOpenBoundedConvexDomain (rotCube R y l) := by
  refine ⟨(rotCube_isDomain hR y l).1, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := (rotCube_isDomain hR y l).2.exists_norm_le
    refine ⟨max C 1, lt_max_of_lt_right one_pos, fun x hx i ↦ ?_⟩
    exact (norm_le_pi_norm x i).trans ((hC x hx).trans (le_max_left _ _))
  · have h : Convex ℝ (cube y l) :=
      (isOpenBoundedConvexDomain_openCubeSet (originCube d l)).convex.vadd y
    exact h.linear_image (Matrix.mulVecLin R)

/-- `□_l` is a bounded open convex set. -/
private theorem isOpenBoundedConvexDomain_cube_zero (l : ℤ) :
    IsOpenBoundedConvexDomain (cube (0 : Vec d) l) := by
  rw [cube, zero_vadd]
  exact isOpenBoundedConvexDomain_openCubeSet _

/-- `w ∘ T ∈ H¹₀(V)` for `w ∈ H¹₀(U)` and `T x = R(x + y)`, `V = T⁻¹U`. -/
private theorem exists_zeroTrace_rigidPull [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (y : Vec d) {U V : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hV : V = (fun x ↦ matVecMul R (x + y)) ⁻¹' U)
    (w : ZeroTraceSobolev U) :
    ∃ w' : ZeroTraceSobolev V,
      (∀ᵐ x ∂volume.restrict V,
        ZeroTraceSobolev.toL2 w' x = ZeroTraceSobolev.toL2 w (matVecMul R (x + y))) ∧
      ∀ᵐ x ∂volume.restrict V,
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w') x =
          matVecMul (matTranspose R)
            (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) (matVecMul R (x + y))) := by
  obtain ⟨u, hu1, hu2⟩ := ZeroTraceSobolev.exists_h10Function hU w
  have hrot : translateSet y V = matVecMul R ⁻¹' U := by
    ext z
    rw [mem_translateSet_iff_sub_mem, hV, Set.mem_preimage, Set.mem_preimage, sub_add_cancel]
  have hback : translateSet (-y) (translateSet y V) = V := by
    ext z
    rw [mem_translateSet_iff_sub_mem, mem_translateSet_iff_sub_mem, sub_neg_eq_add,
      add_sub_cancel_right]
  obtain ⟨v, hv1, hv2⟩ : ∃ v : H10Function V,
      (v.toH1Function.toFun = fun x ↦ u.toH1Function.toFun (matVecMul R (x + y))) ∧
        v.toH1Function.grad = fun x ↦
          matVecMul (matTranspose R) (u.toH1Function.grad (matVecMul R (x + y))) := by
    have h : ∀ W : Set (Vec d), translateSet (-y) (translateSet y V) = W →
        ∃ v : H10Function W,
          (v.toH1Function.toFun = fun x ↦ u.toH1Function.toFun (matVecMul R (x + y))) ∧
            v.toH1Function.grad = fun x ↦
              matVecMul (matTranspose R) (u.toH1Function.grad (matVecMul R (x + y))) := by
      rintro W rfl
      refine ⟨(rotateH10 hR hrot u).translate (-y), funext fun x ↦ ?_,
        funext fun x ↦ ?_⟩
      · change (rotateH1 hR hrot u.toH1Function).toFun (x - -y) = _
        rw [sub_neg_eq_add]
        rfl
      · change (rotateH1 hR hrot u.toH1Function).grad (x - -y) = _
        rw [sub_neg_eq_add]
        rfl
    exact h V hback
  have hmp := measurePreserving_cubeMotion hR y hV
  refine ⟨ZeroTraceSobolev.ofH10Function v, ?_, ?_⟩
  · rw [ZeroTraceSobolev.toL2_ofH10Function, ← hu1]
    filter_upwards [v.toH1Function.coeFn_toScalarL2,
      hmp.quasiMeasurePreserving.ae u.toH1Function.coeFn_toScalarL2] with x h1 h2
    rw [h1, h2, hv1]
  · rw [ZeroTraceSobolev.gradient_ofH10Function, ← hu2]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
      v.toH1Function.coeFn_gradToHilbertVectorL2,
      hmp.quasiMeasurePreserving.ae
        (coeFn_hilbertVectorL2ToVectorL2 u.toH1Function.gradToHilbertVectorL2),
      hmp.quasiMeasurePreserving.ae u.toH1Function.coeFn_gradToHilbertVectorL2]
      with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    simp only [hilbertifyVecField, HilbertVec.toVec_ofVec, hv2]

private theorem integral_zero_force {U : Set (Vec d)} (v : ZeroTraceSobolev U) :
    (∫ x in U, vecDot ((0 : VectorL2 U) x)
      (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)) = 0 := by
  calc
    _ = ∫ _ in U, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
      rw [hx]
      exact zero_dotProduct _
    _ = 0 := integral_zero _ _

/-- Equation (3.25). For T(x) = R(x + y) and b = Rᵗ(a ∘ T)R, pulling back the affine homogeneous
Dirichlet solution adds the constant ξ · Ry to the rotated-slope solution. -/
theorem solutionFun_rigidPull [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (y : Vec d) (j : ℤ)
    {a : CoeffField d} (ha : IsUniformlyElliptic (rotCube R y j) a) (ξ : Vec d) :
    let V := cube (0 : Vec d) j
    let hC : IsOpen V ∧ Bornology.IsBounded V :=
      ⟨(Model.cube_isDomain 0 j).1, (Model.cube_isDomain 0 j).2.1⟩
    let b := rigidPull R y a
    let hb := isUniformlyElliptic_rigidPull hR (cube_zero_eq_preimage_rotCube hR y j) ha
    (fun x ↦ solutionFun (rotCube R y j) (rotCube_isDomain hR y j) a ha ξ 0
      (matVecMul R (x + y))) =ᵐ[volume.restrict V]
      fun x ↦ solutionFun V hC b hb (matVecMul (matTranspose R) ξ) 0 x +
        vecDot ξ (matVecMul R y) := by
  intro V hC b hb
  let U := rotCube R y j
  let hU := rotCube_isDomain hR y j
  have hV : V = (fun x ↦ matVecMul R (x + y)) ⁻¹' U :=
    cube_zero_eq_preimage_rotCube hR y j
  have hUc := isOpenBoundedConvexDomain_rotCube hR y j
  have hVc := isOpenBoundedConvexDomain_cube_zero (d := d) j
  have hmp := measurePreserving_cubeMotion hR y hV
  let w := solutionZeroTrace U hU a ha ξ 0
  have hsol : IsWeakSolution U a ξ 0 w := (eq_solution_iff U hU a ha ξ 0 w).1 rfl
  obtain ⟨w', hw1, hw2⟩ := exists_zeroTrace_rigidPull hR y hUc hV w
  have hinv (x : Vec d) :
      matVecMul (matTranspose R) (matVecMul R (x + y) + -matVecMul R y) = x := by
    rw [show matVecMul R (x + y) = matVecMul R x + matVecMul R y from Matrix.mulVec_add R x y,
      add_neg_cancel_right, matVecMul_transpose_matVecMul hR]
  have hback : U = (fun z ↦ matVecMul (matTranspose R) (z + -matVecMul R y)) ⁻¹' V := by
    ext z
    obtain ⟨x, rfl⟩ := (rigidHomeo hR y).surjective z
    change matVecMul R (x + y) ∈ U ↔
      matVecMul (matTranspose R) (matVecMul R (x + y) + -matVecMul R y) ∈ V
    rw [hinv]
    exact (Set.ext_iff.1 hV x).symm
  have hsol' : IsWeakSolution V b (matVecMul (matTranspose R) ξ) 0 w' := by
    intro v
    obtain ⟨v₀, -, hv0⟩ := exists_zeroTrace_rigidPull (orthogonal_transpose_mem hR)
      (-matVecMul R y) hVc hback v
    have hv : ∀ᵐ x ∂volume.restrict V,
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x =
          matVecMul (matTranspose R) (hilbertVectorL2ToVectorL2
            (ZeroTraceSobolev.gradient v₀) (matVecMul R (x + y))) := by
      filter_upwards [hmp.quasiMeasurePreserving.ae hv0] with x hx
      rw [hx, hinv, show matTranspose (matTranspose R) = R from Matrix.transpose_transpose R,
        matVecMul_transpose_matVecMul hR]
    have h1 : (∫ x in V, vecDot
          (matVecMul (b x) (matVecMul (matTranspose R) ξ +
            hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w') x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)) =
        ∫ z in U, vecDot
          (matVecMul (a z) (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) z))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v₀) z) := by
      rw [← hmp.integral_comp (rigidHomeo hR y).measurableEmbedding]
      refine integral_congr_ae ?_
      filter_upwards [hw2, hv] with x hx hx'
      have hflux (q : Vec d) : matVecMul (b x) (matVecMul (matTranspose R) q) =
          matVecMul (matTranspose R) (matVecMul (a (matVecMul R (x + y))) q) := by
        change (matTranspose R * a (matVecMul R (x + y)) * R).mulVec ((matTranspose R).mulVec q) =
          (matTranspose R).mulVec ((a (matVecMul R (x + y))).mulVec q)
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, orthogonal_mul_transpose hR,
          Matrix.mul_one, Matrix.mulVec_mulVec]
      have hadd (p q : Vec d) : matVecMul (matTranspose R) p + matVecMul (matTranspose R) q =
          matVecMul (matTranspose R) (p + q) := (Matrix.mulVec_add _ p q).symm
      rw [hx, hx', hadd, hflux, vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR)]
    rw [h1, integral_zero_force, neg_zero]
    simpa only [integral_zero_force, neg_zero] using hsol v₀
  obtain rfl := (eq_solution_iff V hC b hb _ 0 w').2 hsol'
  filter_upwards [hw1] with x hx
  change vecDot ξ (matVecMul R (x + y)) + ZeroTraceSobolev.toL2 w (matVecMul R (x + y)) =
    vecDot (matVecMul (matTranspose R) ξ) x +
      ZeroTraceSobolev.toL2 (solutionZeroTrace V hC b hb _ 0) x + vecDot ξ (matVecMul R y)
  have h : vecDot ξ (matVecMul R x) = vecDot (matVecMul (matTranspose R) ξ) x := by
    rw [← vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR) ξ,
      matVecMul_transpose_matVecMul hR]
  have hadd : matVecMul R (x + y) = matVecMul R x + matVecMul R y := Matrix.mulVec_add R x y
  have hdot : vecDot ξ (matVecMul R x + matVecMul R y) =
      vecDot ξ (matVecMul R x) + vecDot ξ (matVecMul R y) := dotProduct_add _ _ _
  rw [← hx, hadd, hdot, h]
  ring

end AZCondensed.DirichletMap
