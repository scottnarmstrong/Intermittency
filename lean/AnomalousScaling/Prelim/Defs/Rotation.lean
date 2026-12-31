module

public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Homogenization.CoarseGraining.Definitions
public import Homogenization.CoarseGraining.Translation
public import Homogenization.Probability.RandomField
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Rigid motions, `H¹` and the response `J`

The pulled-back fields `a^{R,y}`, `g^{R,y}` of AZ §5.2 (`sections/05-preliminaries.tex:33`) and
the invariance of the response `J(U,p,q;a)` of ABK26 under `x ↦ R(x + y)`, `R ∈ O(d)`
(`05:116`). Translations are CoarseGraining's; the rotation of `H¹`, `H¹₀` and of the solution
space is proved here for arbitrary orthogonal matrices.
-/

public section

open MeasureTheory Homogenization Filter
open scoped Pointwise Topology

namespace AnomalousScaling

variable {d : ℕ}

/-- `a^{R,y} = Rᵗ a(R(· + y)) R`. -/
@[expose] def rigidPull (R : Mat d) (y : Vec d) (a : CoeffField d) : CoeffField d :=
  fun x ↦ matTranspose R * a (matVecMul R (x + y)) * R

/-- `g^{R,y} = Rᵗ g(R(· + y))`. -/
@[expose] def rigidPullVec (R : Mat d) (y : Vec d) (g : Vec d → Vec d) : Vec d → Vec d :=
  fun x ↦ matVecMul (matTranspose R) (g (matVecMul R (x + y)))

/-- `Rᵗ R = 1` for `R ∈ O(d)`. -/
theorem orthogonal_transpose_mul {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    matTranspose R * R = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hR

/-- `R Rᵗ = 1` for `R ∈ O(d)`. -/
theorem orthogonal_mul_transpose {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    R * matTranspose R = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hR

/-- `Rᵗ ∈ O(d)`. -/
theorem orthogonal_transpose_mem {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    matTranspose R ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).2 (orthogonal_transpose_mul hR)

theorem matVecMul_transpose_matVecMul {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) : matVecMul (matTranspose R) (matVecMul R x) = x := by
  change (matTranspose R).mulVec (R.mulVec x) = x
  rw [Matrix.mulVec_mulVec, orthogonal_transpose_mul hR, Matrix.one_mulVec]

theorem matVecMul_matVecMul_transpose {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) : matVecMul R (matVecMul (matTranspose R) x) = x := by
  change R.mulVec ((matTranspose R).mulVec x) = x
  rw [Matrix.mulVec_mulVec, orthogonal_mul_transpose hR, Matrix.one_mulVec]

/-- Orthogonal matrices preserve the Euclidean pairing. -/
theorem vecDot_matVecMul_orthogonal {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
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

/-- Orthogonal matrices preserve the Euclidean norm. -/
theorem vecNorm_matVecMul_orthogonal {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (e : Vec d) :
    Homogenization.Book.Ch02.vecNorm (matVecMul R e) = Homogenization.Book.Ch02.vecNorm e := by
  rw [← sq_eq_sq₀ (Homogenization.Book.Ch02.vecNorm_nonneg _)
      (Homogenization.Book.Ch02.vecNorm_nonneg _),
    Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq,
    Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq]
  exact vecDot_matVecMul_orthogonal hR _ _

/-- An orthogonal matrix preserves Lebesgue measure. -/
theorem measurePreserving_matVecMul_orthogonal {R : Mat d}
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
theorem setIntegral_comp_matVecMul {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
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
def H1Function.rotatePull {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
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

theorem H1Function.rotatePull_toFun {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {U V : Set (Vec d)} (hV : V = matVecMul R ⁻¹' U) (u : H1Function U) (x : Vec d) :
    (H1Function.rotatePull hR hV u).toFun x = u (matVecMul R x) := by rfl

theorem H1Function.rotatePull_grad {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {U V : Set (Vec d)} (hV : V = matVecMul R ⁻¹' U) (u : H1Function U) (x : Vec d) :
    (H1Function.rotatePull hR hV u).grad x =
      matVecMul (matTranspose R) (u.grad (matVecMul R x)) := by rfl

/-- `u ∘ R ∈ H¹₀(R⁻¹U)` for `u ∈ H¹₀(U)`. -/
def H10Function.rotatePull {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {U V : Set (Vec d)} (hV : V = matVecMul R ⁻¹' U) (u : H10Function U) : H10Function V where
  toH1Function := H1Function.rotatePull hR hV u.toH1Function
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
          (H1Function.rotatePull hR hV u.toH1Function).grad x i) =
        ∑ j, R j i • fun x ↦ f n j (matVecMul R x) := by
      funext x
      change _ - ∑ j, R j i * u.toH1Function.grad (matVecMul R x) j = _
      rw [fderiv_comp_matVecMul R (u.approx_smooth n), Finset.sum_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [hf, Pi.smul_apply, smul_eq_mul, mul_sub]
    rw [heq]
    refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [eLpNorm_const_smul]
    exact (congrArg _ (eLpNorm_comp_measurePreserving (hfm n j) hmp)).le

/-- The `H¹` part of `H10Function.rotatePull` is `H1Function.rotatePull`. -/
theorem H10Function.rotatePull_toH1Function {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {U V : Set (Vec d)}
    (hV : V = matVecMul R ⁻¹' U) (u : H10Function U) :
    (H10Function.rotatePull hR hV u).toH1Function = H1Function.rotatePull hR hV u.toH1Function := by
  unfold H10Function.rotatePull
  rfl

/-- The solution `u ∘ R` of the rotated equation. -/
private def pullSolution {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {U V : Set (Vec d)} (hV : V = matVecMul R ⁻¹' U) {a : CoeffField d}
    (u : AHarmonicFunction a U) : AHarmonicFunction (rigidPull R 0 a) V where
  toH1 := H1Function.rotatePull hR hV u.toH1
  isHarmonic := by
    refine ⟨(H1Function.rotatePull hR hV u.toH1).isPotentialOn, fun φ ↦ ?_⟩
    have hU : U = matVecMul (matTranspose R) ⁻¹' V := by
      ext y
      rw [hV, Set.mem_preimage, Set.mem_preimage, matVecMul_matVecMul_transpose hR]
    set ψ := H10Function.rotatePull (orthogonal_transpose_mem hR) hU φ with hψ
    rw [← u.isHarmonic.2 ψ, ← setIntegral_comp_matVecMul hR hV]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hψg : ψ.toH1Function.grad (matVecMul R x) = matVecMul R (φ.toH1Function.grad x) := by
      change matVecMul (matTranspose (matTranspose R))
        (φ.toH1Function.grad (matVecMul (matTranspose R) (matVecMul R x))) = _
      rw [matVecMul_transpose_matVecMul hR]
      rfl
    have hflux : matVecMul (rigidPull R 0 a x)
          ((H1Function.rotatePull hR hV u.toH1).grad x) =
        matVecMul (matTranspose R)
          (matVecMul (a (matVecMul R x)) (u.toH1.grad (matVecMul R x))) := by
      change (matTranspose R * a (matVecMul R (x + 0)) * R).mulVec
          ((matTranspose R).mulVec _) = (matTranspose R).mulVec _
      rw [add_zero, Matrix.mulVec_mulVec, Matrix.mul_assoc, orthogonal_mul_transpose hR,
        Matrix.mul_one, ← Matrix.mulVec_mulVec]
      rfl
    simp only [hflux, hψg]
    conv_rhs => rw [← vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR),
      matVecMul_transpose_matVecMul hR]

private theorem responseJValueSet_subset_rotate {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {U V : Set (Vec d)}
    (hV : V = matVecMul R ⁻¹' U) (p q : Vec d) (a : CoeffField d) :
    responseJValueSet U p q a ⊆
      responseJValueSet V (matVecMul (matTranspose R) p) (matVecMul (matTranspose R) q)
        (rigidPull R 0 a) := by
  rintro m ⟨u, rfl⟩
  refine ⟨pullSolution hR hV u, ?_⟩
  have hvol : volume V = volume U := by
    rw [hV]
    exact (measurePreserving_matVecMul_orthogonal hR).measure_preimage_emb
      (measurableEmbedding_matVecMul hR) U
  unfold volumeAverage
  rw [hvol, ← setIntegral_comp_matVecMul hR hV]
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  set g := u.toH1.grad (matVecMul R x) with hg
  set A := a (matVecMul R x) with hA
  have hgrad : (pullSolution hR hV u).toH1.grad x = matVecMul (matTranspose R) g := rfl
  have hflux : matVecMul (rigidPull R 0 a x) (matVecMul (matTranspose R) g) =
      matVecMul (matTranspose R) (matVecMul A g) := by
    change (matTranspose R * a (matVecMul R (x + 0)) * R).mulVec ((matTranspose R).mulVec g) =
      (matTranspose R).mulVec (A.mulVec g)
    rw [add_zero, ← hA, Matrix.mulVec_mulVec, Matrix.mul_assoc, orthogonal_mul_transpose hR,
      Matrix.mul_one, Matrix.mulVec_mulVec]
  simp only [scalarResponseIntegrand, ← hg, ← hA, hgrad, vecDot_matVecMul_symmPart, hflux,
    vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR)]

private theorem rigidPull_transpose_cancel {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (a : CoeffField d) :
    rigidPull (matTranspose R) 0 (rigidPull R 0 a) = a := by
  funext x
  have h2 : matTranspose (matTranspose R) = R := rfl
  simp only [rigidPull, add_zero, h2, matVecMul_matVecMul_transpose hR, Matrix.mul_assoc,
    orthogonal_mul_transpose hR, Matrix.mul_one]
  rw [← Matrix.mul_assoc, orthogonal_mul_transpose hR, Matrix.one_mul]

/-- `J(RV, p, q; a) = J(V, Rᵗp, Rᵗq; Rᵗ a(R·) R)`. -/
theorem responseJ_image_matVecMul {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (V : Set (Vec d)) (p q : Vec d) (a : CoeffField d) :
    ResponseJ (matVecMul R '' V) p q a =
      ResponseJ V (matVecMul (matTranspose R) p) (matVecMul (matTranspose R) q)
        (rigidPull R 0 a) := by
  have hV : V = matVecMul R ⁻¹' (matVecMul R '' V) :=
    (Set.preimage_image_eq V (measurableEmbedding_matVecMul hR).injective).symm
  have hU : matVecMul R '' V = matVecMul (matTranspose R) ⁻¹' V := by
    exact congrFun (Set.image_eq_preimage_of_inverse (matVecMul_transpose_matVecMul hR)
      (matVecMul_matVecMul_transpose hR)) V
  refine congrArg sSup (Set.Subset.antisymm (responseJValueSet_subset_rotate hR hV p q a) ?_)
  have h := responseJValueSet_subset_rotate (orthogonal_transpose_mem hR) hU
    (matVecMul (matTranspose R) p) (matVecMul (matTranspose R) q) (rigidPull R 0 a)
  have h2 : matTranspose (matTranspose R) = R := rfl
  rwa [rigidPull_transpose_cancel hR, h2, matVecMul_matVecMul_transpose hR,
    matVecMul_matVecMul_transpose hR] at h

/-- **Invariance of `J` under rigid motions**:
`J(R(y+V), p, q; a) = J(V, Rᵗp, Rᵗq; a^{R,y})`. -/
theorem responseJ_image_rigid {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (y : Vec d) (V : Set (Vec d)) (p q : Vec d) (a : CoeffField d) :
    ResponseJ (matVecMul R '' (y +ᵥ V)) p q a =
      ResponseJ V (matVecMul (matTranspose R) p) (matVecMul (matTranspose R) q)
        (rigidPull R y a) := by
  have hy : y +ᵥ V = translateSet y V := by
    ext x
    simp only [Set.mem_vadd_set, translateSet, Set.mem_ofPred_eq, vadd_eq_add]
    exact exists_congr fun z ↦ and_congr_right' (by rw [add_comm, eq_comm])
  have ha : translateCoeffField y (rigidPull R 0 a) = rigidPull R y a := by
    funext x
    simp only [translateCoeffField, rigidPull, add_zero]
    rfl
  rw [responseJ_image_matVecMul hR, hy, ResponseJ_translateSet_eq_translateCoeffField, ha]

end AnomalousScaling
