module

public import AnomalousScaling.Model.Core.Solution
public import AnomalousScaling.Prelim.Defs.Rotation
import Homogenization.Ambient.CoefficientFieldHilbert
import Homogenization.Geometry.ConvexDomain
import Homogenization.Sobolev.H1.Translation
import all AnomalousScaling.Prelim.Defs.Rotation

/-!
# The solution operator under rigid motions

AZ Lemma `l.pre.pullback`(b), first part (`sections/05-preliminaries.tex:41-45,53`):
`F(R(y+□_l), ξ, g; a)(R(x+y)) = F(□_l, Rᵗξ, g^{R,y}; a^{R,y})(x) + ξ·Ry`, with the
corresponding identities for the gradient and for its averages.  They are stated for any bounded
open convex `U` and `V = T⁻¹U`, `T x = R(x+y)`; the paper's case is `U = R(y+□_l)`, `V = □_l`
(`cube_zero_eq_preimage_rotCube`).
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open scoped Pointwise ENNReal

namespace AnomalousScaling

variable {d : ℕ}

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
theorem IsUniformlyElliptic.rigidPull {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {y : Vec d} {U V : Set (Vec d)} (hV : V = (fun x ↦ matVecMul R (x + y)) ⁻¹' U)
    {a : CoeffField d} (ha : IsUniformlyElliptic U a) :
    IsUniformlyElliptic V (AnomalousScaling.rigidPull R y a) := by
  have hmp := measurePreserving_cubeMotion hR y hV
  refine ⟨fun i j ↦ ?_, ?_⟩
  · have h : (fun x ↦ AnomalousScaling.rigidPull R y a x i j) =
        ∑ k, ∑ m, (R m i * R k j) • fun x ↦ a (matVecMul R (x + y)) m k := by
      funext x
      simp only [AnomalousScaling.rigidPull, Matrix.mul_apply, matTranspose, Matrix.transpose_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h]
    exact memLp_finsetSum' _ fun k _ ↦ memLp_finsetSum' _ fun m _ ↦
      ((ha.1 m k).comp_measurePreserving hmp).const_smul _
  · obtain ⟨lam, hlam, hco⟩ := ha.2
    refine ⟨lam, hlam, ?_⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae hco] with x hx ζ
    have h1 : vecNormSq (matVecMul R ζ) = vecNormSq ζ := vecDot_matVecMul_orthogonal hR ζ ζ
    have h2 : matVecMul (AnomalousScaling.rigidPull R y a x) ζ = matVecMul (matTranspose R)
        (matVecMul (a (matVecMul R (x + y))) (matVecMul R ζ)) := by
      change (matTranspose R * a (matVecMul R (x + y)) * R).mulVec ζ =
        (matTranspose R).mulVec ((a (matVecMul R (x + y))).mulVec (R.mulVec ζ))
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h2, ← h1, ← vecDot_matVecMul_orthogonal hR ζ, matVecMul_matVecMul_transpose hR]
    exact hx _

/-- The rotated cube is a bounded open convex set. -/
theorem isOpenBoundedConvexDomain_rotCube {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (y : Vec d) (l : ℤ) : IsOpenBoundedConvexDomain (rotCube R y l) := by
  refine ⟨(rotCube_isDomain hR y l).1, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := (rotCube_isDomain hR y l).2.1.exists_norm_le
    refine ⟨max C 1, lt_max_of_lt_right one_pos, fun x hx i ↦ ?_⟩
    exact (norm_le_pi_norm x i).trans ((hC x hx).trans (le_max_left _ _))
  · have h : Convex ℝ (cube y l) :=
      (isOpenBoundedConvexDomain_openCubeSet (originCube d l)).convex.vadd y
    exact h.linear_image (Matrix.mulVecLin R)

/-- `□_l` is a bounded open convex set. -/
theorem isOpenBoundedConvexDomain_cube_zero (l : ℤ) :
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
      refine ⟨(H10Function.rotatePull hR hrot u).translate (-y), funext fun x ↦ ?_,
        funext fun x ↦ ?_⟩
      · change (H1Function.rotatePull hR hrot u.toH1Function).toFun (x - -y) = _
        rw [H1Function.rotatePull_toFun, sub_neg_eq_add]
      · change (H1Function.rotatePull hR hrot u.toH1Function).grad (x - -y) = _
        rw [H1Function.rotatePull_grad, sub_neg_eq_add]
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

/-- **`l.pre.pullback`(b), the identity for `F`**: with `T x = R(x+y)` and `V = T⁻¹U`, for a.e.
`x ∈ V`, `F(U, ξ, g; a)(T x) = F(V, Rᵗξ, g^{R,y}; a^{R,y})(x) + ξ·Ry`, where
`F = ℓ_ξ + (F - ℓ_ξ)`; and `∇F(V, …)(x) = Rᵗ ∇F(U, …)(T x)`. -/
theorem solution_rigidPull [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (y : Vec d) {U V : Set (Vec d)}
    (hUc : IsOpenBoundedConvexDomain U) (hVc : IsOpenBoundedConvexDomain V)
    (hV : V = (fun x ↦ matVecMul R (x + y)) ⁻¹' U)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hC : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty)
    {a : CoeffField d} (ha : IsUniformlyElliptic U a)
    (ha' : IsUniformlyElliptic V (rigidPull R y a)) (ξ : Vec d)
    (g : VectorL2 U) (g' : VectorL2 V)
    (hg : ∀ᵐ x ∂volume.restrict V, g' x = rigidPullVec R y g x) :
    (∀ᵐ x ∂volume.restrict V,
        vecDot ξ (matVecMul R (x + y)) +
            ZeroTraceSobolev.toL2 (solutionZeroTrace _ hU a ha ξ g) (matVecMul R (x + y)) =
          vecDot (matVecMul (matTranspose R) ξ) x +
              ZeroTraceSobolev.toL2
                (solutionZeroTrace _ hC _ ha' (matVecMul (matTranspose R) ξ) g') x +
            vecDot ξ (matVecMul R y)) ∧
      ∀ᵐ x ∂volume.restrict V,
        solutionGrad _ hC _ ha' (matVecMul (matTranspose R) ξ) g' x =
          matVecMul (matTranspose R) (solutionGrad _ hU a ha ξ g (matVecMul R (x + y))) := by
  have hmp := measurePreserving_cubeMotion hR y hV
  set w := solutionZeroTrace _ hU a ha ξ g with hw
  have hsol : IsWeakSolution U a ξ g w := (eq_solution_iff _ hU a ha ξ g w).1 hw
  obtain ⟨w', hw1, hw2⟩ := exists_zeroTrace_rigidPull hR y hUc hV w
  have hsol' : IsWeakSolution V (rigidPull R y a) (matVecMul (matTranspose R) ξ) g' w' := by
    intro v
    have hback : U = (fun z ↦ matVecMul (matTranspose R) (z + -matVecMul R y)) ⁻¹' V := by
      have h : ∀ x, matVecMul (matTranspose R) (matVecMul R (x + y) + -matVecMul R y) = x := by
        intro x
        rw [show matVecMul R (x + y) = matVecMul R x + matVecMul R y from Matrix.mulVec_add R x y,
          add_neg_cancel_right, matVecMul_transpose_matVecMul hR]
      ext z
      obtain ⟨x, rfl⟩ := (rigidHomeo hR y).surjective z
      change matVecMul R (x + y) ∈ U ↔
        matVecMul (matTranspose R) (matVecMul R (x + y) + -matVecMul R y) ∈ V
      rw [h x]
      exact (Set.ext_iff.1 hV x).symm
    obtain ⟨v₀, -, hv0⟩ := exists_zeroTrace_rigidPull (orthogonal_transpose_mem hR)
      (-matVecMul R y) hVc hback v
    have hv : ∀ᵐ x ∂volume.restrict V,
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x =
          matVecMul (matTranspose R) (hilbertVectorL2ToVectorL2
            (ZeroTraceSobolev.gradient v₀) (matVecMul R (x + y))) := by
      filter_upwards [hmp.quasiMeasurePreserving.ae hv0] with x hx
      have h : matVecMul (matTranspose R) (matVecMul R (x + y) + -matVecMul R y) = x := by
        rw [show matVecMul R (x + y) = matVecMul R x + matVecMul R y from Matrix.mulVec_add R x y,
          add_neg_cancel_right, matVecMul_transpose_matVecMul hR]
      rw [hx, h, show matTranspose (matTranspose R) = R from Matrix.transpose_transpose R,
        matVecMul_transpose_matVecMul hR]
    have hemb : MeasurableEmbedding fun x : Vec d ↦ matVecMul R (x + y) :=
      (rigidHomeo hR y).measurableEmbedding
    have h1 : (∫ x in V, vecDot
          (matVecMul (rigidPull R y a x) (matVecMul (matTranspose R) ξ +
            hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w') x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)) =
        ∫ z in U, vecDot
          (matVecMul (a z) (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) z))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v₀) z) := by
      rw [← hmp.integral_comp hemb]
      refine integral_congr_ae ?_
      filter_upwards [hw2, hv] with x hx hx'
      have hflux : ∀ q : Vec d, matVecMul (rigidPull R y a x) (matVecMul (matTranspose R) q) =
          matVecMul (matTranspose R) (matVecMul (a (matVecMul R (x + y))) q) := fun q ↦ by
        change (matTranspose R * a (matVecMul R (x + y)) * R).mulVec ((matTranspose R).mulVec q) =
          (matTranspose R).mulVec ((a (matVecMul R (x + y))).mulVec q)
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, orthogonal_mul_transpose hR,
          Matrix.mul_one, Matrix.mulVec_mulVec]
      have hadd : ∀ p q : Vec d, matVecMul (matTranspose R) p + matVecMul (matTranspose R) q =
          matVecMul (matTranspose R) (p + q) := fun p q ↦ (Matrix.mulVec_add _ p q).symm
      rw [hx, hx', hadd, hflux, vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR)]
    have h2 : (∫ x in V, vecDot (g' x)
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)) =
        ∫ z in U, vecDot (g z)
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v₀) z) := by
      rw [← hmp.integral_comp hemb]
      refine integral_congr_ae ?_
      filter_upwards [hg, hv] with x hx hx'
      rw [hx, hx', rigidPullVec, vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR)]
    rw [h1, h2]
    exact hsol v₀
  obtain rfl := (eq_solution_iff _ hC _ ha' _ g' w').2 hsol'
  refine ⟨?_, ?_⟩
  · filter_upwards [hw1] with x hx
    have h : vecDot ξ (matVecMul R x) = vecDot (matVecMul (matTranspose R) ξ) x := by
      rw [← vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR) ξ,
        matVecMul_transpose_matVecMul hR]
    have hadd : matVecMul R (x + y) = matVecMul R x + matVecMul R y := Matrix.mulVec_add R x y
    have hdot : vecDot ξ (matVecMul R x + matVecMul R y) =
        vecDot ξ (matVecMul R x) + vecDot ξ (matVecMul R y) := dotProduct_add _ _ _
    rw [hx, hadd, hdot, h]
    ring
  · filter_upwards [hw2] with x hx
    rw [solutionGrad, solutionGrad, hx]
    exact (Matrix.mulVec_add _ _ _).symm

/-- **Averages of gradients under a rigid motion**:
`(∇F(U, ξ, 0; a))_{TS} = R (∇F(V, Rᵗξ, 0; a^{R,y}))_S` for `T x = R(x+y)`, `V = T⁻¹U`, `S ⊆ V`. -/
theorem volumeAverageVec_solutionGrad_rigidPull [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (y : Vec d) {U V : Set (Vec d)}
    (hUc : IsOpenBoundedConvexDomain U) (hVc : IsOpenBoundedConvexDomain V)
    (hV : V = (fun x ↦ matVecMul R (x + y)) ⁻¹' U)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hC : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty)
    {a : CoeffField d} (ha : IsUniformlyElliptic U a)
    (ha' : IsUniformlyElliptic V (rigidPull R y a)) (ξ : Vec d)
    {S : Set (Vec d)} (hS : S ⊆ V) :
    volumeAverageVec ((fun x ↦ matVecMul R (x + y)) '' S) (solutionGrad _ hU a ha ξ 0) =
      matVecMul R (volumeAverageVec S
        (solutionGrad _ hC _ ha' (matVecMul (matTranspose R) ξ) 0)) := by
  have hg : ∀ᵐ x ∂volume.restrict V,
      (0 : VectorL2 V) x = rigidPullVec R y (0 : VectorL2 U) x := by
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict V),
      (measurePreserving_cubeMotion hR y hV).quasiMeasurePreserving.ae
        (Lp.coeFn_zero (Vec d) 2 (volume.restrict U))] with x h1 h2
    rw [h1, rigidPullVec, h2]
    exact (Matrix.mulVec_zero (matTranspose R)).symm
  have hgrad := (solution_rigidPull hR y hUc hVc hV hU hC ha ha' ξ 0 0 hg).2
  set G := solutionGrad _ hU a ha ξ 0 with hG
  set G' := solutionGrad _ hC _ ha' (matVecMul (matTranspose R) ξ) 0 with hG'
  have hfin : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 hC.2.1.measure_lt_top.ne
  have hint : ∀ i, Integrable (fun x ↦ G' x i) (volume.restrict S) := fun i ↦ by
    refine IntegrableOn.mono_set (s := S) (t := V) ?_ hS
    refine (integrable_const _).add ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
      (Lp.memLp _)).integrable one_le_two
  have hemb : MeasurableEmbedding fun x : Vec d ↦ matVecMul R (x + y) :=
    (rigidHomeo hR y).measurableEmbedding
  have hpre : (fun x ↦ matVecMul R (x + y)) ⁻¹' ((fun x ↦ matVecMul R (x + y)) '' S) = S :=
    (rigidHomeo hR y).injective.preimage_image S
  have hmp : MeasurePreserving (fun x ↦ matVecMul R (x + y)) (volume.restrict S)
      (volume.restrict ((fun x ↦ matVecMul R (x + y)) '' S)) :=
    measurePreserving_cubeMotion hR y hpre.symm
  have hvol : volume ((fun x ↦ matVecMul R (x + y)) '' S) = volume S := by
    have h := hmp.measure_preimage_emb hemb Set.univ
    simpa only [Set.preimage_univ, Measure.restrict_apply_univ] using h.symm
  have hae : ∀ᵐ x ∂volume.restrict S, G (matVecMul R (x + y)) = matVecMul R (G' x) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS hgrad] with x hx
    rw [hx, matVecMul_matVecMul_transpose hR]
  funext i
  change volumeAverage ((fun x ↦ matVecMul R (x + y)) '' S) (fun x ↦ G x i) =
    ∑ j, R i j * volumeAverage S (fun x ↦ G' x j)
  have hI : (∫ z in (fun x ↦ matVecMul R (x + y)) '' S, G z i) =
      ∑ j, R i j * ∫ x in S, G' x j := by
    rw [← hmp.integral_comp hemb]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ ↦ (hint j).const_mul (R i j)]
    exact integral_congr_ae (hae.mono fun x hx ↦ congrFun hx i)
  simp only [volumeAverage, hvol, hI, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end AnomalousScaling
