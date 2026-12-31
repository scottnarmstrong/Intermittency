module

public import LagrangianIntermittency.Ext.Floor.Neighbour.SineBasis
public import AnomalousScaling.Exports.HomogenizationP3
import SpontaneousStochasticity.Cellpair.SmoothDirichletPoisson
import SpontaneousStochasticity.Localexit.PoissonComparison
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Dirichlet spectral tests for the one-shell response

The scalar cube sine basis and its normalized gradients give complementary
estimates for the low and high frequencies in Step 5b. -/

public section

open MeasureTheory Homogenization SpontaneousStochasticity.Cellpair
open scoped ENNReal InnerProductSpace

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The gradient of a Dirichlet sine mode tests the scalar Fourier coefficient
of a zero-trace function, multiplied by the corresponding eigenvalue. -/
theorem qordSineModeTest (Q : TriadicCube d) (k : CellpairSineIndex d) :
    ∃ e : H10Function (openCubeSet Q), e.toH1Function.toScalarL2 = cellpairSineLp Q k ∧
      ∀ v : H10Function (openCubeSet Q),
        ⟪e.toH1Function.gradToHilbertVectorL2, v.toH1Function.gradToHilbertVectorL2⟫_ℝ =
          cellpairDirichletEigenvalue (cubeScaleFactor Q) k.val *
            ⟪cellpairSineLp Q k, v.toH1Function.toScalarL2⟫_ℝ := by
  let a := cellpairDirichletSine (cubeCenter Q) (cubeScaleFactor Q) k.val
  let hQ := isOpenBoundedConvexDomain_openCubeSet Q
  have hr : 0 < cubeScaleFactor Q := by
    rw [cubeScaleFactor_eq_two_mul_cubeRadius]
    exact mul_pos (by norm_num) (cubeRadius_pos Q)
  have hrad : cubeScaleFactor Q / 2 = cubeRadius Q := by
    rw [cubeScaleFactor_eq_two_mul_cubeRadius]
    ring
  have ha := contDiff_cellpair_dirichlet_sine (cubeCenter Q) (cubeScaleFactor Q) k.val
  have hl (i : Fin d) (x : Vec d) : a (cubeLowerFaceProjection Q i x) = 0 := by
    apply cellpair_dirichlet_sine_eq_zero_of_face _ hr _ _ i
    left
    simp [cubeLowerFaceProjection, cubeLowerFaceCoord_eq_cubeCenter_sub_cubeRadius, hrad]
  have hu (i : Fin d) (x : Vec d) : a (cubeUpperFaceProjection Q i x) = 0 := by
    apply cellpair_dirichlet_sine_eq_zero_of_face _ hr _ _ i
    right
    simp [cubeUpperFaceProjection, cubeUpperFaceCoord_eq_cubeCenter_add_cubeRadius, hrad]
  let e := H10Function.ofContDiffFaceZeroOnOpenCubeSetNoCompact Q ha hl hu
  have he := H10Function.ofContDiffFaceZeroOnOpenCubeSetNoCompact_toFun_ae Q ha hl hu
  refine ⟨e, Lp.ext ((e.toH1Function.coeFn_toScalarL2.trans he).trans
    (cellpairSineLp_ae_eq Q k).symm), ?_⟩
  intro v
  have ha₂ : ContDiff ℝ 2 a := ha.of_le (by simp)
  have hs := SpontaneousStochasticity.Localexit.localexit_smooth_poisson hQ ha₂
  let u := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ (ha₂.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  have hg : e.toH1Function.grad =ᵐ[volume.restrict (openCubeSet Q)] u.grad :=
    h1grad_ae_eq_of_toFun_ae_eq hQ.isOpen he
  rw [L2.inner_def, L2.inner_def]
  have h₁ :
      (fun x ↦ ⟪e.toH1Function.gradToHilbertVectorL2 x, v.toH1Function.gradToHilbertVectorL2 x⟫_ℝ)
        =ᵐ[volume.restrict (openCubeSet Q)]
      fun x ↦ vecDot (u.grad x) (v.toH1Function.grad x) := by
    filter_upwards [e.toH1Function.coeFn_gradToHilbertVectorL2,
      v.toH1Function.coeFn_gradToHilbertVectorL2, hg] with x hex hvx hx
    rw [hex, hvx, HilbertVec.inner_def]
    simp only [hilbertifyVecField, HilbertVec.toVec_ofVec, hx]
  have h₂ : (fun x ↦ ⟪cellpairSineLp Q k x, v.toH1Function.toScalarL2 x⟫_ℝ)
      =ᵐ[volume.restrict (openCubeSet Q)] fun x ↦ a x * v.toH1Function.toFun x := by
    filter_upwards [cellpairSineLp_ae_eq Q k, v.toH1Function.coeFn_toScalarL2] with x hk hvx
    rw [hk, hvx, Real.inner_apply, mul_comm]
  rw [integral_congr_ae h₁, integral_congr_ae h₂, ← integral_const_mul]
  have hw := hs.2 v
  simp only [matVecMul_one] at hw
  change (∫ x in openCubeSet Q, vecDot (u.grad x) (v.toH1Function.grad x)) = _ at hw
  rw [hw]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    change -euclideanCoordLaplacian a x * v.toH1Function.toFun x = _
    rw [neg_laplacian_cellpair_dirichlet_sine]
    exact mul_assoc _ _ _

/-- The squared norm of the Dirichlet function is bounded by the energy of its
low scalar modes plus the gradient energy divided by the cutoff eigenvalue. -/
theorem qordSineCutoff (Q : TriadicCube d) [NeZero d] (v : H10Function (openCubeSet Q))
    (s : Finset (CellpairSineIndex d)) (A : ℝ) (hA : 0 < A)
    (hs : ∀ i ∉ s, A ≤ cellpairDirichletEigenvalue (cubeScaleFactor Q) i.val) :
    ‖v.toH1Function.toScalarL2‖ ^ 2 ≤
      (∑ i ∈ s, ⟪cellpairSineLp Q i, v.toH1Function.toScalarL2⟫_ℝ ^ 2) +
        A⁻¹ * ‖v.toH1Function.gradToHilbertVectorL2‖ ^ 2 := by
  classical
  let f := v.toH1Function.toScalarL2
  let g := v.toH1Function.gradToHilbertVectorL2
  let eig i := cellpairDirichletEigenvalue (cubeScaleFactor Q) (i : CellpairSineIndex d).val
  have hp (i) : 0 < eig i := by
    refine lt_of_lt_of_le ?_ (cellpair_dirichlet_eigenvalue_lower_bound _ i.prop)
    have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    have hR : 0 < cubeScaleFactor Q := by
      rw [cubeScaleFactor_eq_two_mul_cubeRadius]
      exact mul_pos (by norm_num) (cubeRadius_pos Q)
    positivity [Real.pi_pos]
  choose e he htest using qordSineModeTest Q
  let G (i : CellpairSineIndex d) := (Real.sqrt (eig i))⁻¹ • (e i).toH1Function.gradToHilbertVectorL2
  have hort := LagrangianIntermittency.floor_orthonormal_cubeSine Q
  have hg : Orthonormal ℝ G := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [show G i = _ from rfl, show G j = _ from rfl, real_inner_smul_left,
      real_inner_smul_right, htest i (e j), he j, (orthonormal_iff_ite.mp hort) i j]
    split_ifs with h
    · subst j
      rw [mul_one, show cellpairDirichletEigenvalue (cubeScaleFactor Q) i.val =
        (Real.sqrt (eig i)) ^ 2 from (Real.sq_sqrt (hp i).le).symm]
      have hne := (Real.sqrt_pos.2 (hp i)).ne'
      field_simp
    · simp
  have hcoef (i) : ⟪G i, g⟫_ℝ = Real.sqrt (eig i) * ⟪cellpairSineLp Q i, f⟫_ℝ := by
    rw [show G i = _ from rfl, real_inner_smul_left, htest i v, ← mul_assoc,
      show cellpairDirichletEigenvalue (cubeScaleFactor Q) i.val =
        Real.sqrt (eig i) * Real.sqrt (eig i) from (Real.mul_self_sqrt (hp i).le).symm,
      ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.2 (hp i)).ne', one_mul]
  let b := HilbertBasis.mk hort (cellpair_sine_span_topologicalClosure Q).ge
  have hb : (b : CellpairSineIndex d → _) = cellpairSineLp Q := HilbertBasis.coe_mk _ _
  have hparseval : (∑' i, ⟪cellpairSineLp Q i, f⟫_ℝ ^ 2) = ‖f‖ ^ 2 := by
    have h := b.tsum_inner_mul_inner f f
    rw [← real_inner_self_eq_norm_sq, ← h]
    apply tsum_congr
    intro i
    rw [show b i = cellpairSineLp Q i from congrFun hb i, real_inner_comm f, pow_two]
  have hfSum : Summable (fun i ↦ ⟪cellpairSineLp Q i, f⟫_ℝ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hort.inner_products_summable (x := f)
  have hgSum : Summable (fun i ↦ ⟪G i, g⟫_ℝ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hg.inner_products_summable (x := g)
  have htail : (∑' i : {i // i ∉ s}, (inner ℝ (cellpairSineLp Q i.val) f) ^ 2) ≤ A⁻¹ * ‖g‖ ^ 2 := by
    calc
      _ ≤ ∑' i : {i // i ∉ s}, A⁻¹ * ⟪G i.val, g⟫_ℝ ^ 2 := by
        apply (hfSum.subtype _).tsum_le_tsum _ ((hgSum.subtype _).mul_left _)
        intro i
        change (inner ℝ (cellpairSineLp Q i.val) f) ^ 2 ≤ A⁻¹ * (inner ℝ (G i.val) g) ^ 2
        rw [hcoef, mul_pow, Real.sq_sqrt (hp _).le, ← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) (by
          rw [inv_mul_eq_div]
          exact (one_le_div hA).2 (hs _ i.prop))
      _ ≤ _ := by
        rw [tsum_mul_left]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hA.le)
        calc
          _ ≤ ∑' i, (inner ℝ (G i) g) ^ 2 := Summable.tsum_subtype_le (fun i ↦ (inner ℝ (G i) g) ^ 2)
            {i | i ∉ s} (fun _ ↦ sq_nonneg _) hgSum
          _ ≤ _ := by
            simpa only [Real.norm_eq_abs, sq_abs] using hg.tsum_inner_products_le (x := g)
  change ‖f‖ ^ 2 ≤ _ + A⁻¹ * ‖g‖ ^ 2
  rw [← hparseval, ← hfSum.sum_add_tsum_compl (s := s)]
  exact add_le_add_right htail _

end QuenchedIntermittency
