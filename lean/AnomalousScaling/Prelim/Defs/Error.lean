module

public import AnomalousScaling.Model.Core.Structure
public import AnomalousScaling.Prelim.Defs.CoeffFamily
public import AnomalousScaling.Prelim.Defs.Response
public import Homogenization.Book.Ch02.HomogenizationError
import Algsuperdiff.Section3.Provider.ErrorComparison.Monotonicity
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Homogenization.Book.Ch02.Theorems.DeterministicIdentities
import Homogenization.Book.Ch02.Theorems.HomogenizationError.EllipticityControl
import Homogenization.Book.Ch02.Theorems.MatrixExtractionProofs
import Homogenization.Geometry.TriadicCubeTranslation
import Homogenization.Internal.Ch02.Adapters

/-!
# Coarse-grained errors on rotated cubes

AZ §5.1 (`sections/05-preliminaries.tex:21-27`). The homogenization error `ℰ_{s,p,q}(Q; a, σ)`
and the coarse-grained ellipticity constants `λ_{s,q}`, `Λ_{s,q}` of a rotated cube
`Q = R(x + □_l)` are ABK26's functionals of `□_l` at the pulled-back field `a^{R,x}`. The maximum
of ABK26 Definition 2.4 at `a₀ = σ I` is `𝔍` (`05:25`), so `ℰ_s²` is the weighted sum of the
maxima of `𝔍` over `𝒬_k(Q)` (`05:27`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch02
open Algsuperdiff.Section4.Provider.Annular
open scoped Pointwise MatrixOrder

open Algsuperdiff.Section3.Provider.ErrorComparison
  (rpow_half_normalizedBlockResponseMax_le_homogenizationErrorOnCube_infinity_finite
    homogenizationErrorOnCube_infinity_finite_le_of_lt)

namespace AnomalousScaling

variable {d : ℕ}

/-- `ℰ_{s,p,q}(R(x+□_l); a, σ)`, ABK26 Definition 2.4 with `a₀ = σ I`. -/
@[expose] noncomputable def homogError [NeZero d] (s : ℝ) (p q : Ch02.MultiscaleExponent)
    (R : Mat d) (x : Vec d) (l : ℤ) (a : CoeffField d) (σ : ℝ) : ℝ :=
  Ch02.HomogenizationErrorOnCube (originCube d l) s p q (cubeFamily l (rigidPull R x a))
    (σ • (1 : Mat d))

/-- `ℰ_s = ℰ_{s,∞,2}`. -/
@[expose] noncomputable def homogErrorS [NeZero d] (s : ℝ) (R : Mat d) (x : Vec d) (l : ℤ)
    (a : CoeffField d) (σ : ℝ) : ℝ :=
  homogError s .infinity (.finite 2) R x l a σ

/-- `λ_{s,q}(R(x+□_l); a)`, ABK26 (2.48). -/
@[expose] noncomputable def lowerEllipticity (s : ℝ) (q : Ch02.MultiscaleExponent) (R : Mat d)
    (x : Vec d) (l : ℤ) (a : CoeffField d) : ℝ :=
  Ch02.lambdaSq (originCube d l) s q (cubeFamily l (rigidPull R x a))

/-- `Λ_{s,q}(R(x+□_l); a)`, ABK26 (2.48). -/
@[expose] noncomputable def upperEllipticity (s : ℝ) (q : Ch02.MultiscaleExponent) (R : Mat d)
    (x : Vec d) (l : ℤ) (a : CoeffField d) : ℝ :=
  Ch02.LambdaSq (originCube d l) s q (cubeFamily l (rigidPull R x a))

/-! ### Independence of the family -/

private theorem scaleResponse_congr [NeZero d] {F G : TriadicCoeffFamily d} {l : ℤ}
    {a : CoeffField d} (hF : IsFamilyOn F l a) (hG : IsFamilyOn G l a) (n : ℕ)
    (p : Ch02.MultiscaleExponent) (a0 : Mat d) :
    Ch02.scaleResponseAtScale (originCube d l) (l - n) p F a0 =
      Ch02.scaleResponseAtScale (originCube d l) (l - n) p G a0 := by
  have h : ∀ Q ∈ descendantsAtScale (originCube d l) (l - n),
      Ch02.normalizedBlockResponseMax Q F a0 = Ch02.normalizedBlockResponseMax Q G a0 :=
    fun Q hQ ↦ by
    have hQ' := hF.aeeq hG (by lia) hQ
    unfold Ch02.normalizedBlockResponseMax Ch02.normalizedBlockResponseValueSet
    simp only [doubledResponseJ_eq_ofAEEq hQ']
  cases p with
  | finite p =>
    refine congrArg (fun t ↦ Real.rpow t (1 / p)) ?_
    unfold finsetAverageReal
    rw [Finset.sum_congr rfl fun Q hQ ↦ by rw [h Q hQ]]
  | infinity =>
    refine congrArg (fun t ↦ Real.rpow t (1 / 2)) (congrArg sSup (Set.image_congr fun Q hQ ↦ ?_))
    exact h Q hQ

/-- `ℰ_{s,p,q}` can be computed with any family of `a^{R,x}` on `□_l`. -/
theorem homogError_eq [NeZero d] {F : TriadicCoeffFamily d} {R : Mat d} {x : Vec d} {l : ℤ}
    {a : CoeffField d} (hF : IsFamilyOn F l (rigidPull R x a)) (s : ℝ)
    (p q : Ch02.MultiscaleExponent) (σ : ℝ) :
    homogError s p q R x l a σ =
      Ch02.HomogenizationErrorOnCube (originCube d l) s p q F (σ • (1 : Mat d)) := by
  have h := scaleResponse_congr (isFamilyOn_cubeFamily ⟨F, hF⟩) hF
  have hs : (originCube d l).scale = l := rfl
  cases q <;>
    simp only [homogError, Ch02.HomogenizationErrorOnCube, Ch02.HomogenizationError,
      Ch02.HomogenizationErrorFinite, Ch02.HomogenizationErrorInfinity, hs, h]

private theorem coarseMatrixNorms_congr {F G : TriadicCoeffFamily d} {l : ℤ} {a : CoeffField d}
    (hF : IsFamilyOn F l a) (hG : IsFamilyOn G l a) (n : ℕ) :
    Ch02.maxDescendantSigmaStarInvMatrixNormAtScale (originCube d l) (l - n) F =
        Ch02.maxDescendantSigmaStarInvMatrixNormAtScale (originCube d l) (l - n) G ∧
      Ch02.maxDescendantBMatrixNormAtScale (originCube d l) (l - n) F =
        Ch02.maxDescendantBMatrixNormAtScale (originCube d l) (l - n) G := by
  constructor <;> refine congrArg sSup (Set.image_congr fun Q hQ ↦ ?_) <;>
    have hQ' := hF.aeeq hG (by lia) hQ
  · exact congrArg Ch02.matrixNorm (sigmaStarInvCoarse_eq_ofAEEq hQ')
  · exact congrArg Ch02.matrixNorm (bCoarse_eq_ofAEEq hQ')

/-- `λ_{s,q}` can be computed with any family of `a^{R,x}` on `□_l`. -/
theorem lowerEllipticity_eq {F : TriadicCoeffFamily d} {R : Mat d} {x : Vec d} {l : ℤ}
    {a : CoeffField d} (hF : IsFamilyOn F l (rigidPull R x a)) (s : ℝ)
    (q : Ch02.MultiscaleExponent) :
    lowerEllipticity s q R x l a = Ch02.lambdaSq (originCube d l) s q F := by
  have h := fun n ↦ (coarseMatrixNorms_congr (isFamilyOn_cubeFamily ⟨F, hF⟩) hF n).1
  have hs : (originCube d l).scale = l := rfl
  cases q <;>
    simp only [lowerEllipticity, Ch02.lambdaSq, Ch02.lambdaSqFinite, Ch02.lambdaSqInfinity, hs, h]

/-- `Λ_{s,q}` can be computed with any family of `a^{R,x}` on `□_l`. -/
theorem upperEllipticity_eq {F : TriadicCoeffFamily d} {R : Mat d} {x : Vec d} {l : ℤ}
    {a : CoeffField d} (hF : IsFamilyOn F l (rigidPull R x a)) (s : ℝ)
    (q : Ch02.MultiscaleExponent) :
    upperEllipticity s q R x l a = Ch02.LambdaSq (originCube d l) s q F := by
  have h := fun n ↦ (coarseMatrixNorms_congr (isFamilyOn_cubeFamily ⟨F, hF⟩) hF n).2
  have hs : (originCube d l).scale = l := rfl
  cases q <;>
    simp only [upperEllipticity, Ch02.LambdaSq, Ch02.LambdaSqFinite, Ch02.LambdaSqInfinity, hs, h]

/-! ### Invariance under rigid motions -/

/-- `(a^{S,y})^{R,x} = a^{SR, x + Rᵗy}`: pulling back the field by `(S,y)` amounts to moving the
cube, as in `image_rigid_rotCube`; hence the invariance of `ℰ`, `λ` and `Λ` below. -/
theorem rigidPull_rigidPull {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (S : Mat d) (x y : Vec d) (a : CoeffField d) :
    rigidPull R x (rigidPull S y a) =
      rigidPull (S * R) (x + matVecMul (matTranspose R) y) a := by
  funext z
  have h1 : matVecMul (S * R) (z + (x + matVecMul (matTranspose R) y)) =
      matVecMul S (matVecMul R (z + x) + y) := by
    change (S * R).mulVec (z + (x + matVecMul (matTranspose R) y)) =
      S.mulVec (R.mulVec (z + x) + y)
    rw [← Matrix.mulVec_mulVec, ← add_assoc, Matrix.mulVec_add R]
    exact congrArg (fun w ↦ S.mulVec (R.mulVec (z + x) + w)) (matVecMul_matVecMul_transpose hR y)
  have h2 : matTranspose (S * R) = matTranspose R * matTranspose S := Matrix.transpose_mul S R
  simp only [rigidPull, h1, h2, Matrix.mul_assoc]

theorem homogError_rigidPull [NeZero d] {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (S : Mat d) (x y : Vec d) (l : ℤ) (a : CoeffField d) (s : ℝ) (p q : Ch02.MultiscaleExponent)
    (σ : ℝ) :
    homogError s p q R x l (rigidPull S y a) σ =
      homogError s p q (S * R) (x + matVecMul (matTranspose R) y) l a σ := by
  rw [homogError, homogError, rigidPull_rigidPull hR]

/-! ### The maximum of Definition 2.4 is `𝔍` -/

private theorem constantFullBlockMatrixSqrt_scalar [NeZero d] {σ : ℝ} (hσ : 0 < σ) :
    Ch02.constantFullBlockMatrixSqrt (σ • (1 : Mat d)) =
      Matrix.diagonal (Sum.elim (fun _ ↦ Real.sqrt σ) fun _ ↦ (Real.sqrt σ)⁻¹) := by
  have hpos : (0 : Fin d ⊕ Fin d → ℝ) ≤ Sum.elim (fun _ ↦ Real.sqrt σ) fun _ ↦ (Real.sqrt σ)⁻¹ := by
    rintro (i | i) <;> simp [Real.sqrt_nonneg]
  refine CFC.sqrt_unique ?_ (Matrix.PosSemidef.diagonal hpos).nonneg
  have hsm : σ • (1 : Mat d) = scalarMatrix (d := d) σ := by
    ext i j
    simp [scalarMatrix, Matrix.one_apply]
  rw [Matrix.diagonal_mul_diagonal, Ch02.constantFullBlockMatrix, hsm,
    Ch02.constantBlockMatrix_scalarMatrix hσ]
  have h1 : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt hσ.le
  ext (i | i) (j | j) <;> by_cases h : i = j <;>
    simp [toFullBlockMat, scalarMatrix, Matrix.diagonal, h, h1, ← mul_inv]

private theorem normalized_loads [NeZero d] {σ : ℝ} (hσ : 0 < σ) (f g : Vec d) :
    ofFullBlockVec ((Ch02.constantFullBlockMatrixInvSqrt (σ • (1 : Mat d))).mulVec (Sum.elim f g)) =
        ((Real.sqrt σ)⁻¹ • f, Real.sqrt σ • g) ∧
      ofFullBlockVec ((Ch02.constantFullBlockMatrixSqrt (σ • (1 : Mat d))).mulVec (Sum.elim f g)) =
        (Real.sqrt σ • f, (Real.sqrt σ)⁻¹ • g) := by
  have h0 : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
  have hinv : Ch02.constantFullBlockMatrixInvSqrt (σ • (1 : Mat d)) =
      Matrix.diagonal (Sum.elim (fun _ ↦ (Real.sqrt σ)⁻¹) fun _ ↦ Real.sqrt σ) := by
    rw [Ch02.constantFullBlockMatrixInvSqrt, constantFullBlockMatrixSqrt_scalar hσ]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun i ↦ by cases i <;> simp [h0])
  rw [hinv, constantFullBlockMatrixSqrt_scalar hσ]
  constructor <;> refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    simp [ofFullBlockVec, Matrix.mulVec_diagonal]

private theorem responseJ_homogeneous (U : Domain d) (a : CoeffOn U) (c : ℝ) (p q : Vec d) :
    responseJ U a (c • p) (c • q) = c ^ 2 * responseJ U a p q := by
  have h1 : ∀ (M : Mat d) (v : Vec d), matVecMul M (c • v) = c • matVecMul M v :=
    fun M v ↦ Matrix.mulVec_smul M c v
  have h2 : ∀ v w : Vec d, vecDot (c • v) (c • w) = c ^ 2 * vecDot v w := fun v w ↦ by
    change dotProduct (c • v) (c • w) = c ^ 2 * dotProduct v w
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, sq]
  rw [responseJ_eq_coarseMatrices_formula_canonical, responseJ_eq_coarseMatrices_formula_canonical]
  simp only [h1, ← smul_add, h2]
  ring

/-- The maximum of ABK26 Definition 2.4 on a cube at `a₀ = σ I` is `𝔍` (`05:25`). -/
theorem normalizedBlockResponseMax_eq_coarseJ [NeZero d] (F : TriadicCoeffFamily d)
    (Q : TriadicCube d) {σ : ℝ} (hσ : 0 < σ) :
    Ch02.normalizedBlockResponseMax Q F (σ • (1 : Mat d)) =
      coarseJ (openCubeSet Q) (F.coeffOn Q).toCoeffField σ := by
  set U := cubeDomain Q with hU
  set c := F.coeffOn Q with hc
  -- `K b u = J(Q, σ^{-1/2}u, σ^{1/2}u; b)`
  set K : CoeffOn U → Vec d → ℝ :=
    fun b u ↦ responseJ U b ((Real.sqrt σ)⁻¹ • u) (Real.sqrt σ • u) with hK
  have hKhom : ∀ (b : CoeffOn U) (t : ℝ) (u : Vec d), K b (t • u) = t ^ 2 * K b u := fun b t u ↦ by
    simp only [hK, smul_comm _ t u]
    exact responseJ_homogeneous U b t _ _
  have hdouble : ∀ f g : Vec d,
      doubledResponseJ U c
          (ofFullBlockVec ((Ch02.constantFullBlockMatrixInvSqrt (σ • (1 : Mat d))).mulVec
            (Sum.elim f g)))
          (ofFullBlockVec ((Ch02.constantFullBlockMatrixSqrt (σ • (1 : Mat d))).mulVec
            (Sum.elim f g))) =
        (1 / 2) * K c (f - g) + (1 / 2) * K c.transpose (f + g) := fun f g ↦ by
    rw [(normalized_loads hσ f g).1, (normalized_loads hσ f g).2,
      doubledResponseJ_eq_half_responseJ_adjoint_sum]
    simp only [hK, smul_sub, smul_add, add_comm ((Real.sqrt σ)⁻¹ • g)]
  have hnormsq : ∀ f g : Vec d,
      Ch02.fullBlockVecNormSq (Sum.elim f g) = vecNormSq f + vecNormSq g := fun f g ↦ by
    simp [Ch02.fullBlockVecNormSq, vecNormSq, vecDot, Fintype.sum_sum_type, sq]
  have hcoarse : ∀ e : Vec d,
      max (ResponseJ (openCubeSet Q) ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) c.toCoeffField)
        (ResponseJ (openCubeSet Q) ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e)
          (adjointCoeffField c.toCoeffField)) = max (K c e) (K c.transpose e) := fun e ↦ by
    simp only [hK, Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ]
    rfl
  have hbdd : BddAbove (Ch02.normalizedBlockResponseValueSet Q F (σ • (1 : Mat d))) :=
    normalizedBlockResponseValueSet_bddAbove_of_mem_descendantsAtScale F _
      (show Q ∈ descendantsAtScale Q Q.scale by simp)
  -- each scalar response at a unit vector is a block response
  have hmem : ∀ e : Vec d, vecNorm e = 1 →
      K c e ∈ Ch02.normalizedBlockResponseValueSet Q F (σ • (1 : Mat d)) ∧
        K c.transpose e ∈ Ch02.normalizedBlockResponseValueSet Q F (σ • (1 : Mat d)) :=
      fun e he ↦ by
    have he1 : vecNormSq e = 1 := by rw [← vecNorm_sq_eq_vecNormSq, he, one_pow]
    set t : ℝ := Real.sqrt 2 / 2 with ht
    have ht2 : t ^ 2 = 1 / 2 := by
      rw [ht, div_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hsq : ∀ r : ℝ, r ^ 2 = 1 / 2 → vecNormSq (r • e) = 1 / 2 := fun r hr ↦ by
      have h : vecNormSq (r • e) = r ^ 2 * vecNormSq e := by
        simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h, hr, he1, mul_one]
    have h2t : (2 * t) ^ 2 = 2 := by rw [mul_pow, ht2]; norm_num
    have hzero : ∀ b : CoeffOn U, K b 0 = 0 := fun b ↦ by simpa using hKhom b 0 0
    constructor
    · refine ⟨Sum.elim (t • e) ((-t) • e), ?_, ?_⟩
      · rw [hnormsq, hsq t ht2, hsq (-t) (by rwa [neg_sq])]; norm_num
      · refine Eq.trans ?_ (hdouble _ _).symm
        rw [show t • e - (-t) • e = (2 * t) • e by module,
          show t • e + (-t) • e = 0 by module, hKhom, h2t, hzero]
        ring
    · refine ⟨Sum.elim (t • e) (t • e), ?_, ?_⟩
      · rw [hnormsq, hsq t ht2]; norm_num
      · refine Eq.trans ?_ (hdouble _ _).symm
        rw [sub_self, show t • e + t • e = (2 * t) • e by module, hKhom, h2t, hzero]
        ring
  have hbddJ : BddAbove (coarseJValueSet (openCubeSet Q) c.toCoeffField σ) := by
    refine ⟨Ch02.normalizedBlockResponseMax Q F (σ • (1 : Mat d)), ?_⟩
    rintro m ⟨e, he, rfl⟩
    rw [hcoarse]
    exact max_le (le_csSup hbdd (hmem e he).1) (le_csSup hbdd (hmem e he).2)
  have hJ : 0 ≤ coarseJ (openCubeSet Q) c.toCoeffField σ := coarseJ_nonneg ..
  have hKle : ∀ u : Vec d, K c u ≤ vecNormSq u * coarseJ (openCubeSet Q) c.toCoeffField σ ∧
      K c.transpose u ≤ vecNormSq u * coarseJ (openCubeSet Q) c.toCoeffField σ := fun u ↦ by
    by_cases hu : u = 0
    · have h0 : ∀ b : CoeffOn U, K b 0 = 0 := fun b ↦ by simpa using hKhom b 0 0
      simp [hu, h0, vecNormSq, vecDot]
    have hn : 0 < vecNorm u := by
      refine lt_of_le_of_ne (vecNorm_nonneg u) fun h ↦ hu (funext fun i ↦ ?_)
      have h' : ∑ j, u j * u j = 0 := by
        change vecNormSq u = 0
        rw [← vecNorm_sq_eq_vecNormSq, ← h]; norm_num
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
        fun j _ ↦ mul_self_nonneg (u j)).1 h' i (Finset.mem_univ i))
    set e := (vecNorm u)⁻¹ • u with he
    have hue : u = vecNorm u • e := by rw [he, smul_inv_smul₀ hn.ne']
    have he1 : vecNorm e = 1 := by
      have h : vecNormSq e = (vecNorm u)⁻¹ ^ 2 * vecNormSq u := by
        simp only [he, vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [← vecNorm_sq_eq_vecNormSq, ← vecNorm_sq_eq_vecNormSq, ← mul_pow,
        inv_mul_cancel₀ hn.ne'] at h
      exact (pow_eq_one_iff_of_nonneg (vecNorm_nonneg e) two_ne_zero).1 (h.trans (one_pow 2))
    have hle : max (K c e) (K c.transpose e) ≤ coarseJ (openCubeSet Q) c.toCoeffField σ :=
      le_csSup hbddJ ⟨e, he1, (hcoarse e).symm⟩
    have hsc : ∀ b : CoeffOn U, K b u = vecNormSq u * K b e := fun b ↦ by
      conv_lhs => rw [hue]
      rw [hKhom, vecNorm_sq_eq_vecNormSq]
    rw [hsc, hsc]
    exact ⟨mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hle) (vecNormSq_nonneg u),
      mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hle) (vecNormSq_nonneg u)⟩
  refine le_antisymm (Real.sSup_le ?_ hJ) (Real.sSup_le ?_ (normalizedBlockResponseMax_nonneg ..))
  · rintro m ⟨e, he, rfl⟩
    set f : Vec d := fun i ↦ e (Sum.inl i) with hf
    set g : Vec d := fun i ↦ e (Sum.inr i) with hg
    have hefg : e = Sum.elim f g := (Sum.elim_comp_inl_inr e).symm
    rw [hefg, hnormsq] at he
    rw [hefg]
    refine (hdouble f g).le.trans ?_
    have hpar : vecNormSq (f - g) + vecNormSq (f + g) = 2 * (vecNormSq f + vecNormSq g) := by
      simp only [vecNormSq, vecDot, Pi.sub_apply, Pi.add_apply, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 := (hKle (f - g)).1
    have h2 := (hKle (f + g)).2
    have h3 : (vecNormSq (f - g) + vecNormSq (f + g)) *
        coarseJ (openCubeSet Q) c.toCoeffField σ =
        2 * coarseJ (openCubeSet Q) c.toCoeffField σ := by
      rw [hpar, he, mul_one]
    linarith only [h1, h2, h3]
  · rintro m ⟨e, he, rfl⟩
    rw [hcoarse]
    exact max_le (le_csSup hbdd (hmem e he).1) (le_csSup hbdd (hmem e he).2)

/-! ### The formula for `ℰ_s` -/

/-- `𝔍` of the subcube `R(x + 3^k z + □_k)` is ABK26's one-cube maximum on the triadic cube
`3^k z + □_k` for a family of `a^{R,x}`. -/
private theorem coarseJ_subcube [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l k : ℤ} {a : CoeffField d}
    {F : TriadicCoeffFamily d} (hF : IsFamilyOn F l (rigidPull R x a)) (hk : k ≤ l)
    {z : Fin d → ℤ} (hz : (⟨k, z⟩ : TriadicCube d) ∈ descendantsAtScale (originCube d l) k)
    {σ : ℝ} (hσ : 0 < σ) :
    coarseJ (rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k) a σ =
      Ch02.normalizedBlockResponseMax ⟨k, z⟩ F (σ • (1 : Mat d)) := by
  have hset : rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k =
      matVecMul R '' (x +ᵥ openCubeSet (⟨k, z⟩ : TriadicCube d)) := by
    have h : openCubeSet (⟨k, z⟩ : TriadicCube d) =
        ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) +ᵥ openCubeSet (originCube d k) := by
      rw [openCubeSet_eq_translateSet_originCube_of_triadicCube]
      ext y
      rw [mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
        neg_add_eq_sub]
      have hs : triadicCubeShift (⟨k, z⟩ : TriadicCube d) =
          (3 : ℝ) ^ k • fun i ↦ (z i : ℝ) := funext fun i ↦ by
        simp [triadicCubeShift, cubeScaleFactor, mul_comm]
      rw [hs]
    rw [h, vadd_vadd]
    rfl
  rw [hset, coarseJ_image_rigid hR, normalizedBlockResponseMax_eq_coarseJ F _ hσ,
    coarseJ_congr_ae (hF.coeffOn_aeeq hk hz)]

/-- The maximum over `𝒬_k(Q)` of `𝔍` is ABK26's maximum over the descendants of `□_l`. -/
theorem sSup_coarseJ_triadicSubcubes [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l k : ℤ} {a : CoeffField d}
    {F : TriadicCoeffFamily d} (hF : IsFamilyOn F l (rigidPull R x a)) (hk : k ≤ l)
    {σ : ℝ} (hσ : 0 < σ) :
    sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes R x l k) =
      Ch02.maxDescendantNormalizedBlockResponseAtScale (originCube d l) k F (σ • (1 : Mat d)) := by
  have hmem : ∀ z : Fin d → ℤ,
      z ∈ cellIndex d k l ↔ (⟨k, z⟩ : TriadicCube d) ∈ descendantsAtScale (originCube d l) k :=
    fun z ↦ by
      rw [mem_descendantsAtScale_originCube_iff hk]
      exact ⟨fun h ↦ ⟨rfl, h⟩, And.right⟩
  refine congrArg sSup (Set.ext fun m ↦ ?_)
  constructor
  · rintro ⟨Q, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨⟨k, z⟩, (hmem z).1 hz, (coarseJ_subcube hR hF hk ((hmem z).1 hz) hσ).symm⟩
  · rintro ⟨⟨k', z⟩, hQ, rfl⟩
    obtain rfl : k' = k := scale_eq_of_mem_descendantsAtScale_originCube hk hQ
    exact ⟨_, ⟨z, (hmem z).2 hQ, rfl⟩, coarseJ_subcube hR hF hk hQ hσ⟩

/-- **`05:27`**: `ℰ_s(Q;a,σ)²` is the sum over `k ≤ l` of the maxima of `𝔍(·;a,σ)` over `𝒬_k(Q)`
with the weights `(1 - 3^{-2s}) 3^{-2s(l-k)}` (here `n = l - k`). The summability of the series
is part of the statement. -/
theorem hasSum_homogErrorS_sq [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    HasSum (fun n : ℕ ↦ (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * n) *
        sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes R x l (l - n)))
      (homogErrorS s R x l a σ ^ 2) := by
  have hF := isFamilyOn_cubeFamily (exists_isFamilyOn_rigidPull hR ha)
  set F := cubeFamily l (rigidPull R x a) with hFdef
  set a0 := σ • (1 : Mat d) with ha0
  set S : ℕ → ℝ := fun n ↦
    Ch02.scaleResponseAtScale (originCube d l) (l - n) .infinity F a0 with hS
  have hsum : Summable fun n ↦ Ch02.geometricWeight s 2 n * Real.rpow (S n) 2 :=
    Algsuperdiff.Section3.Provider.ErrorComparison.summable_geometricWeight_mul_scaleResponse_rpow
      (originCube d l) F a0 hs two_pos
  have hterm : ∀ n : ℕ, Ch02.geometricWeight s 2 n * Real.rpow (S n) 2 =
      (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * n) *
        sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes R x l (l - n)) := fun n ↦ by
    have hk : l - (n : ℤ) ≤ l := by lia
    have hM : 0 ≤
        Ch02.maxDescendantNormalizedBlockResponseAtScale (originCube d l) (l - n) F a0 := by
      rw [← sSup_coarseJ_triadicSubcubes hR hF hk hσ]
      exact Real.sSup_nonneg (by rintro _ ⟨Q, _, rfl⟩; exact coarseJ_nonneg ..)
    have hSn : Real.rpow (S n) 2 =
        Ch02.maxDescendantNormalizedBlockResponseAtScale (originCube d l) (l - n) F a0 := by
      change ((Ch02.maxDescendantNormalizedBlockResponseAtScale (originCube d l) (l - n) F a0)
        ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = _
      rw [← Real.rpow_mul hM]; norm_num
    rw [hSn, sSup_coarseJ_triadicSubcubes hR hF hk hσ]
    unfold Ch02.geometricWeight Ch02.geometricDiscount
    change (1 - (3 : ℝ) ^ (-s * 2)) * (3 : ℝ) ^ (-s * 2 * (n : ℝ)) * _ = _
    rw [show -s * 2 = -(2 * s) by ring]
  have hval : homogErrorS s R x l a σ ^ 2 =
      ∑' n, Ch02.geometricWeight s 2 n * Real.rpow (S n) 2 := by
    have h0 : 0 ≤ ∑' n, Ch02.geometricWeight s 2 n * Real.rpow (S n) 2 := by
      refine tsum_nonneg fun n ↦ (hterm n).symm ▸ mul_nonneg (mul_nonneg ?_ (by positivity)) ?_
      · exact sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
      · exact Real.sSup_nonneg (by rintro _ ⟨Q, _, rfl⟩; exact coarseJ_nonneg ..)
    change ((∑' n, Ch02.geometricWeight s 2 n * Real.rpow (S n) 2) ^ (1 / 2 : ℝ)) ^ 2 = _
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h0]
  rw [hval, ← funext hterm]
  exact hsum.hasSum

theorem homogErrorS_nonneg [NeZero d] {s : ℝ} (hs : 0 < s) (R : Mat d) (x : Vec d) (l : ℤ)
    (a : CoeffField d) (σ : ℝ) : 0 ≤ homogErrorS s R x l a σ := by
  set F := cubeFamily l (rigidPull R x a)
  refine Real.rpow_nonneg (tsum_nonneg fun n ↦ mul_nonneg ?_ (Real.rpow_nonneg ?_ _)) _
  · simpa [geometricWeight_eq_old] using
      Homogenization.geometricWeight_nonneg (s := s) (q := 2) n (by positivity : 0 ≤ s * 2)
  · exact Algsuperdiff.Section3.Provider.ErrorComparison.scaleResponse_depth_nonneg
      (originCube d l) F _ n

/-- **`05:27`**, (2.54): `𝔍(Q;a,σ) ≤ ℰ_s(Q;a,σ)²`. -/
theorem coarseJ_le_homogErrorS_sq [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    coarseJ (rotCube R x l) a σ ≤ homogErrorS s R x l a σ ^ 2 := by
  have hF := isFamilyOn_cubeFamily (exists_isFamilyOn_rigidPull hR ha)
  set F := cubeFamily l (rigidPull R x a)
  have hJ : coarseJ (rotCube R x l) a σ =
      Ch02.normalizedBlockResponseMax (originCube d l) F (σ • (1 : Mat d)) := by
    rw [show rotCube R x l = matVecMul R '' (x +ᵥ openCubeSet (originCube d l)) from rfl,
      coarseJ_image_rigid hR, normalizedBlockResponseMax_eq_coarseJ F _ hσ]
    exact (coarseJ_congr_ae hF σ).symm
  have h : Real.rpow (Ch02.normalizedBlockResponseMax (originCube d l) F (σ • (1 : Mat d)))
      (1 / 2) ≤ homogErrorS s R x l a σ :=
    rpow_half_normalizedBlockResponseMax_le_homogenizationErrorOnCube_infinity_finite
      (originCube d l) F (σ • (1 : Mat d)) hs one_le_two
  rw [← hJ] at h
  change coarseJ (rotCube R x l) a σ ^ (1 / 2 : ℝ) ≤ _ at h
  rw [← Real.sqrt_eq_rpow] at h
  have h0 := coarseJ_nonneg (rotCube R x l) a σ
  calc coarseJ (rotCube R x l) a σ = Real.sqrt (coarseJ (rotCube R x l) a σ) ^ 2 :=
        (Real.sq_sqrt h0).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- **`05:27`**: `ℰ_s` decreases in `s`. -/
theorem homogErrorS_antitone [NeZero d] {s t : ℝ} (ht : 0 < t) (hts : t ≤ s) (R : Mat d)
    (x : Vec d) (l : ℤ) (a : CoeffField d) (σ : ℝ) :
    homogErrorS s R x l a σ ≤ homogErrorS t R x l a σ := by
  rcases hts.eq_or_lt with rfl | h
  · exact le_rfl
  exact homogenizationErrorOnCube_infinity_finite_le_of_lt
    (originCube d l) _ _ ht h one_le_two

end AnomalousScaling
