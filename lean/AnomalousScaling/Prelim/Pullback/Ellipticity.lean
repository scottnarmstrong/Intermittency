module

public import AnomalousScaling.Prelim.Pullback.Response
import Homogenization.Book.Ch02.Theorems.MatrixExtractionProofs
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Basic
import Homogenization.Geometry.ConvexDomain
import Homogenization.Internal.Ch02.Adapters

/-!
# Measurability of `λ_{s,q}` and `Λ_{s,q}`

The multiscale ellipticity constants of a random field with continuous realizations and symmetric
part `ν I` are measurable (AZ, `sections/05-preliminaries.tex:29-31`): the coarse matrices
`σ_*^{-1}` and `b` are read off from `J`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02

namespace AnomalousScaling

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private theorem measurable_matrixNorm_of_quadratic {M : Ω → Mat d} (hM : ∀ ω, (M ω).IsSymm)
    (hq : ∀ v : Vec d, Measurable fun ω ↦ vecDot v (matVecMul (M ω) v)) :
    Measurable fun ω ↦ matrixNorm (M ω) := by
  have hbil : ∀ (ω : Ω) (i j : Fin d), vecDot (basisVec i) (matVecMul (M ω) (basisVec j)) =
      M ω i j := fun ω i j ↦ by
    simp [vecDot, matVecMul, basisVec_apply]
  have hent : Measurable fun ω ↦ fun i j ↦ M ω i j := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    have h : (fun ω ↦ M ω i j) = fun ω ↦
        (vecDot (basisVec i + basisVec j) (matVecMul (M ω) (basisVec i + basisVec j)) -
          vecDot (basisVec i) (matVecMul (M ω) (basisVec i)) -
          vecDot (basisVec j) (matVecMul (M ω) (basisVec j))) / 2 := by
      funext ω
      have hadd : vecDot (basisVec i + basisVec j)
            (matVecMul (M ω) (basisVec i + basisVec j)) =
          vecDot (basisVec i) (matVecMul (M ω) (basisVec i)) +
            vecDot (basisVec i) (matVecMul (M ω) (basisVec j)) +
            (vecDot (basisVec j) (matVecMul (M ω) (basisVec i)) +
              vecDot (basisVec j) (matVecMul (M ω) (basisVec j))) := by
        change dotProduct _ ((M ω).mulVec _) = _
        rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
        rfl
      rw [hadd, hbil, hbil, hbil, hbil, (hM ω).apply i j]
      ring
    rw [h]
    exact (((hq _).sub (hq _)).sub (hq _)).div_const 2
  have hc : Continuous fun A : Fin d → Fin d → ℝ ↦ matrixNorm (Matrix.of A) :=
    continuous_norm.comp (LinearMap.continuous_of_finiteDimensional
      ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.comp
        (Matrix.ofLinearEquiv ℝ).toLinearMap))
  exact hc.measurable.comp hent

section Families

variable [NeZero d] {ν : ℝ} {A : Ω → CoeffField d} {R : Mat d} {x : Vec d} {l : ℤ}

/-- The norms of `b` and `σ_*^{-1}` on a subcube of the pulled-back cube are measurable. -/
private theorem measurable_coarseNorms (hν : 0 < ν)
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hAc : ∀ ω i j, Continuous fun y ↦ A ω y i j)
    (hAs : ∀ ω y i j, A ω y i j + A ω y j i = 2 * ν * (1 : Mat d) i j)
    (hAm : ∀ y ∈ closure (rotCube R x l), ∀ i j, Measurable fun ω ↦ A ω y i j)
    (ha : ∀ ω, IsUniformlyElliptic (rotCube R x l) (A ω)) {k : ℤ} (hk : k ≤ l)
    {Q : TriadicCube d} (hQ : Q ∈ descendantsAtScale (originCube d l) k) :
    (Measurable fun ω ↦ coarseBMatrixNorm Q (cubeFamily l (rigidPull R x (A ω)))) ∧
      Measurable fun ω ↦ coarseSigmaStarInvMatrixNorm Q (cubeFamily l (rigidPull R x (A ω))) := by
  set F := fun ω ↦ cubeFamily l (rigidPull R x (A ω))
  have hF : ∀ ω, IsFamilyOn (F ω) l (rigidPull R x (A ω)) := fun ω ↦
    isFamilyOn_cubeFamily (exists_isFamilyOn_rigidPull hR (ha ω))
  have hsub : openCubeSet Q ⊆ openCubeSet (originCube d l) :=
    openCubeSet_subset_of_mem_descendantsAtScale hk hQ
  have hpull : ∀ ω y i j, rigidPull R x (A ω) y i j =
      ∑ t, ∑ s, R s i * A ω (matVecMul R (y + x)) s t * R t j := fun ω y i j ↦ by
    simp only [rigidPull, Matrix.mul_apply, matTranspose, Matrix.transpose_apply, Finset.sum_mul]
  have hJ : ∀ p q : Vec d, Measurable fun ω ↦
      responseJ (cubeDomain Q) ((F ω).coeffOn Q) p q := by
    intro p q
    have h : (fun ω ↦ responseJ (cubeDomain Q) ((F ω).coeffOn Q) p q) =
        fun ω ↦ ResponseJ (openCubeSet Q) p q (rigidPull R x (A ω)) := by
      funext ω
      rw [Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ]
      exact responseJ_congr_ae ((hF ω).coeffOn_aeeq hk hQ) p q
    rw [h]
    have hcont : ∀ ω i j, Continuous fun y ↦ rigidPull R x (A ω) y i j := by
      intro ω i j
      simp only [hpull]
      refine continuous_finsetSum _ fun t _ ↦ continuous_finsetSum _ fun s _ ↦
        (continuous_const.mul ((hAc ω s t).comp ?_)).mul continuous_const
      exact (continuous_const.matrix_mulVec (continuous_id.add continuous_const))
    refine measurable_responseJ_of hν (cubeDomain Q).isDomain
      (cubeDomain Q).nonempty hcont (fun ω y i j ↦ ?_) (fun y hy i j ↦ ?_) p q
    · have h1 : matTranspose R * (A ω (matVecMul R (y + x)) +
          (A ω (matVecMul R (y + x))).transpose) * R = (2 * ν) • (1 : Mat d) := by
        have h2 : A ω (matVecMul R (y + x)) + (A ω (matVecMul R (y + x))).transpose =
            (2 * ν) • (1 : Mat d) := by
          ext i j
          simpa [Matrix.add_apply] using hAs ω _ i j
        rw [h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        exact congrArg _ (orthogonal_transpose_mul hR)
      have h3 := congrFun₂ h1 i j
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h3
      refine (congrArg _ ?_).trans h3
      have h4 : (rigidPull R x (A ω) y).transpose =
          matTranspose R * (A ω (matVecMul R (y + x))).transpose * R := by
        change (R.transpose * A ω _ * R).transpose = R.transpose * (A ω _).transpose * R
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc]
      exact congrFun₂ h4 i j
    · have hmem : matVecMul R (y + x) ∈ closure (rotCube R x l) := by
        have hmap : Set.MapsTo (fun z ↦ matVecMul R (z + x)) (openCubeSet Q) (rotCube R x l) :=
          fun z hz ↦ ⟨x + z, Set.vadd_mem_vadd_set (hsub hz), by rw [add_comm]⟩
        exact hmap.closure (continuous_const.matrix_mulVec
          (continuous_id.add continuous_const)) hy
      simp only [hpull]
      exact Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun s _ ↦
        ((hAm _ hmem s t).const_mul _).mul_const _
  constructor
  · refine measurable_matrixNorm_of_quadratic (fun ω ↦ bCoarse_isSymm _ _) fun v ↦ ?_
    have h : (fun ω ↦ vecDot v (matVecMul (bCoarse (cubeDomain Q) ((F ω).coeffOn Q)) v)) =
        fun ω ↦ 2 * responseJ (cubeDomain Q) ((F ω).coeffOn Q) v 0 := by
      funext ω
      rw [responseJ_eq_canonical_coarseMatrices_formula (canonicalResponseMatrixIdentities _ _)]
      set a := (F ω).coeffOn Q
      have hb : vecDot v (matVecMul (bCoarse (cubeDomain Q) a) v) =
          vecDot v (matVecMul (Book.Ch02.sigmaCoarse (cubeDomain Q) a) v) +
            vecDot (matVecMul (Book.Ch02.kappaCoarse (cubeDomain Q) a) v)
              (matVecMul (Book.Ch02.sigmaStarInvCoarse (cubeDomain Q) a)
                (matVecMul (Book.Ch02.kappaCoarse (cubeDomain Q) a) v)) := by
        change dotProduct v ((Book.Ch02.sigmaCoarse _ a + (Book.Ch02.kappaCoarse _ a).transpose *
          Book.Ch02.sigmaStarInvCoarse _ a * Book.Ch02.kappaCoarse _ a).mulVec v) = _
        rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec v (Book.Ch02.kappaCoarse _ a).transpose, Matrix.vecMul_transpose]
        rfl
      have h0 : vecDot v (0 : Vec d) = 0 := dotProduct_zero v
      rw [hb, zero_add, h0]
      ring
    rw [h]
    exact (hJ v 0).const_mul 2
  · refine measurable_matrixNorm_of_quadratic (fun ω ↦ sigmaStarInvCoarse_isSymm _ _)
      fun v ↦ ?_
    have h : (fun ω ↦ vecDot v (matVecMul
          (Book.Ch02.sigmaStarInvCoarse (cubeDomain Q) ((F ω).coeffOn Q)) v)) =
        fun ω ↦ 2 * responseJ (cubeDomain Q) ((F ω).coeffOn Q) 0 v := by
      funext ω
      rw [responseJ_zero_q_eq_sigmaStarInvCoarse]
      ring
    rw [h]
    exact (hJ 0 v).const_mul 2

/-- `λ_{s,q}` and `Λ_{s,q}` on `R(x+□_l)` are measurable if the values of `A` on its closure
are. -/
theorem measurable_ellipticity_of (hν : 0 < ν) (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hAc : ∀ ω i j, Continuous fun y ↦ A ω y i j)
    (hAs : ∀ ω y i j, A ω y i j + A ω y j i = 2 * ν * (1 : Mat d) i j)
    (hAm : ∀ y ∈ closure (rotCube R x l), ∀ i j, Measurable fun ω ↦ A ω y i j)
    (ha : ∀ ω, IsUniformlyElliptic (rotCube R x l) (A ω)) (s : ℝ)
    (q : Book.Ch02.MultiscaleExponent) :
    (Measurable fun ω ↦ lowerEllipticity s q R x l (A ω)) ∧
      Measurable fun ω ↦ upperEllipticity s q R x l (A ω) := by
  have hN := fun (n : ℕ) (Q : TriadicCube d)
      (hQ : Q ∈ descendantsAtScale (originCube d l) (l - n)) ↦
    measurable_coarseNorms hν hR hAc hAs hAm ha (by lia) hQ
  have hmax : ∀ f : TriadicCube d → Ω → ℝ, ∀ n : ℕ,
      (∀ Q ∈ descendantsAtScale (originCube d l) (l - n), Measurable (f Q)) →
      Measurable fun ω ↦ finsetSupReal (descendantsAtScale (originCube d l) (l - n))
        fun Q ↦ f Q ω := fun f n hf ↦
    Measurable.sSup (descendantsAtScale (originCube d l) (l - n)).countable_toSet hf
  have hB : ∀ n : ℕ, Measurable fun ω ↦ maxDescendantBMatrixNormAtScale (originCube d l)
      (l - n) (cubeFamily l (rigidPull R x (A ω))) := fun n ↦
    hmax _ n fun Q hQ ↦ (hN n Q hQ).1
  have hS : ∀ n : ℕ, Measurable fun ω ↦ maxDescendantSigmaStarInvMatrixNormAtScale
      (originCube d l) (l - n) (cubeFamily l (rigidPull R x (A ω))) := fun n ↦
    hmax _ n fun Q hQ ↦ (hN n Q hQ).2
  have hsup : ∀ (c : ℕ → ℝ) (g : ℕ → Ω → ℝ), (∀ n, Measurable (g n)) →
      Measurable fun ω ↦ sSup {M : ℝ | ∃ n : ℕ, M = c n * g n ω} := fun c g hg ↦ by
    have h : ∀ ω, {M : ℝ | ∃ n : ℕ, M = c n * g n ω} = Set.range fun n ↦ c n * g n ω :=
      fun ω ↦ Set.ext fun M ↦ exists_congr fun n ↦ eq_comm
    simp only [h]
    exact Measurable.iSup fun n ↦ (hg n).const_mul _
  cases q with
  | finite q =>
    have h : ∀ (g : ℕ → Ω → ℝ), (∀ n, Measurable (g n)) → ∀ r : ℝ, Measurable fun ω ↦
        Real.rpow (∑' n, Book.Ch02.geometricWeight s q n * Real.rpow (g n ω) (q / 2)) r :=
      fun g hg r ↦
        (Measurable.tsum fun n ↦ ((hg n).pow_const (q / 2)).const_mul _).pow_const r
    exact ⟨h _ hS _, h _ hB _⟩
  | infinity => exact ⟨(hsup _ _ hS).inv, hsup _ _ hB⟩

end Families

end AnomalousScaling
