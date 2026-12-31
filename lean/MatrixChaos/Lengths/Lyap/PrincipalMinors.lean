module

public import MatrixChaos.Frozen.Defs.wedgeNorm
public import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! # Coordinate wedge volumes and the largest singular values -/

public section

open Matrix

namespace MatrixChaos.Lengths

variable {d k : ℕ}

/-- The coordinate frame listed in increasing order on a set of cardinality (k). -/
@[expose] def lyapCoordinateFrame (s : Finset (Fin d)) (hs : s.card = k) :
    Fin k → Fin d → ℝ :=
  fun i => Pi.single (s.orderEmbOfFin hs i) 1

theorem lyapCoordinateFrame_orthonormal (s : Finset (Fin d)) (hs : s.card = k)
    (i j : Fin k) :
    lyapCoordinateFrame s hs i ⬝ᵥ lyapCoordinateFrame s hs j =
      if i = j then 1 else 0 := by
  classical
  simp [lyapCoordinateFrame, Pi.single_apply,
    (s.orderEmbOfFin hs).injective.eq_iff, eq_comm]

private theorem lyapCoordinateFrame_sq (A : Matrix (Fin d) (Fin d) ℝ)
    (s : Finset (Fin d)) (hs : s.card = k) :
    wedgeNorm (fun i => Aᵀ *ᵥ lyapCoordinateFrame s hs i) ^ 2 =
      ((A * Aᵀ).submatrix (Subtype.val : s → Fin d) Subtype.val).det := by
  classical
  have hGram :
      (Matrix.of fun i j =>
        (Aᵀ *ᵥ lyapCoordinateFrame s hs i) ⬝ᵥ (Aᵀ *ᵥ lyapCoordinateFrame s hs j)) =
        (A * Aᵀ).submatrix (s.orderEmbOfFin hs) (s.orderEmbOfFin hs) := by
    ext i j
    simp [lyapCoordinateFrame, Matrix.mulVec_single, Matrix.mul_apply', Matrix.col]
  have hPos : (A * Aᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose A
  rw [wedgeNorm, hGram, Real.sq_sqrt ((hPos.submatrix (s.orderEmbOfFin hs)).det_nonneg)]
  exact Matrix.det_submatrix_equiv_self (s.orderIsoOfFin hs).toEquiv
    ((A * Aᵀ).submatrix (Subtype.val : s → Fin d) Subtype.val)

theorem lyapSingularValues_pos (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsUnit A.det)
    {i : ℕ} (hi : i < d) : 0 < A.toEuclideanLin.singularValues i := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  apply (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos _).mp
    (Matrix.toLinearEquiv (EuclideanSpace.basisFun (Fin d) ℝ).toBasis A hA).injective
  simpa using hi

private theorem lyapGram_charpoly (A : Matrix (Fin d) (Fin d) ℝ) :
    (A * Aᵀ).charpoly =
      (Matrix.diagonal fun i : Fin d => A.toEuclideanLin.singularValues i ^ 2).charpoly := by
  let T := A.toEuclideanLin
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have hAdj : Aᵀ.toEuclideanLin = T.adjoint := by
    simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  have hComp : (Aᵀ * A).toEuclideanLin = T.adjoint ∘ₗ T := by
    rw [← hAdj]
    simp only [T, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_mul b b b _ _
  rw [Matrix.charpoly_mul_comm, ← LinearMap.toMatrix_toLin b b (Aᵀ * A),
    LinearMap.charpoly_toMatrix]
  change ((Aᵀ * A).toEuclideanLin).charpoly = _
  rw [hComp, T.isSymmetric_adjoint_comp_self.charpoly_eq hd, Matrix.charpoly_diagonal]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  exact Finset.prod_congr rfl fun i _ => by rw [← T.sq_singularValues_fin hd i]

private theorem lyapDiagMinor_le (A : Matrix (Fin d) (Fin d) ℝ)
    (s : Finset (Fin d)) (hs : s.card = k) :
    (∏ i : s, A.toEuclideanLin.singularValues i.val ^ 2) ≤
      ∏ i : Fin k, A.toEuclideanLin.singularValues i ^ 2 := by
  let e := s.orderIsoOfFin hs
  rw [← e.toEquiv.prod_comp]
  refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => ?_
  apply pow_le_pow_left₀ (A.toEuclideanLin.singularValues_nonneg _)
  have hle (j : ℕ) (hj : j < k) : j ≤ (e ⟨j, hj⟩).val.val := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hj' : j < k := j.lt_succ_self.trans hj
      have h := e.strictMono (show (⟨j, hj'⟩ : Fin k) < ⟨j + 1, hj⟩ from j.lt_succ_self)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hj') h)
  exact A.toEuclideanLin.singularValues_antitone (hle i i.isLt)

/-- The sum of the squared coordinate wedge volumes lies between the squared product
of the top (k) singular values and that product times the number of frames. -/
theorem lyapSum_coordinate_sq_bounds (A : Matrix (Fin d) (Fin d) ℝ) (hkd : k ≤ d) :
    let S := (Finset.univ : Finset (Fin d)).powersetCard k
    let V := ∑ s : S, wedgeNorm (fun i =>
      Aᵀ *ᵥ lyapCoordinateFrame s.val (Finset.mem_powersetCard.mp s.property).2 i) ^ 2
    let p := ∏ i : Fin k, A.toEuclideanLin.singularValues i ^ 2
    p ≤ V ∧ V ≤ (S.card : ℝ) * p := by
  classical
  dsimp only
  let S := (Finset.univ : Finset (Fin d)).powersetCard k
  let σ : Fin d → ℝ := fun i => A.toEuclideanLin.singularValues i ^ 2
  have hsum :
      (∑ s : S, wedgeNorm (fun i =>
        Aᵀ *ᵥ lyapCoordinateFrame s.val (Finset.mem_powersetCard.mp s.property).2 i) ^ 2) =
      ∑ s ∈ S, ∏ i : s, σ i.val := by
    simp_rw [lyapCoordinateFrame_sq]
    rw [Finset.sum_coe_sort S (fun s => ((A * Aᵀ).submatrix (Subtype.val : s → Fin d)
      Subtype.val).det)]
    have hk : k ≤ Fintype.card (Fin d) := by simpa using hkd
    have hc := congrArg (fun q : Polynomial ℝ => q.coeff (Fintype.card (Fin d) - k))
      (lyapGram_charpoly A)
    rw [Matrix.charpoly_coeff_eq_sum_minors _ _ hk,
      Matrix.charpoly_coeff_eq_sum_minors _ _ hk, mul_right_inj' (by positivity : (-1 : ℝ) ^ k ≠ 0)]
      at hc
    rw [hc]
    apply Finset.sum_congr rfl
    intro s _
    rw [Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal]
    rfl
  rw [hsum]
  constructor
  · let e : Fin k ↪ Fin d := ⟨Fin.castLE hkd, Fin.castLE_injective hkd⟩
    let s := Finset.univ.map e
    have hs : s ∈ S := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [s]⟩
    have hp : (∏ i : s, σ i.val) = ∏ i : Fin k, A.toEuclideanLin.singularValues i ^ 2 := by
      rw [Finset.prod_coe_sort s σ, show s = Finset.univ.map e from rfl, Finset.prod_map]
      rfl
    rw [← hp]
    exact Finset.single_le_sum (f := fun s : Finset (Fin d) => ∏ i : s, σ i.val)
      (fun s _ => Finset.prod_nonneg fun i _ => sq_nonneg (A.toEuclideanLin.singularValues i.val.val)) hs
  · calc
      _ ≤ ∑ _s ∈ S, ∏ i : Fin k, A.toEuclideanLin.singularValues i ^ 2 :=
        Finset.sum_le_sum fun s hs => lyapDiagMinor_le A s (Finset.mem_powersetCard.mp hs).2
      _ = _ := by simp [S, nsmul_eq_mul]

end MatrixChaos.Lengths
