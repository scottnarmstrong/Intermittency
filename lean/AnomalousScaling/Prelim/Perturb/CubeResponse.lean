module

public import AnomalousScaling.Prelim.Defs.Error
import Algsuperdiff.Frozen.Section24.PerturbCoeffOn
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.CoarseGaugeCoarseMatrices
import Homogenization.Book.Ch02.Theorems.DeterministicIdentities
import Homogenization.Book.Ch02.Theorems.Quadraticity
import Homogenization.Book.Ch02.Theorems.MatrixPositivity
import Homogenization.Internal.Ch02.Adapters
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Response bounds for constant perturbations

AZ §5.4, source lines 173–181.
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open Homogenization.Internal.Ch02 (book_responseJ_eq_ResponseJ)

open Algsuperdiff.Frozen.Section24
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

theorem sqrt_responseJ_add_flux {U : Domain d} (a : CoeffOn U) (p q r : Vec d) :
    Real.sqrt (responseJ U a p (q + r)) ≤
      Real.sqrt (responseJ U a p q) + Real.sqrt (responseJ U a 0 r) := by
  let S := Book.Ch02.sigmaStarInvCoarse U a
  let v := q + matVecMul (Book.Ch02.kappaCoarse U a) p
  let X := responseJ U a p q
  let Y := responseJ U a 0 r
  let Z := vecDot r (matVecMul S v) - vecDot p r
  have hpoly (t : ℝ) : responseJ U a p (q + t • r) = Y * (t * t) + Z * t + X := by
    rw [responseJ_eq_coarseMatrices_formula_canonical U a p (q + t • r)]
    unfold X Y Z v S
    rw [responseJ_eq_coarseMatrices_formula_canonical U a p q,
      responseJ_zero_q_eq_sigmaStarInvCoarse U a r]
    rw [add_right_comm q (t • r), matVecMul_add, matVecMul_smul,
      vecDot_add_left, vecDot_add_right, vecDot_add_right, vecDot_smul_left, vecDot_smul_left,
      vecDot_smul_right, vecDot_smul_right, vecDot_add_right, vecDot_smul_right]
    rw [vecDot_matVecMul_comm_of_isSymm (sigmaStarInvCoarse_isSymm U a)
      (q + matVecMul (Book.Ch02.kappaCoarse U a) p) r]
    ring
  have hD : Z ^ 2 ≤ 4 * (X * Y) := by
    have h := discrim_le_zero fun t ↦ (hpoly t) ▸ Book.Ch02.responseJ_nonneg U a p (q + t • r)
    unfold discrim at h
    linarith
  have hX : 0 ≤ X := Book.Ch02.responseJ_nonneg U a p q
  have hY : 0 ≤ Y := Book.Ch02.responseJ_nonneg U a 0 r
  have hZ : Z ≤ 2 * (Real.sqrt X * Real.sqrt Y) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hX, Real.sq_sqrt hY]
    norm_num
    exact hD
  have h := hpoly 1
  simp only [one_smul, mul_one] at h
  refine (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  rw [h, add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]
  linarith only [hZ]

theorem responseJ_flux_bound {U : Domain d} (a : CoeffOn U) {σ : ℝ} (hσ : 0 < σ)
    {L : ℝ} (hL : ∀ e : Vec d, vecNorm e = 1 →
      max (responseJ U a ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e))
        (responseJ U a.transpose ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e)) ≤ L)
    (r : Vec d) : responseJ U a 0 r ≤ σ⁻¹ * (1 + L) * vecNormSq r := by
  let S := Book.Ch02.sigmaStarInvCoarse U a
  let B := Book.Ch02.bCoarse U a
  have hunit (e : Vec d) (he : vecNormSq e = 1) : responseJ U a 0 e ≤ σ⁻¹ * (1 + L) := by
    have hen : vecNorm e = 1 := by
      rwa [← sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one, vecNorm_sq_eq_vecNormSq, one_pow]
    let p : Vec d := (Real.sqrt σ)⁻¹ • e
    let q : Vec d := Real.sqrt σ • e
    have hsplit : doubledResponseJ U a (p, 0) (q, 0) ≤ L := by
      simp only [doubledResponseJ_eq_half_responseJ_adjoint_sum, sub_zero, zero_add, add_zero]
      have h := hL e hen
      change max (responseJ U a p q) (responseJ U a.transpose p q) ≤ L at h
      linarith only [(le_max_left _ _).trans h, (le_max_right _ _).trans h]
    rw [(blockCoarseMatrixTheory U a).doubled_response_splitting,
      (blockCoarseMatrixTheory U a).starred_inverse_formula] at hsplit
    have hpq : vecDot p q = 1 := by
      simp only [p, q, vecDot_smul_left, vecDot_smul_right, ← mul_assoc]
      rw [mul_inv_cancel₀ (Real.sqrt_pos.2 hσ).ne', one_mul]
      exact he
    have hB : 0 ≤ vecDot p (matVecMul B p) := by
      simpa only [vecDot, matVecMul, Matrix.mulVec, dotProduct, star_trivial] using
        (bCoarse_posDef U a).posSemidef.dotProduct_mulVec_nonneg p
    have hs : vecDot q (matVecMul S q) = σ * vecDot e (matVecMul S e) := by
      rw [show q = Real.sqrt σ • e from rfl, matVecMul_smul, vecDot_smul_left, vecDot_smul_right,
        ← mul_assoc, Real.mul_self_sqrt hσ.le]
    simp only [blockVecDot, blockMatVecMul, blockReflect, matVecMul_zero, add_zero,
      vecDot_zero_left, hpq, coarseBlockMatrix_upperLeft, coarseBlockMatrix_lowerRight] at hsplit
    change (1 / 2 : ℝ) * vecDot p (matVecMul B p) +
      (1 / 2 : ℝ) * vecDot q (matVecMul S q) - 1 ≤ L at hsplit
    rw [hs] at hsplit
    rw [responseJ_zero_q_eq_sigmaStarInvCoarse, ← div_eq_inv_mul, le_div_iff₀ hσ]
    linarith only [hB, hsplit]
  by_cases hr : vecNormSq r = 0
  · rw [vecNormSq_eq_zero hr, responseJ_zero_q_eq_sigmaStarInvCoarse]
    simp only [matVecMul_zero, vecDot_zero_left, mul_zero, show vecNormSq (0 : Vec d) = 0 from
      vecDot_zero_left _]
    exact le_rfl
  have hp : 0 < vecNormSq r := lt_of_le_of_ne (vecNormSq_nonneg _) (Ne.symm hr)
  let e : Vec d := (Real.sqrt (vecNormSq r))⁻¹ • r
  have he : vecNormSq e = 1 := by
    rw [show e = (Real.sqrt (vecNormSq r))⁻¹ • r from rfl, vecNormSq_smul, inv_pow,
      Real.sq_sqrt hp.le, inv_mul_cancel₀ hr]
  have h := mul_le_mul_of_nonneg_right (hunit e he) hp.le
  rwa [show e = (Real.sqrt (vecNormSq r))⁻¹ • r from rfl,
    responseJ_zero_q_eq_sigmaStarInvCoarse, matVecMul_smul, vecDot_smul_left, vecDot_smul_right,
    ← mul_assoc (Real.sqrt (vecNormSq r))⁻¹, ← pow_two, inv_pow, Real.sq_sqrt hp.le,
    show ∀ z : ℝ, (1 / 2 : ℝ) * ((vecNormSq r)⁻¹ * z) * vecNormSq r = 1 / 2 * z from
      fun z ↦ by field_simp, ← responseJ_zero_q_eq_sigmaStarInvCoarse] at h

theorem coarseJValueSet_bddAbove_coeffOn {U : Domain d} (a : CoeffOn U) (σ : ℝ) :
    BddAbove (coarseJValueSet U a.toCoeffField σ) := by
  let f (b : CoeffOn U) (e : Vec d) :=
    responseJ U b ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e)
  have hc (b : CoeffOn U) : Continuous (f b) := by
    simp only [f, responseJ_eq_coarseMatrices_formula_canonical U b, vecDot, matVecMul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hcompact : IsCompact {e : Vec d | vecNorm e = 1} := by
    have h : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      isCompact_sphere _ _
    convert h.image (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)) using 1
    ext e
    constructor
    · intro he
      exact ⟨WithLp.toLp 2 e, by simpa [Metric.mem_sphere, dist_zero_right, vecNorm] using he, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      simpa [Metric.mem_sphere, dist_zero_right, vecNorm] using hv
  have hbound := (hcompact.image ((hc a).max (hc a.transpose))).bddAbove
  refine hbound.mono ?_
  rintro m ⟨e, he, rfl⟩
  exact ⟨e, he, by simp only [f, book_responseJ_eq_ResponseJ]; rfl⟩

theorem perturb_coarse_branch_le_coarseJ {U : Domain d} (a : CoeffOn U) (σ : ℝ) (e : Vec d)
    (he : vecNorm e = 1) :
    max (responseJ U a ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e))
      (responseJ U a.transpose ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e)) ≤
        coarseJ U a.toCoeffField σ := by
  apply le_csSup (coarseJValueSet_bddAbove_coeffOn a σ)
  exact ⟨e, he, by simp only [book_responseJ_eq_ResponseJ]; rfl⟩

theorem coarseJ_coeffOn_transpose {U : Domain d} (a : CoeffOn U) (σ : ℝ) :
    coarseJ U a.transpose.toCoeffField σ = coarseJ U a.toCoeffField σ := by
  have ha : adjointCoeffField a.toCoeffField = a.transpose.toCoeffField := rfl
  have hb : adjointCoeffField (adjointCoeffField a.toCoeffField) = a.toCoeffField := by
    funext x
    exact Matrix.transpose_transpose (a.toCoeffField x)
  unfold coarseJ coarseJValueSet
  simp only [hb, ← ha]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, max_comm]

theorem responseJ_sqrt_shift_le {U : Domain d} (a : CoeffOn U) {σ σ' : ℝ}
    (hσ : 0 < σ) (hσ' : 0 < σ') {e : Vec d} (he : vecNorm e = 1)
    (v : Vec d) (D : ℝ) (hv : vecNorm v ≤ D) :
    Real.sqrt (responseJ U a ((Real.sqrt σ')⁻¹ • e)
        (Real.sqrt σ' • e + (Real.sqrt σ')⁻¹ • v)) ≤
      Real.sqrt σ / Real.sqrt σ' *
        (Real.sqrt (coarseJ U a.toCoeffField σ) + (|σ' / σ - 1| + σ⁻¹ * D) *
          Real.sqrt (1 + coarseJ U a.toCoeffField σ)) := by
  let c := Real.sqrt σ / Real.sqrt σ'
  let p : Vec d := (Real.sqrt σ)⁻¹ • e
  let q : Vec d := Real.sqrt σ • e
  let r : Vec d := (σ' / σ - 1) • q + (Real.sqrt σ)⁻¹ • v
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hσ0 := (Real.sqrt_pos.2 hσ).ne'
  have hσ'0 := (Real.sqrt_pos.2 hσ').ne'
  have hp : c • p = (Real.sqrt σ')⁻¹ • e := by
    rw [show p = (Real.sqrt σ)⁻¹ • e from rfl, smul_smul]
    dsimp [c]
    congr 1
    field_simp
  have hq : c • (q + r) = Real.sqrt σ' • e + (Real.sqrt σ')⁻¹ • v := by
    rw [show r = (σ' / σ - 1) • q + (Real.sqrt σ)⁻¹ • v from rfl,
      ← add_assoc]
    nth_rw 1 [← one_smul ℝ q]
    rw [← add_smul, show 1 + (σ' / σ - 1) = σ' / σ by ring, smul_add]
    simp only [q, smul_smul]
    have heq : (c * (σ' / σ)) * Real.sqrt σ = Real.sqrt σ' := by
      unfold c
      field_simp
      nlinarith only [congrArg (· * σ') (Real.sq_sqrt hσ.le),
        congrArg (· * σ) (Real.sq_sqrt hσ'.le)]
    rw [← mul_assoc, heq, show c * (Real.sqrt σ)⁻¹ = (Real.sqrt σ')⁻¹ by
      dsimp [c]; field_simp]
  rw [← hp, ← hq, (responseQuadraticTheory U a).responseJ_smul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  refine mul_le_mul_of_nonneg_left ((sqrt_responseJ_add_flux a p q r).trans
    (add_le_add (Real.sqrt_le_sqrt ((le_max_left _ _).trans (perturb_coarse_branch_le_coarseJ a σ e he))) ?_)) hc
  have hJ := coarseJ_nonneg U a.toCoeffField σ
  have hnorm : vecNorm r ≤ Real.sqrt σ * (|σ' / σ - 1| + σ⁻¹ * D) := by
    have htriangle (u w : Vec d) : vecNorm (u + w) ≤ vecNorm u + vecNorm w := by
      unfold vecNorm
      exact norm_add_le _ _
    have hs (b : ℝ) (z : Vec d) : vecNorm (b • z) = |b| * vecNorm z := by
      unfold vecNorm
      exact norm_smul b (WithLp.toLp 2 z)
    refine (htriangle _ _).trans ?_
    rw [hs (σ' / σ - 1), hs (Real.sqrt σ)⁻¹, show q = Real.sqrt σ • e from rfl, hs, he, mul_one,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    calc
      _ ≤ |σ' / σ - 1| * Real.sqrt σ + (Real.sqrt σ)⁻¹ * D :=
        add_le_add_right (mul_le_mul_of_nonneg_left hv (inv_nonneg.2 (Real.sqrt_nonneg _))) _
      _ = _ := by
        have h : Real.sqrt σ * σ⁻¹ = (Real.sqrt σ)⁻¹ := by
          field_simp
          exact Real.sq_sqrt hσ.le
        rw [mul_add, ← mul_assoc, h]
        ring
  have hflux := responseJ_flux_bound a hσ (perturb_coarse_branch_le_coarseJ a σ) r
  refine (Real.sqrt_le_sqrt hflux).trans ?_
  rw [Real.sqrt_mul (mul_nonneg (inv_nonneg.2 hσ.le) (by linarith)),
    Real.sqrt_mul (inv_nonneg.2 hσ.le), Real.sqrt_inv,
    ← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq ?_
  calc
    _ = ((Real.sqrt σ)⁻¹ * Real.sqrt σ) *
        (|σ' / σ - 1| + σ⁻¹ * D) * Real.sqrt (1 + coarseJ U a.toCoeffField σ) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hσ0, one_mul]

/-- The one-domain response estimate underlying the constant-skew and comparator
perturbation of AZ, source lines 177–181. -/
theorem coarseJ_sqrt_sub_const_skew {U : Domain d} (a b : CoeffOn U) {H : Mat d}
    (hH : matTranspose H = -H) (hab : ∀ x, b.toCoeffField x = a.toCoeffField x - H)
    {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') :
    Real.sqrt (coarseJ U b.toCoeffField σ') ≤
      Real.sqrt σ / Real.sqrt σ' *
        (Real.sqrt (coarseJ U a.toCoeffField σ) + (|σ' / σ - 1| + σ⁻¹ * matrixOperatorNorm H) *
          Real.sqrt (1 + coarseJ U a.toCoeffField σ)) := by
  let L := Real.sqrt σ / Real.sqrt σ' *
    (Real.sqrt (coarseJ U a.toCoeffField σ) + (|σ' / σ - 1| + σ⁻¹ * matrixOperatorNorm H) *
      Real.sqrt (1 + coarseJ U a.toCoeffField σ))
  have hL : 0 ≤ L := by
    unfold L
    have := matrixOperatorNorm_nonneg H
    positivity
  have key (f g : CoeffOn U) (K : Mat d) (hk : matTranspose K = -K)
      (hfg : ∀ x, g.toCoeffField x = f.toCoeffField x - K)
      (hn : ∀ e : Vec d, vecNorm e = 1 → vecNorm (-(matVecMul K e)) ≤ matrixOperatorNorm H)
      (hj : coarseJ U f.toCoeffField σ = coarseJ U a.toCoeffField σ)
      (e : Vec d) (he : vecNorm e = 1) :
      Real.sqrt (responseJ U g ((Real.sqrt σ')⁻¹ • e) (Real.sqrt σ' • e)) ≤ L := by
    rw [responseJ_sub_const_skew hk hfg, matVecMul_smul, sub_eq_add_neg, ← smul_neg]
    simpa only [hj, L] using
      responseJ_sqrt_shift_le f hσ hσ' he _ _ (hn e he)
  have hn (e : Vec d) (he : vecNorm e = 1) :
      vecNorm (matVecMul H e) ≤ matrixOperatorNorm H := by
    simpa only [he, mul_one] using vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm H e
  have hneg (z : Vec d) : vecNorm (-z) = vecNorm z := by
    unfold vecNorm
    exact norm_neg _
  have hK : matTranspose (-H) = -(-H) := by rw [matTranspose_neg, hH]
  have htranspose (x : Vec d) :
      b.transpose.toCoeffField x = a.transpose.toCoeffField x - (-H) := by
    change (b.toCoeffField x).transpose = (a.toCoeffField x).transpose - (-H)
    rw [hab x, Matrix.transpose_sub, show H.transpose = -H from hH]
  refine (Real.sqrt_le_iff.2 ⟨hL, Real.sSup_le ?_ (sq_nonneg L)⟩)
  rintro m ⟨e, he, rfl⟩
  have h₁ := key a b H hH hab (fun e he ↦ (hneg _).le.trans (hn e he)) rfl e he
  have h₂ := key a.transpose b.transpose (-H) hK htranspose
    (fun e he ↦ by
      change vecNorm (-((-H).mulVec e)) ≤ _
      rw [Matrix.neg_mulVec, neg_neg]
      exact hn e he) (coarseJ_coeffOn_transpose a σ) e he
  rw [← book_responseJ_eq_ResponseJ, show adjointCoeffField b.toCoeffField =
      b.transpose.toCoeffField from rfl, ← book_responseJ_eq_ResponseJ]
  exact max_le ((Real.sqrt_le_iff.1 h₁).2) ((Real.sqrt_le_iff.1 h₂).2)

/-- One rotated cube in AZ's constant-skew perturbation lemma. The comparator
factor is kept exact for use in the weighted and squared estimates. -/
theorem coarseJ_sqrt_add_constant_skew {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {H : Mat d}
    (hH : matTranspose H = -H) {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') :
    Real.sqrt (coarseJ (rotCube R x l) (fun y ↦ a y + H) σ') ≤
      Real.sqrt σ / Real.sqrt σ' *
        (Real.sqrt (coarseJ (rotCube R x l) a σ) + (|σ' / σ - 1| + σ⁻¹ * matrixOperatorNorm H) *
          Real.sqrt (1 + coarseJ (rotCube R x l) a σ)) := by
  let Q := originCube d l
  let U := cubeDomain Q
  let K := matTranspose R * H * R
  have hK : matTranspose K = -K := by
    change (R.transpose * H * R).transpose = -(R.transpose * H * R)
    change H.transpose = -H at hH
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hH, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  let ca := F.coeffOn Q
  let h : LInfSkewMatrixFieldOn U :=
    ⟨⟨fun _ ↦ K, fun i j ↦ memLp_const (K i j)⟩, Filter.Eventually.of_forall fun _ ↦ by
      rw [← zero_add K, symmPart_add_of_transpose_eq_neg hK]
      ext i j
      simp [symmPart]⟩
  let cb := perturbCoeffOn U ca h 1
  have hshift (y : Vec d) : cb.toCoeffField y = ca.toCoeffField y - (-K) := by
    change ca.toCoeffField y + (1 : ℝ) • K = ca.toCoeffField y - (-K)
    rw [one_smul, sub_neg_eq_add]
  have hcb : cb.toCoeffField =ᵐ[volume.restrict (openCubeSet Q)]
      rigidPull R x (fun y ↦ a y + H) := by
    filter_upwards [hF] with y hy
    change ca.toCoeffField y + (1 : ℝ) • K = matTranspose R * (a _ + H) * R
    rw [one_smul, Matrix.mul_add, Matrix.add_mul]
    exact congrArg (· + K) hy
  have hnorm : matrixOperatorNorm (-K) ≤ matrixOperatorNorm H := by
    unfold matrixOperatorNorm
    refine ContinuousLinearMap.opNorm_le_bound _ (matrixOperatorNorm_nonneg H) fun e ↦ ?_
    have he : WithLp.toLp 2 (WithLp.ofLp e) = e := rfl
    conv_lhs => rw [← he, Matrix.toEuclideanCLM_toLp]
    change vecNorm (matVecMul (-K) (WithLp.ofLp e)) ≤ _
    change vecNorm ((-K).mulVec (WithLp.ofLp e)) ≤ _
    rw [Matrix.neg_mulVec]
    have hneg (z : Vec d) : vecNorm (-z) = vecNorm z := norm_neg (WithLp.toLp 2 z)
    rw [hneg]
    change vecNorm (matVecMul (matTranspose R * H * R) (WithLp.ofLp e)) ≤ _
    rw [← matVecMul_mul, ← matVecMul_mul]
    rw [vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem hR)]
    exact (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm H _).trans_eq
      (congrArg (matrixOperatorNorm H * ·) (vecNorm_matVecMul_orthogonal hR _))
  have hQa : coarseJ (rotCube R x l) a σ = coarseJ U ca.toCoeffField σ := by
    rw [rotCube, cube, coarseJ_image_rigid hR]
    exact (coarseJ_congr_ae hF σ).symm
  have hQb : coarseJ (rotCube R x l) (fun y ↦ a y + H) σ' =
      coarseJ U cb.toCoeffField σ' := by
    rw [rotCube, cube, coarseJ_image_rigid hR]
    exact (coarseJ_congr_ae hcb σ').symm
  rw [hQa, hQb]
  refine (coarseJ_sqrt_sub_const_skew ca cb (by rw [matTranspose_neg, hK]) hshift hσ hσ').trans ?_
  gcongr

end AnomalousScaling
