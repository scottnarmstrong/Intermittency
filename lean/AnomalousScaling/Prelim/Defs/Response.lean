module

public import AnomalousScaling.Prelim.Defs.Rotation

/-!
# The one-cube error `𝔍(Q; a, σ)`

AZ §5.1 (`sections/05-preliminaries.tex:21-24`):
`𝔍(Q;a,σ) = max_{|e|=1} max {J(Q, σ^{-1/2}e, σ^{1/2}e; a), J(Q, σ^{-1/2}e, σ^{1/2}e; aᵗ)}`,
on CoarseGraining's response `J`, with its invariance under rigid motions.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open scoped Pointwise

namespace AnomalousScaling

variable {d : ℕ}

/-- The values of which `𝔍(U;a,σ)` is the maximum. -/
@[expose] def coarseJValueSet (U : Set (Vec d)) (a : CoeffField d) (σ : ℝ) : Set ℝ :=
  {m | ∃ e : Vec d, vecNorm e = 1 ∧
    m = max (ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) a)
      (ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) (adjointCoeffField a))}

/-- `𝔍(U; a, σ)`. -/
@[expose] noncomputable def coarseJ (U : Set (Vec d)) (a : CoeffField d) (σ : ℝ) : ℝ :=
  sSup (coarseJValueSet U a σ)

/-- `J ≥ 0` (it is a supremum over a set containing the value of the zero solution). -/
theorem responseJ_nonneg (U : Set (Vec d)) (p q : Vec d) (a : CoeffField d) :
    0 ≤ ResponseJ U p q a := by
  let zero : AHarmonicFunction a U :=
    { toH1 :=
        { toFun := 0
          grad := 0
          memL2 := MemLp.zero
          gradMemL2 := fun _ ↦ MemLp.zero
          hasWeakGradient := fun i φ _ _ _ ↦ by simp }
      isHarmonic := by
        refine ⟨⟨⟨0, 0, MemLp.zero, fun _ ↦ MemLp.zero, fun i φ _ _ _ ↦ by simp⟩, rfl⟩,
          fun φ ↦ ?_⟩
        simp [matVecMul, vecDot] }
  have h0 : (0 : ℝ) ∈ responseJValueSet U p q a := by
    refine ⟨zero, ?_⟩
    simp [volumeAverage, scalarResponseIntegrand, zero, matVecMul, vecDot]
  by_cases hb : BddAbove (responseJValueSet U p q a)
  · exact le_csSup hb h0
  · exact (Real.sSup_of_not_bddAbove hb).ge

theorem coarseJ_nonneg (U : Set (Vec d)) (a : CoeffField d) (σ : ℝ) : 0 ≤ coarseJ U a σ :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ le_max_of_le_left (responseJ_nonneg ..)

/-- `J` only depends on the field almost everywhere. -/
theorem responseJ_congr_ae {U : Set (Vec d)} {a b : CoeffField d}
    (h : a =ᵐ[volume.restrict U] b) (p q : Vec d) :
    ResponseJ U p q a = ResponseJ U p q b := by
  have key : ∀ a b : CoeffField d, a =ᵐ[volume.restrict U] b →
      responseJValueSet U p q a ⊆ responseJValueSet U p q b := by
    rintro a b h m ⟨u, rfl⟩
    refine ⟨⟨u.toH1, u.isHarmonic.of_ae_eq_coeff h⟩, ?_⟩
    unfold volumeAverage
    refine congrArg _ (integral_congr_ae (h.mono fun x hx ↦ ?_))
    simp only [scalarResponseIntegrand, hx]
  exact congrArg sSup (Set.Subset.antisymm (key a b h) (key b a h.symm))

theorem coarseJ_congr_ae {U : Set (Vec d)} {a b : CoeffField d}
    (h : a =ᵐ[volume.restrict U] b) (σ : ℝ) : coarseJ U a σ = coarseJ U b σ := by
  have ht : adjointCoeffField a =ᵐ[volume.restrict U] adjointCoeffField b :=
    h.mono fun x hx ↦ by simp only [adjointCoeffField, hx]
  simp only [coarseJ, coarseJValueSet, responseJ_congr_ae h, responseJ_congr_ae ht]

private theorem matVecMul_smul_vec (R : Mat d) (c : ℝ) (e : Vec d) :
    matVecMul R (c • e) = c • matVecMul R e :=
  Matrix.mulVec_smul R c e

/-- **Invariance of `𝔍` under rigid motions**: `𝔍(R(y+V); a, σ) = 𝔍(V; a^{R,y}, σ)`. -/
theorem coarseJ_image_rigid {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (y : Vec d) (V : Set (Vec d)) (a : CoeffField d) (σ : ℝ) :
    coarseJ (matVecMul R '' (y +ᵥ V)) a σ = coarseJ V (rigidPull R y a) σ := by
  have hadj : rigidPull R y (adjointCoeffField a) = adjointCoeffField (rigidPull R y a) := by
    funext x
    change R.transpose * (a _).transpose * R = (R.transpose * a _ * R).transpose
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  refine congrArg sSup (Set.ext fun m ↦ ?_)
  simp only [coarseJValueSet, Set.mem_ofPred_eq, responseJ_image_rigid hR, hadj,
    matVecMul_smul_vec]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨matVecMul (matTranspose R) e,
      (vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem hR) e).trans he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    refine ⟨matVecMul R e, (vecNorm_matVecMul_orthogonal hR e).trans he, ?_⟩
    rw [matVecMul_transpose_matVecMul hR]

end AnomalousScaling
