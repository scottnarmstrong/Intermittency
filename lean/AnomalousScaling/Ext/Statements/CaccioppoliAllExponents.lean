module

public import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import AnomalousScaling.Ext.Statements.CaccioppoliConstant
import AnomalousScaling.Prelim.HomogDet.Energy
import Homogenization.Book.Ch03.Theorems.CoarseCaccioppoliDilationTransport
import Homogenization.Book.Ch03.Theorems.CoarseCaccioppoliScaleZeroBridge
import Homogenization.Book.Ch03.Theorems.CoarseCaccioppoliScaleZeroBudgetEnvelopes
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges

/-!
# The Caccioppoli inequality with boundary, for all exponents

AZ Lemma `l.pre.homog`(e): ABK26 Proposition 2.9 on a rotated cube `R(x + □_l)`, for all
`s, t ∈ (0, 1)` with `s + t < 1`, with the printed constant `(C/(1-s-t))^{2 + 4s/(1-s-t)}`.

The public theorem `coarseCaccioppoliTheory` of CoarseGraining has the additional factor
`s^{-2s/(1-s-t)}`, which its constant absorbs only for `t ≤ 1/2`. The proof below starts from the
theorem of CoarseGraining at scale zero, whose constant depends on `s` and `t`; the estimate of this
constant is in `CaccioppoliConstant`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch03
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)

namespace AnomalousScaling

variable {d : ℕ} {R : Mat d}

/-! ### The scale of the cube -/

/-- Every datum is the dilation of a datum on a cube of scale zero, with the same two sides. -/
private theorem exists_scale_zero_datum [NeZero d] {Q : TriadicCube d} {a : CoeffFamily d}
    {x : Vec d} (u : BoundaryCaccioppoliDatum Q a x) :
    ∃ (b : CoeffFamily d) (v : BoundaryCaccioppoliDatum (Ch02.dilateCube (-Q.scale) Q) b
      (Ch02.dilateVec (-Q.scale) x)), boundaryCaccioppoliCoreEnergy v =
        boundaryCaccioppoliCoreEnergy u ∧
        ∀ C s t : ℝ, boundaryCaccioppoliRHS C s t v = boundaryCaccioppoliRHS C s t u := by
  have hfam := Ch02.TriadicCoeffFamily.isDilation_dilate (-Q.scale) a
  let sol : Ch02.Solution (Ch02.cubeDomain Q) (a.coeffOn Q) := ⟨u.toH1, u.isHarmonic⟩
  let w := Ch02.Solution.dilate (hfam Q) sol
  have hr := Ch02.triadicDilationFactor_pos (-Q.scale)
  have hopen := Ch02.openCubeSet_dilateCube (-Q.scale) Q
  refine ⟨_, ⟨w.toSolution.toH1, w.toSolution.isHarmonic,
    localizedZeroTraceFunctionOn_dilate hr hopen (boundaryPatchWindow_dilateCube (-Q.scale) Q x)
      (fun y ↦ ?_) u.zeroTraceOnBoundaryPatch⟩, ?_, fun C s t ↦ ?_⟩
  · simp [w, sol, Ch02.Solution.dilate, H1Function.dilateSet]
  · have h := localizedCoeffEnergyValue_dilate_eq (hfam Q) w.isDilation
      (V := caccioppoliCoreSet Q x) fun y hy ↦ hy.1
    rw [← caccioppoliCoreSet_dilateCube] at h
    exact h
  · have h := normalizedL2SqOnSet_dilate_eq w.isDilation (V := openCubeSet Q) fun y hy ↦ hy
    rw [← hopen, triadicDilationFactor_neg_scale_sq] at h
    rw [boundaryCaccioppoliRHS, boundaryCaccioppoliRHS,
      caccioppoliPrefactor_dilate_neg_scale (Ch02.multiscaleDilationTheory d) hfam]
    unfold boundaryCaccioppoliParentL2Sq
    dsimp only
    rw [h]
    ring

/-- The inequality on a triadic cube, with a constant which depends only on `d`. -/
private theorem exists_caccioppoli_datum (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q : TriadicCube d} {a : CoeffFamily d} {z : Vec d}
      (u : BoundaryCaccioppoliDatum Q a z) {s t : ℝ}, 0 < s → 0 < t → s + t < 1 →
      z ∈ openCubeSet Q → boundaryCaccioppoliCoreEnergy u ≤
        (C / (1 - s - t)) ^ (2 + 4 * s / (1 - s - t)) *
          Ch02.ThetaRatio Q s t a ^ (s / (1 - s - t)) * Ch02.LambdaS Q s a *
          (3 : ℝ) ^ (-2 * (Q.scale : ℝ)) * boundaryCaccioppoliParentL2Sq u := by
  set A := max 1 (boundaryScaleZeroAlphaInternalEnvelope d)
  set X := max 1 (boundaryScaleZeroCrossInternalEnvelope d)
  have hA : 1 ≤ A := le_max_left _ _
  have hX : 1 ≤ X := le_max_left _ _
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  refine ⟨d ^ 2 * 18 ^ d * (9 * 6561 ^ 2 * X ^ 2 * (324 * A) * 216), by positivity,
    fun {Q a z} u {s t} hs ht hst hz ↦ ?_⟩
  set σ := 1 - s - t with hσdef
  have hσ : 0 < σ := by linarith
  set N := caccioppoliStandardExplicitNoteBoundSplit s t (A * s⁻¹) X
  have hC : (18 : ℝ) ^ d * ((d : ℝ) ^ 2 * caccioppoliStandardExplicitNoteBoundSplit s t
      ((Fintype.card (Fin d) : ℝ) * coarseCaccioppoliLocalPatchBufferedAlphaBudgetUnit d s)
      ((Fintype.card (Fin d) : ℝ) * coarseCaccioppoliLocalPatchBufferedCrossBudgetUnit d s)) ≤
        d ^ 2 * 18 ^ d * N := by
    have h1 := boundaryCaccioppoliScaleZeroExplicitConstant_le_envelopeExplicit (d := d) hs ht hst
    have hα : 0 ≤ boundaryScaleZeroAlphaInternalEnvelope d :=
      mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (le_max_left _ _))
    have hχ : 0 ≤ boundaryScaleZeroCrossInternalEnvelope d :=
      mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (le_max_left _ _))
    have h2 := caccioppoliStandardExplicitNoteBoundSplit_mono hs ht hst
      (mul_nonneg hα (inv_nonneg.2 hs.le))
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (inv_nonneg.2 hs.le)) hχ (le_max_right 1 _)
    rw [mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
      (by positivity)
  obtain ⟨b, v, hcore, hrhs⟩ := exists_scale_zero_datum u
  have h := boundary_publicCoreEnergy_le_publicRHS_of_scale_zero_of_unitStandardExplicitBoundSplit
    v hs ht hst (Ch02.dilateVec_mem_openCubeSet_dilateCube (-Q.scale) hz) (by simp) hC
  rw [hcore, hrhs] at h
  refine h.trans ?_
  have h1 : (Ch02.MultiscaleExponent.finite 1).IsAdmissible := le_refl (1 : ℝ)
  have hΛ : 0 ≤ Ch02.LambdaS Q s a := Ch02.LambdaSq_nonneg Q a hs h1
  have hlam := Ch02.lambdaSq_pos Q a ht h1
  have hθ : 0 ≤ Ch02.ThetaRatio Q s t a := div_nonneg hΛ hlam.le
  have hL : 0 ≤ boundaryCaccioppoliParentL2Sq u :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun y ↦ sq_nonneg _)
  have hK : (d ^ 2 * 18 ^ d * N / σ) ^ (2 + 4 * s / σ) * s ^ (-(2 * s / σ)) ≤
      (d ^ 2 * 18 ^ d * (9 * 6561 ^ 2 * X ^ 2 * (324 * A) * 216) / σ) ^ (2 + 4 * s / σ) := by
    have hN : 0 ≤ N / σ := div_nonneg (caccioppoliNoteBound_nonneg hA hX hs ht hst) hσ.le
    have hM : (0 : ℝ) ≤ d ^ 2 * 18 ^ d := by positivity
    generalize (d ^ 2 * 18 ^ d : ℝ) = M at hM ⊢
    rw [mul_div_assoc _ N, mul_div_assoc _ (9 * 6561 ^ 2 * X ^ 2 * (324 * A) * 216),
      Real.mul_rpow hM hN, Real.mul_rpow hM (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (caccioppoliNoteBound_rpow_le hA hX hs ht hst)
      (Real.rpow_nonneg hM _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hθ _)) hΛ)
    (Real.rpow_nonneg three_pos.le _)) hL

/-! ### The rotated cube -/

/-- The localized zero trace is invariant under a homeomorphism with smooth inverse which
transports `H¹₀`. -/
private theorem localizedZeroTrace_comp {U U' V V' : Set (Vec d)} (e : Vec d ≃ₜ Vec d)
    (he : ContDiff ℝ (⊤ : ℕ∞) e.symm) (hU : ∀ w, MemH10 U w → MemH10 U' (w ∘ e))
    (hV : ∀ y ∈ V', e y ∈ V) {u : Vec d → ℝ} (h : Ch01.LocalizedZeroTraceFunctionOn U V u) :
    Ch01.LocalizedZeroTraceFunctionOn U' V' (u ∘ e) := by
  intro η hη hηc hsupp
  have hsub : tsupport (η ∘ e.symm) ⊆ V := fun y hy ↦ by
    rw [tsupport_comp_eq_preimage] at hy
    simpa using hV _ (hsupp hy)
  simpa [Function.comp_def] using
    hU _ (h (η ∘ e.symm) (hη.comp he) (hηc.comp_homeomorph e.symm) hsub)

/-- The rigid motion `y ↦ R(y + x)` as a homeomorphism. -/
private noncomputable def rigidHomeomorph (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) : Vec d ≃ₜ Vec d where
  toFun y := matVecMul R (y + x)
  invFun y := matVecMul (matTranspose R) y - x
  left_inv y := by simp only [matVecMul_transpose_matVecMul hR, add_sub_cancel_right]
  right_inv y := by simp only [sub_add_cancel, matVecMul_matVecMul_transpose hR]
  continuous_toFun := (Matrix.mulVecLin R).continuous_of_finiteDimensional.comp
    (continuous_id.add continuous_const)
  continuous_invFun := ((Matrix.mulVecLin (matTranspose R)).continuous_of_finiteDimensional).sub
    continuous_const

private theorem trace_rigidPull (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x z : Vec d} {l k : ℤ} {u : H1Function (rotCube R x l)}
    (h : Ch01.LocalizedZeroTraceFunctionOn (rotCube R x l) (rotCube R (x + z) k) u.toFun) :
    Ch01.LocalizedZeroTraceFunctionOn (openCubeSet (originCube d l)) (openCubeAtScale z k)
      (H1Function.rigidPull hR x l u).toFun := by
  have hfun : (H1Function.rigidPull hR x l u).toFun = u.toFun ∘ rigidHomeomorph hR x :=
    funext (H1Function.rigidPull_toFun hR x l u)
  rw [hfun]
  refine localizedZeroTrace_comp (rigidHomeomorph hR x) ?_ ?_ (fun y hy ↦ ?_) h
  · exact (Matrix.mulVecLin (matTranspose R)).toContinuousLinearMap.contDiff.sub contDiff_const
  · rintro _ ⟨v, rfl⟩
    refine ⟨H10Function.rigidPull hR x l v, ?_⟩
    rw [H10Function.rigidPull_toH1Function]
    exact funext (H1Function.rigidPull_toFun hR x l _)
  · rw [openCubeAtScale_eq_translateSet, mem_translateSet_iff_sub_mem] at hy
    change y ∈ (fun y ↦ matVecMul R (y + x)) ⁻¹' rotCube R (x + z) k
    rw [preimage_rigid_rotCube hR, cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      neg_add_eq_sub, ← openCubeAtScale_zero_eq_openCubeSet_originCube]
    exact hy

/-- **ABK26 Proposition 2.9**, on `R(x + □_l)`, for all `s, t ∈ (0, 1)` with `s + t < 1`: if
`-∇·a∇u = 0` in `R(x + □_l)` and `u = 0` on `∂R(x + □_l) ∩ R(x + z + □_{l-1})`, `z ∈ □_l`, then the
mean of `∇u·a∇u` over `R(x + z + □_{l-2}) ∩ R(x + □_l)` is at most
`(C/(1-s-t))^{2+4s/(1-s-t)} (Λ_s/λ_t)^{s/(1-s-t)} Λ_s 3^{-2l} ⨍ u²`, with `C = C(d)`. For `l = 0`,
`x = 0` and `R = 1` this is the printed display. The case `t ≤ 1/2` is
`exists_caccioppoli_rotCube`. -/
theorem exists_caccioppoli_rotCube_of_add_lt_one (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x l) a →
      ∀ s t : ℝ, 0 < s → 0 < t → s + t < 1 →
      ∀ z ∈ openCubeSet (originCube d l), ∀ u : H1Function (rotCube R x l),
        IsDivFormWeakSolutionOn a (rotCube R x l) u 0 →
        Ch01.LocalizedZeroTraceFunctionOn (rotCube R x l) (rotCube R (x + z) (l - 1)) u.toFun →
        volumeAverage (rotCube R x l ∩ rotCube R (x + z) (l - 2))
            (fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) ≤
          (C / (1 - s - t)) ^ (2 + 4 * s / (1 - s - t)) *
            (upperEllipticity s (.finite 1) R x l a /
              lowerEllipticity t (.finite 1) R x l a) ^ (s / (1 - s - t)) *
            upperEllipticity s (.finite 1) R x l a * (3 : ℝ) ^ (-2 * (l : ℝ)) *
            volumeAverage (rotCube R x l) (fun y ↦ u.toFun y ^ 2) := by
  obtain ⟨C, hC, H⟩ := exists_caccioppoli_datum d
  refine ⟨C, hC, fun R hR x l a ha s t hs ht hst z hz u hu htr ↦ ?_⟩
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  have h0 : ∀ y, rigidPullVec R x (0 : Vec d → Vec d) y = 0 := fun _ ↦ Matrix.mulVec_zero _
  let D : BoundaryCaccioppoliDatum (originCube d l) F z :=
    { toH1 := H1Function.rigidPull hR x l u
      isHarmonic := ⟨⟨_, rfl⟩, fun φ ↦ by
        refine ((forcedCubeSolutionRigidPull hR hF hu).weakSolution φ).trans ?_
        simp only [h0, vecDot, neg_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
          integral_zero]⟩
      zeroTraceOnBoundaryPatch := trace_rigidPull hR htr }
  have hE : volumeAverage (rotCube R x l ∩ rotCube R (x + z) (l - 2))
      (fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) =
        boundaryCaccioppoliCoreEnergy D := by
    have hV : (fun y ↦ matVecMul R (y + x)) ⁻¹' (rotCube R x l ∩ rotCube R (x + z) (l - 2)) ⊆
        openCubeSet (originCube d l) := (preimage_core hR x z l).trans_subset Set.inter_subset_left
    rw [← localizedCoeffEnergyValue_rigidPull hR hF u hV, preimage_core hR]
    rfl
  have hL2 : volumeAverage (rotCube R x l) (fun y ↦ u.toFun y ^ 2) =
      boundaryCaccioppoliParentL2Sq D := by
    have hpre := preimage_rigid_rotCube hR x 0 l
    rw [add_zero, cube_zero_eq] at hpre
    rw [← volumeAverage_comp_rigid hR x, hpre]
    exact congrArg (volumeAverage _) (funext fun y ↦
      congrArg (· ^ 2) (H1Function.rigidPull_toFun hR x l u y).symm)
  rw [hE, hL2, upperEllipticity_eq hF, lowerEllipticity_eq hF]
  exact H D hs ht hst hz

end AnomalousScaling
