module

public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
public import Homogenization.Book.Ch02.Setup
import AZCondensed.Prelim.Dirichlet.AtomResponse
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Model.Basic.Domains
import Homogenization.Internal.Ch02.Adapters
import Homogenization.Internal.Ch02.Representatives
import Homogenization.Deterministic.CoarsePoincare.Setup.Conversions
import Homogenization.Probability.LocalEllipticitySlices
import AZCondensed.Prelim.Necas3.AtomTransport
import Homogenization.CoarseGraining.BlockResponse.Foundations.BasicIdentities

/-! # The response estimates used for affine data

The Chapter 2 scalar response formula gives the flux bound. A bounded
representative gives uniform domination of the weighted atom series.

Adapted from `AnomalousScaling/Prelim/Defs/CoeffFamily.lean` (the essential bound).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Homogenization.Internal.Ch02 Homogenization.Internal.Ch02.BookCh02
open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Observable
open Algsuperdiff.Section4.Provider.Annular
open scoped ENNReal Pointwise

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem exists_ae_ellipticMatrix_of_scalar_symm {U : Set (Vec d)}
    {a : CoeffField d} {ν : ℝ} (hν : 0 < ν)
    (ha : IsUniformlyElliptic U a)
    (hs : ∀ᵐ x ∂volume.restrict U, symmPart (a x) = ν • (1 : Mat d)) :
    ∃ Λ : ℝ, ν ≤ Λ ∧ ∀ᵐ x ∂volume.restrict U, IsEllipticMatrix ν Λ (a x) := by
  let c (i j : Fin d) :=
    (eLpNormEssSup (fun x ↦ a x i j) (volume.restrict U)).toReal
  let B := ∑ i : Fin d, ∑ j : Fin d, c i j
  have hc (i j : Fin d) : ∀ᵐ x ∂volume.restrict U, |a x i j| ≤ c i j := by
    have hfin := (eLpNormEssSup_le_eLpNorm_top.trans_lt (ha.1 i j).eLpNorm_lt_top).ne
    filter_upwards [enorm_ae_le_eLpNormEssSup (fun x ↦ a x i j) (volume.restrict U)] with x hx
    rw [← ofReal_norm] at hx
    have hb := ENNReal.toReal_mono hfin hx
    rw [ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs] at hb
    exact hb
  have hB (i j : Fin d) : c i j ≤ B :=
    (Finset.single_le_sum (f := c i) (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, c i j)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i))
  refine ⟨((d : ℝ) * d * B ^ 2 + ν ^ 2) / ν, ?_, ?_⟩
  · rw [le_div_iff₀ hν]
    nlinarith only [sq_nonneg ((d : ℝ) * B)]
  · filter_upwards [hs, ae_all_iff.2 fun i ↦ ae_all_iff.2 (hc i)] with x hx hb
    exact isEllipticMatrix_of_symmPart_and_entry_bound hν hx (fun i j ↦ (hb i j).trans (hB i j))

private theorem exists_coeffOn_of_scalar_symm (U : Domain d)
    (a : CoeffField d) (ha : IsUniformlyElliptic (U : Set (Vec d)) a)
    {ν : ℝ} (hν : 0 < ν)
    (hs : ∀ᵐ x ∂volumeMeasureOn (U : Set (Vec d)), symmPart (a x) = ν • (1 : Mat d)) :
    ∃ A : CoeffOn U, A.toCoeffField = a ∧ A.lam = ν := by
  obtain ⟨Λ, hΛ, h⟩ := exists_ae_ellipticMatrix_of_scalar_symm hν ha hs
  refine ⟨⟨a, ν, Λ, hν, hΛ, ?_, h⟩, rfl, rfl⟩
  intro i j
  refine (ha.1 i j).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem U.measurableSet] with x hx
  simp [restrictCoeffField, hx]

private theorem affine_atom_nonneg (U : Set (Vec d)) (a : CoeffField d) (σ : ℝ) :
    0 ≤ homogenizationAtom U a σ := by
  apply Real.sSup_nonneg
  rintro r ⟨b, _, e, _, rfl⟩
  exact responseJ_nonneg U _ _ b

private theorem affine_atom_response_eq [NeZero d] (U : Domain d) (A : CoeffOn U)
    (σ : PositiveScalar) {ν : ℝ} (hν : 0 < ν)
    (hs : ∀ᵐ x ∂volumeMeasureOn (U : Set (Vec d)), symmPart (A x) = scalarMatrix ν) :
    let V : Set ℝ := {r | ∃ b : CoeffOn U, (b = A ∨ b = A.transpose) ∧
      ∃ f : Solution U b, 0 < average U (fun x ↦ vecNormSq (f.toH1.grad x)) ∧
        r = vecNormSq (averageVec U (fun x ↦
          matVecMul (b x - isotropicComparatorMatrix σ) (f.toH1.grad x))) /
          average U (fun x ↦ vecNormSq (f.toH1.grad x))}
    BddAbove V ∧ homogenizationAtom (U : Set (Vec d)) A.toCoeffField σ =
      (2 * σ.1 * ν)⁻¹ * sSup V := by
  have h := Prelim.atom_response_variational_identity U A σ hν hs
  intro V
  refine ⟨h.2.1, ?_⟩
  rw [← h.2.2, h.1]
  have hset : {r | ∃ a : CoeffField d,
      (a = A.toCoeffField ∨ a = fun x ↦ matTranspose (A x)) ∧
      ∃ e : Vec d, vecNormSq e = 1 ∧
        r = ResponseJ (U : Set (Vec d)) ((Real.sqrt (σ : ℝ))⁻¹ • e)
          (Real.sqrt (σ : ℝ) • e) a} =
      scalarResponseSet A σ ∪ scalarResponseSet A.transpose σ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_union, scalarResponseSet,
      ← vecNorm_sq_eq_vecNormSq, pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero]
    constructor
    · rintro ⟨b, hb | hb, e, he, rfl⟩
      · subst b
        exact Or.inl ⟨e, he, (book_responseJ_eq_ResponseJ U A _ _).symm⟩
      · subst b
        exact Or.inr ⟨e, he, (book_responseJ_eq_ResponseJ U A.transpose _ _).symm⟩
    · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
      · exact ⟨_, Or.inl rfl, e, he, book_responseJ_eq_ResponseJ U A _ _⟩
      · exact ⟨_, Or.inr rfl, e, he, book_responseJ_eq_ResponseJ U A.transpose _ _⟩
  have hcompact (b : CoeffOn U) : BddAbove (scalarResponseSet b σ) := by
    have hc : Continuous fun e : Vec d ↦ responseJ U b (inverseSqrtLoad σ e) (sqrtLoad σ e) := by
      simp_rw [responseJ_eq_coarseMatrices_formula_canonical]
      unfold inverseSqrtLoad sqrtLoad vecDot matVecMul
      fun_prop
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) 1).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨C, ?_⟩
    rintro r ⟨e, he, rfl⟩
    apply (le_abs_self _).trans (hC e ?_)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    exact (PiLp.norm_apply_le (WithLp.toLp 2 e : EuclideanSpace ℝ (Fin d)) i).trans_eq he
  have hnonempty (b : CoeffOn U) : (scalarResponseSet b σ).Nonempty := by
    let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    refine ⟨_, basisVec i, ?_, rfl⟩
    rw [← pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero,
      vecNorm_sq_eq_vecNormSq, vecNormSq_basisVec]
  unfold homogenizationAtom
  rw [hset, scalarResponseMax, scalarResponseMax]
  exact csSup_union (hcompact A) (hnonempty A) (hcompact A.transpose) (hnonempty A.transpose)

/-- The flux discrepancy of either harmonic equation is bounded by the
scalar response atom and the gradient energy (Section 3.2). -/
theorem affine_flux_response_bound [NeZero d] (U : Domain d)
    (a : CoeffField d) (ha : IsUniformlyElliptic (U : Set (Vec d)) a)
    (ν σ : ℝ) (hν : 0 < ν) (hσ : 0 < σ)
    (hs : ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), symmPart (a x) = ν • (1 : Mat d))
    (b : CoeffField d) (hb : b = a ∨ b = fun x ↦ matTranspose (a x))
    (f : AHarmonicFunction b (U : Set (Vec d))) :
    vecNormSq (volumeAverageVec (U : Set (Vec d)) (fun x ↦
      matVecMul (b x - σ • (1 : Mat d)) (f.toH1.grad x))) ≤
      2 * σ * ν * homogenizationAtom (U : Set (Vec d)) a σ *
        volumeAverage (U : Set (Vec d)) (fun x ↦ vecNormSq (f.toH1.grad x)) := by
  obtain ⟨A, rfl, _⟩ := exists_coeffOn_of_scalar_symm U a ha hν hs
  let s : PositiveScalar := ⟨σ, hσ⟩
  have h := affine_atom_response_eq U A s hν hs
  have hh : ∃ B : CoeffOn U, (B = A ∨ B = A.transpose) ∧ B.toCoeffField = b := by
    rcases hb with rfl | rfl
    · exact ⟨A, Or.inl rfl, rfl⟩
    · exact ⟨A.transpose, Or.inr rfl, rfl⟩
  obtain ⟨B, hB, rfl⟩ := hh
  let c := 2 * σ * ν
  have hc : 0 < c := by dsimp [c]; positivity
  let E := average U (fun x ↦ vecNormSq (f.toH1.grad x))
  let Y := averageVec U (fun x ↦ matVecMul (B x - isotropicComparatorMatrix s) (f.toH1.grad x))
  have hsI : isotropicComparatorMatrix s = σ • (1 : Mat d) := by
    ext i j
    simp [isotropicComparatorMatrix, s, Matrix.one_apply]
  change vecNormSq (volumeAverageVec _ _) ≤ c * homogenizationAtom _ _ _ * E
  have hY : Y = volumeAverageVec (U : Set (Vec d)) (fun x ↦
      matVecMul (B x - σ • (1 : Mat d)) (f.toH1.grad x)) := by
    rw [show Y = averageVec U _ from rfl, hsI]
    rfl
  rw [← hY]
  have hE : 0 ≤ E := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
  by_cases hEpos : 0 < E
  · have hle := le_csSup h.1 ⟨B, hB, f, hEpos, rfl⟩
    rw [h.2, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    exact (div_le_iff₀ hEpos).mp hle
  · have hEzero := le_antisymm (le_of_not_gt hEpos) hE
    have hvol : 0 < (volume (U : Set (Vec d))).toReal :=
      ENNReal.toReal_pos (U.isOpen.measure_pos volume U.nonempty).ne'
        U.isBoundedDomain.isBounded.measure_lt_top.ne
    have hzero : (∫ x in (U : Set (Vec d)), vecNormSq (f.toH1.grad x)) = 0 :=
      (mul_eq_zero.mp hEzero).resolve_left (inv_ne_zero hvol.ne')
    have hae :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ vecNormSq_nonneg _)
        (integrableOn_vecNormSq_h1Grad f.toH1)).1 hzero
    have hz : Y = 0 := by
      ext k
      change volumeAverage (U : Set (Vec d)) _ = 0
      unfold volumeAverage
      rw [integral_congr_ae (g := fun _ ↦ 0) ?_, integral_zero, mul_zero]
      filter_upwards [hae] with x hx
      rw [vecNormSq_eq_zero hx, matVecMul_zero, Pi.zero_apply]
    rw [hEzero, mul_zero, hz]
    exact le_of_eq (by simp [vecNormSq, vecDot])

private theorem affine_atom_uniform_bound (Q : Domain d) (a : CoeffField d)
    (ha : IsUniformlyElliptic (Q : Set (Vec d)) a) {ν σ : ℝ} (hν : 0 < ν)
    (hs : ∀ᵐ x ∂volume.restrict (Q : Set (Vec d)), symmPart (a x) = ν • (1 : Mat d)) :
    ∃ C ≥ 0, ∀ (z : Vec d) (n : ℤ), cube z n ⊆ (Q : Set (Vec d)) →
      homogenizationAtom (cube z n) a σ ≤ C := by
  classical
  obtain ⟨A, rfl, _⟩ := exists_coeffOn_of_scalar_symm Q a ha hν hs
  let b := pointwiseCoeffField Q A
  let C := A.lam⁻¹ * (A.Lam ^ 2 * (Real.sqrt σ)⁻¹ ^ 2 + (Real.sqrt σ) ^ 2)
  refine ⟨C, by dsimp [C]; positivity [A.lam_pos], ?_⟩
  intro z n hsub
  let U := cube z n
  have hU := Model.cube_isDomain z n
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  have hvol : (volume U).toReal ≠ 0 := by
    rw [Prelim.volume_cube_toReal z n]
    positivity
  have hμ : volume.restrict U ≤ volume.restrict (Q : Set (Vec d)) :=
    Measure.restrict_mono hsub le_rfl
  have hab : A.toCoeffField =ᵐ[volume.restrict U] b :=
    ae_mono hμ (pointwiseCoeffField_ae_eq Q A).symm
  have hEll : IsEllipticFieldOn A.lam A.Lam U b :=
    ⟨by
      have heq : (fun x i j ↦ if x ∈ U then b x i j else 0) = U.indicator b := by
        funext x i j
        by_cases hx : x ∈ U <;> simp [hx, Set.indicator]
      rw [heq]
      exact (pointwiseCoeffField_measurable Q A).indicator hU.1.measurableSet,
      fun x hx ↦ (pointwiseCoeffField_isEllipticFieldOn Q A).2 x (hsub hx)⟩
  have hload (g : CoeffField d) (hg : IsEllipticFieldOn A.lam A.Lam U g)
      (e : Vec d) (he : vecNormSq e = 1) :
      ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) g ≤ C := by
    simpa only [C, vecNormSq_smul, he, mul_one] using
      responseJ_le_plainUpperBound_of_isEllipticFieldOn hg hvol
        ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e)
  rw [Necas.homogenizationAtom_congr_ae hab]
  apply Real.sSup_le _ (by dsimp [C]; positivity [A.lam_pos])
  rintro r ⟨b', rfl | rfl, e, he, rfl⟩
  · exact hload b hEll e he
  · exact hload _ (isEllipticFieldOn_adjointCoeffField hEll) e he

/-- The square of the homogenization error is the sum of the weighted atoms
in (499–503). Boundedness and ellipticity on the parent suffice for summability. -/
theorem affine_homogenization_error_hasSum (y : Vec d) (n : ℤ) (a : CoeffField d)
    (ha : IsUniformlyElliptic (cube y n) a)
    (ν σ t : ℝ) (hν : 0 < ν) (_hσ : 0 < σ) (ht : 0 < t)
    (hs : ∀ᵐ x ∂volume.restrict (cube y n), symmPart (a x) = ν • (1 : Mat d)) :
    HasSum (fun j : ℕ ↦ (1 - (3 : ℝ) ^ (-2 * t)) *
      (3 : ℝ) ^ (-2 * t * (j : ℝ)) *
        ⨆ i : {i // i ∈ cellIndex d (n - (j : ℤ)) n},
          homogenizationAtom
            (cube (y + (3 : ℝ) ^ (n - (j : ℤ)) • fun k ↦ (i.1 k : ℝ))
              (n - (j : ℤ))) a σ)
      (homogenizationError y n t a σ ^ 2) := by
  let Q : Domain d :=
    ⟨cube y n, by rw [Prelim.cube_eq_axisCube]; exact isOpenBoundedConvexDomain_axisCube _ _,
      (Model.cube_isDomain y n).2.2⟩
  obtain ⟨C, hC, hbound⟩ := affine_atom_uniform_bound Q a ha hν (σ := σ) hs
  let ρ := (3 : ℝ) ^ (-2 * t)
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ' : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let J (j : ℕ) := ⨆ i : {i // i ∈ cellIndex d (n - (j : ℤ)) n},
    homogenizationAtom
      (cube (y + (3 : ℝ) ^ (n - (j : ℤ)) • fun k ↦ (i.1 k : ℝ))
        (n - (j : ℤ))) a σ
  have hj₀ (j : ℕ) : 0 ≤ J j := Real.iSup_nonneg fun _ ↦ affine_atom_nonneg _ _ _
  have hjC (j : ℕ) : J j ≤ C := by
    apply Real.iSup_le _ hC
    intro i
    exact hbound _ _ (Necas.atom_subcube_subset y (by omega) i.2)
  have hp (j : ℕ) : (3 : ℝ) ^ (-2 * t * (j : ℝ)) = ρ ^ j := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  have hsum : Summable (fun j : ℕ ↦ (3 : ℝ) ^ (-2 * t * (j : ℝ)) * J j) := by
    apply ((summable_geometric_of_lt_one hρ hρ').mul_right C).of_nonneg_of_le
    · exact fun j ↦ mul_nonneg (by positivity) (hj₀ j)
    · intro j
      rw [hp]
      exact mul_le_mul_of_nonneg_left (hjC j) (pow_nonneg hρ _)
  have hsq : homogenizationError y n t a σ ^ 2 =
      (1 - ρ) * ∑' j : ℕ, (3 : ℝ) ^ (-2 * t * (j : ℝ)) * J j := by
    unfold homogenizationError
    apply Real.sq_sqrt
    exact mul_nonneg (sub_nonneg.mpr hρ'.le)
      (tsum_nonneg fun j ↦ mul_nonneg (by positivity) (hj₀ j))
  rw [hsq]
  convert hsum.hasSum.mul_left (1 - ρ) using 2
  ring

end AZCondensed.Maximal
