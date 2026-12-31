module

public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
public import Homogenization.Ambient.ScalarMatrix
public import Algsuperdiff.Frozen.Section24.UnitCubeMultiscale.HomogenizationError.UnitCubeHomogenizationError
import AZCondensed.Prelim.Dirichlet.AtomResponse
import Algsuperdiff.Section3.Cutoff.Ellipticity
import Algsuperdiff.Section3.Provider.Multiscale.JCarrierRescale
import Algsuperdiff.Section4.Provider.Annular.AssemblyFeed
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Algsuperdiff.Section4.Provider.Annular.ErrorTransport
import Algsuperdiff.Section4.Support.ErrorSwitch
import Algsuperdiff.Section5.Support.CubeCarrier
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Finite
import Homogenization.CoarseGraining.Translation
import Algsuperdiff.Section3.Provider.CoarseEllipticity.DoubledAdjointEllipticity

/-! # Transport of scalar coefficient responses to the unit cube

Adapted from `AnomalousScaling/Prelim/Defs/CoeffFamily.lean`,
`AnomalousScaling/Prelim/Defs/Response.lean`, `AnomalousScaling/Prelim/Defs/Error.lean` and
`AnomalousScaling/Prelim/Perturb/UnitTransport.lean`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Homogenization.Internal.Ch02 (book_responseJ_eq_ResponseJ)
open Algsuperdiff.Section3.Observable Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.Section5.Support (cubeSetAt_eq_translateSet)
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section3.Provider.Multiscale (responseJ_originCube_dilate)
open Algsuperdiff.Section3.Provider.BadEvents (dilateCube_neg_originCube)
open Algsuperdiff.Section3.Provider.CoarseEllipticity (adjointFamily adjointFamily_coeffOn)
open scoped ENNReal

namespace AZCondensed.Necas

variable {d : ℕ}

private theorem response_ae_congr {U : Set (Vec d)} {a b : CoeffField d}
    (h : a =ᵐ[volume.restrict U] b) (p q : Vec d) :
    ResponseJ U p q a = ResponseJ U p q b := by
  have key (a b : CoeffField d) (h : a =ᵐ[volume.restrict U] b) :
      responseJValueSet U p q a ⊆ responseJValueSet U p q b := by
    rintro m ⟨u, rfl⟩
    refine ⟨⟨u.toH1, u.isHarmonic.of_ae_eq_coeff h⟩, ?_⟩
    unfold volumeAverage
    exact congrArg _ (integral_congr_ae (h.mono fun x hx ↦ by
      simp only [scalarResponseIntegrand, hx]))
  exact congrArg sSup (Set.Subset.antisymm (key a b h) (key b a h.symm))

private theorem atom_eq_of_responses {U V : Set (Vec d)} {a b : CoeffField d} (σ : ℝ)
    (h : ∀ p q, ResponseJ U p q a = ResponseJ V p q b)
    (ht : ∀ p q, ResponseJ U p q (fun x ↦ matTranspose (a x)) =
      ResponseJ V p q (fun x ↦ matTranspose (b x))) :
    homogenizationAtom U a σ = homogenizationAtom V b σ := by
  have he (U : Set (Vec d)) (a : CoeffField d) :
      homogenizationAtom U a σ =
        sSup {r | ∃ e : Vec d, vecNormSq e = 1 ∧
          (r = ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) a ∨
           r = ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e)
             (fun x ↦ matTranspose (a x)))} := by
    unfold homogenizationAtom
    congr 1
    ext r
    constructor
    · rintro ⟨c, hc, e, he, rfl⟩
      rcases hc with rfl | rfl
      · exact ⟨e, he, Or.inl rfl⟩
      · exact ⟨e, he, Or.inr rfl⟩
    · rintro ⟨e, he, hr | hr⟩
      · exact ⟨_, Or.inl rfl, e, he, hr⟩
      · exact ⟨_, Or.inr rfl, e, he, hr⟩
  simp only [he, h, ht]

theorem homogenizationAtom_congr_ae {U : Set (Vec d)} {a b : CoeffField d}
    (h : a =ᵐ[volume.restrict U] b) (σ : ℝ) :
    homogenizationAtom U a σ = homogenizationAtom U b σ :=
  atom_eq_of_responses σ (response_ae_congr h) (response_ae_congr (h.mono fun _ hx ↦ congrArg _ hx))

private theorem atom_translate (z : Vec d) (U : Set (Vec d)) (a : CoeffField d) (σ : ℝ) :
    homogenizationAtom (translateSet z U) a σ =
      homogenizationAtom U (translateCoeffField z a) σ :=
  atom_eq_of_responses σ (fun p q ↦ ResponseJ_translateSet_eq_translateCoeffField z U p q a)
    (fun p q ↦ ResponseJ_translateSet_eq_translateCoeffField z U p q (fun x ↦ matTranspose (a x)))

private theorem centered_exists_family {m : ℤ} {a : CoeffField d} {ν : ℝ}
    (hν : 0 < ν)
    (hm : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volumeMeasureOn (openCubeSet (originCube d m))))
    (ha : ∀ᵐ x ∂volumeMeasureOn (openCubeSet (originCube d m)), symmPart (a x) = scalarMatrix ν) :
    ∃ F : TriadicCoeffFamily d,
      (F.coeffOn (originCube d m)).toCoeffField =ᵐ[volumeMeasureOn (openCubeSet (originCube d m))] a := by
  classical
  let Q := originCube d m
  let U := openCubeSet Q
  let C (i j : Fin d) := (eLpNormEssSup (fun x ↦ a x i j) (volumeMeasureOn U)).toReal
  let B := ∑ i : Fin d, ∑ j : Fin d, C i j
  have hC (i j : Fin d) : ∀ᵐ x ∂volumeMeasureOn U, |a x i j| ≤ C i j := by
    have hfin := (eLpNormEssSup_le_eLpNorm_top.trans_lt (hm i j).eLpNorm_lt_top).ne
    filter_upwards [enorm_ae_le_eLpNormEssSup (fun x ↦ a x i j) (volumeMeasureOn U)] with x hx
    rw [← ofReal_norm] at hx
    have hh := ENNReal.toReal_mono hfin hx
    rw [ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs] at hh
    exact hh
  have hB (i j : Fin d) : C i j ≤ B :=
    (Finset.single_le_sum (f := C i) (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, C i j)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i))
  let Λ := ((d : ℝ) * (d : ℝ) * B ^ 2 + ν ^ 2) / ν
  have hΛ : ν ≤ Λ := by dsimp [Λ]; rw [le_div_iff₀ hν]; nlinarith only [sq_nonneg ((d : ℝ) * B)]
  have he : ∀ᵐ x ∂volumeMeasureOn U, IsEllipticMatrix ν Λ (a x) := by
    filter_upwards [ha, ae_all_iff.2 fun i ↦ ae_all_iff.2 (hC i)] with x hx hxb
    exact Algsuperdiff.Section3.Cutoff.isEllipticMatrix_of_symmPart_and_entry_bound hν hx
      (fun i j ↦ (hxb i j).trans (hB i j))
  let b : CoeffOn (cubeDomain Q) := {
    toCoeffField := a
    lam := ν
    Lam := Λ
    lam_pos := hν
    lam_le_Lam := hΛ
    aeStronglyMeasurable := fun i j ↦ (hm i j).aestronglyMeasurable.congr
      ((ae_restrict_mem (measurableSet_openCubeSet Q)).mono fun x hx ↦ by
        simp [restrictCoeffField, hx])
    aeElliptic := he }
  let f := Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField (cubeDomain Q) b
  let good := Homogenization.Internal.Ch02.BookCh02.goodSetData (cubeDomain Q) b
  have hf : Measurable f :=
    Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_measurable (cubeDomain Q) b
  have hfEll (x : Vec d) : IsEllipticMatrix ν Λ (f x) := by
    change IsEllipticMatrix b.lam b.Lam
      (if x ∈ good.set then Homogenization.Internal.Ch02.BookCh02.measurableCoeffField
        (cubeDomain Q) b x else b.lam • 1)
    split_ifs with hx
    · exact good.elliptic x hx
    · exact Homogenization.Internal.Ch02.BookCh02.isEllipticMatrix_smul_one (d := d) hν hΛ
  let F : TriadicCoeffFamily d := {
    coeffOn := fun R ↦
      { toCoeffField := f
        lam := ν
        Lam := Λ
        lam_pos := hν
        lam_le_Lam := hΛ
        aeStronglyMeasurable := fun i j ↦ by
          have hij : Measurable (fun x ↦ f x i j) :=
            measurable_pi_iff.1 (measurable_pi_iff.1 hf i) j
          exact hij.aestronglyMeasurable.congr
            ((ae_restrict_mem (measurableSet_openCubeSet R)).mono fun x hx ↦ by
              simp [restrictCoeffField, hx])
        aeElliptic := Filter.Eventually.of_forall hfEll }
    restrictsTo_of_subset := fun _ ↦ Filter.EventuallyEq.rfl }
  exact ⟨F, Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_ae_eq (cubeDomain Q) b⟩

private theorem atom_cube_eq_translate (z : Vec d) (k : ℤ) :
    cube z k = translateSet z (openCubeSet (originCube d k)) :=
  cubeSetAt_eq_translateSet z k

private theorem atom_child_eq_translate (z : Vec d) (R : TriadicCube d) :
    cube (z + (3 : ℝ) ^ R.scale • fun j ↦ (R.index j : ℝ)) R.scale =
      translateSet z (openCubeSet R) := by
  have hShift : triadicCubeShift R = (3 : ℝ) ^ R.scale • fun j ↦ (R.index j : ℝ) := by
    funext j
    exact mul_comm _ _
  rw [atom_cube_eq_translate, openCubeSet_eq_translateSet_originCube_of_triadicCube R,
    translateSet_translateSet, hShift, add_comm z]

private theorem atom_eq_normalizedBlock [NeZero d] (F : TriadicCoeffFamily d)
    (R : TriadicCube d) (σ : PositiveScalar) {ν : ℝ} (hν : 0 < ν)
    (hs : ∀ᵐ x ∂volumeMeasureOn (openCubeSet R), symmPart ((F.coeffOn R) x) = scalarMatrix ν) :
    homogenizationAtom (openCubeSet R) (F.coeffOn R).toCoeffField σ.1 =
      Book.Ch02.normalizedBlockResponseMax R F (isotropicComparatorMatrix σ) := by
  have hb := (Prelim.atom_response_variational_identity (cubeDomain R) (F.coeffOn R) σ hν hs).1
  change Book.Ch02.normalizedBlockResponseMax R F (isotropicComparatorMatrix σ) = _ at hb
  rw [hb]
  unfold homogenizationAtom scalarResponseMax
  have hunit (e : Vec d) : vecNormSq e = 1 ↔ vecNorm e = 1 := by
    rw [← vecNorm_sq_eq_vecNormSq]
    exact pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero
  have hset : {r | ∃ b : CoeffField d, (b = (F.coeffOn R).toCoeffField ∨
      b = fun x ↦ matTranspose ((F.coeffOn R) x)) ∧ ∃ e : Vec d,
      vecNormSq e = 1 ∧ r = ResponseJ (openCubeSet R) ((Real.sqrt σ.1)⁻¹ • e)
        (Real.sqrt σ.1 • e) b} =
      scalarResponseSet (F.coeffOn R) σ ∪ scalarResponseSet (F.coeffOn R).transpose σ := by
    ext r
    constructor
    · rintro ⟨b, hb, e, he, rfl⟩
      rcases hb with rfl | rfl
      · exact Or.inl ⟨e, (hunit e).1 he, (book_responseJ_eq_ResponseJ ..).symm⟩
      · exact Or.inr ⟨e, (hunit e).1 he, (book_responseJ_eq_ResponseJ (cubeDomain R)
          (F.coeffOn R).transpose ((Real.sqrt σ.1)⁻¹ • e) (Real.sqrt σ.1 • e)).symm⟩
    · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
      · exact ⟨_, Or.inl rfl, e, (hunit e).2 he, book_responseJ_eq_ResponseJ ..⟩
      · exact ⟨_, Or.inr rfl, e, (hunit e).2 he, book_responseJ_eq_ResponseJ (cubeDomain R)
          (F.coeffOn R).transpose ((Real.sqrt σ.1)⁻¹ • e) (Real.sqrt σ.1 • e)⟩
  rw [hset]
  let e : Vec d := basisVec ⟨0, NeZero.pos d⟩
  have he : vecNorm e = 1 := (hunit e).1 (vecNormSq_basisVec _)
  exact csSup_union (scalarResponseSet_bddAbove F R σ) ⟨_, e, he, rfl⟩
    (scalarResponseSet_transpose_bddAbove F R σ) ⟨_, e, he, rfl⟩

private theorem error_eq_centered_family [NeZero d] (z : Vec d) (m : ℤ)
    (a : CoeffField d) (σ : PositiveScalar) {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s)
    (F : TriadicCoeffFamily d)
    (hF : (F.coeffOn (originCube d m)).toCoeffField =ᵐ[volumeMeasureOn (openCubeSet (originCube d m))]
      translateCoeffField z a)
    (hSym : ∀ᵐ x ∂volumeMeasureOn (openCubeSet (originCube d m)),
      symmPart (translateCoeffField z a x) = scalarMatrix ν) :
    homogenizationError z m s a σ.1 =
      Book.Ch02.HomogenizationErrorOnCube (originCube d m) s .infinity (.finite 2) F
        (isotropicComparatorMatrix σ) := by
  have hterm (n : ℕ) :
      (⨆ i : {i // i ∈ cellIndex d (m - (n : ℤ)) m},
        homogenizationAtom (cube (z + (3 : ℝ) ^ (m - (n : ℤ)) • fun j ↦ (i.1 j : ℝ))
          (m - (n : ℤ))) a σ.1) =
      Book.Ch02.maxDescendantNormalizedBlockResponseAtScale (originCube d m) (m - (n : ℤ)) F
        (isotropicComparatorMatrix σ) := by
    let l := m - (n : ℤ)
    have hl : l ≤ m := by dsimp [l]; omega
    have hblock (R : TriadicCube d) (hR : R ∈ descendantsAtScale (originCube d m) l) :
        homogenizationAtom (cube (z + (3 : ℝ) ^ R.scale • fun j ↦ (R.index j : ℝ)) R.scale) a σ.1 =
          Book.Ch02.normalizedBlockResponseMax R F (isotropicComparatorMatrix σ) := by
      have hsub := openCubeSet_subset_of_mem_descendantsAtScale hl hR
      have he : (F.coeffOn R).toCoeffField =ᵐ[volume.restrict (openCubeSet R)]
          translateCoeffField z a :=
        (F.restrictsTo_of_subset hsub).trans (ae_restrict_of_ae_restrict_of_subset hsub hF)
      rw [atom_child_eq_translate, atom_translate, ← homogenizationAtom_congr_ae he]
      apply atom_eq_normalizedBlock F R σ hν
      filter_upwards [he, ae_restrict_of_ae_restrict_of_subset hsub hSym] with x hx hy
      rw [hx, hy]
    unfold Book.Ch02.maxDescendantNormalizedBlockResponseAtScale finsetSupReal
    change sSup (Set.range _) = sSup _
    congr 1
    ext r
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      refine ⟨⟨l, i⟩, ?_, ?_⟩
      · exact (mem_descendantsAtScale_originCube_iff hl _).2 ⟨rfl, hi⟩
      · exact (hblock ⟨l, i⟩ ((mem_descendantsAtScale_originCube_iff hl _).2 ⟨rfl, hi⟩)).symm
    · rintro ⟨R, hR, rfl⟩
      obtain ⟨hr, hi⟩ := (mem_descendantsAtScale_originCube_iff hl R).1 hR
      refine ⟨⟨R.index, hi⟩, ?_⟩
      simpa only [hr] using hblock R hR
  unfold homogenizationError
  simp only [hterm]
  rw [← tsum_mul_left]
  have hw (n : ℕ) : Book.Ch02.geometricWeight s 2 n =
      (1 - (3 : ℝ) ^ (-2 * s)) * (3 : ℝ) ^ (-2 * s * (n : ℝ)) := by
    change (1 - (3 : ℝ) ^ (-s * 2)) * (3 : ℝ) ^ (-s * 2 * (n : ℝ)) = _
    rw [show -s * 2 = -2 * s by ring]
  simp_rw [← mul_assoc, ← hw]
  exact (congrArg Real.sqrt
    (homogenizationErrorOnCube_infinity_two_sq_eq_tsum (originCube d m) hs F
      (isotropicComparatorMatrix σ)).symm).trans (Real.sqrt_sq
        (Algsuperdiff.Section4.Support.homogenizationErrorOnCube_infinity_two_nonneg' _ hs _ _))

/-- The translated scale-`l` cell indexed by `i` lies in the parent cube. -/
theorem atom_subcube_subset (z : Vec d) {m l : ℤ} (hl : l ≤ m)
    {i : Fin d → ℤ} (hi : i ∈ cellIndex d l m) :
    cube (z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)) l ⊆ cube z m := by
  let R : TriadicCube d := ⟨l, i⟩
  have hR : R ∈ descendantsAtScale (originCube d m) l :=
    (mem_descendantsAtScale_originCube_iff hl R).2 ⟨rfl, hi⟩
  have hsub := openCubeSet_subset_of_mem_descendantsAtScale hl hR
  change cube (z + (3 : ℝ) ^ R.scale • fun j ↦ (R.index j : ℝ)) R.scale ⊆ cube z m
  rw [atom_child_eq_translate, atom_cube_eq_translate]
  rintro x ⟨y, hy, rfl⟩
  exact ⟨y, hsub hy, rfl⟩

private theorem dilated_coeff_ae (F : TriadicCoeffFamily d) (z : Vec d) (m : ℤ) (a : CoeffField d)
    (hF : (F.coeffOn (originCube d m)).toCoeffField =ᵐ[volumeMeasureOn (openCubeSet (originCube d m))]
      translateCoeffField z a) :
    ((TriadicCoeffFamily.dilate (-m) F).coeffOn (originCube d 0)).toCoeffField
        =ᵐ[volumeMeasureOn (openCubeSet (originCube d 0))]
      (fun x ↦ a ((3 : ℝ) ^ m • x + z)) := by
  have h := (TriadicCoeffFamily.isDilation_dilate (-m) F (originCube d m)).coeff_ae_eq
  have he := eventuallyEq_comp_undilate_of_ae_eq (-m) hF
  rw [dilateCube_neg_originCube] at h he
  refine h.trans (he.mono fun y hy ↦ ?_)
  rw [dilateCoeffField_apply]
  have hscale : undilateVec (-m) y = (3 : ℝ) ^ m • y := by
    rw [undilateVec, triadicDilationFactor, zpow_neg, inv_inv]
  change (F.coeffOn (originCube d m)).toCoeffField (undilateVec (-m) y) =
    a (undilateVec (-m) y + z) at hy
  rw [hscale] at hy ⊢
  exact hy

private theorem response_of_unit_family (F : TriadicCoeffFamily d) (z : Vec d) (m : ℤ)
    (a : CoeffField d)
    (hF : (F.coeffOn (originCube d m)).toCoeffField =ᵐ[volumeMeasureOn (openCubeSet (originCube d m))]
      translateCoeffField z a) (p q : Vec d) :
    ResponseJ (cube z m) p q a = responseJ (cubeDomain (originCube d 0))
      ((TriadicCoeffFamily.dilate (-m) F).coeffOn (originCube d 0)) p q := by
  rw [atom_cube_eq_translate, ResponseJ_translateSet_eq_translateCoeffField,
    responseJ_originCube_dilate, book_responseJ_eq_ResponseJ]
  exact (response_ae_congr hF p q).symm

/-- Translating and dividing the side length out of a cube preserve the
response atom and the base multiscale error. -/
theorem exists_unit_rescaled_coeff [NeZero d] (z : Vec d) (m : ℤ) (a : CoeffField d)
    (ha : IsUniformlyElliptic (cube z m) a) {ν : ℝ} (hν : 0 < ν)
    (hSym : ∀ᵐ x ∂volumeMeasureOn (cube z m), symmPart (a x) = scalarMatrix ν) :
    ∃ b : CoeffOn (cubeDomain (originCube d 0)),
      b.toCoeffField =ᵐ[volumeMeasureOn (openCubeSet (originCube d 0))]
        (fun x ↦ a ((3 : ℝ) ^ m • x + z)) ∧
      (∀ σ : ℝ, homogenizationAtom (cube z m) a σ =
        homogenizationAtom (openCubeSet (originCube d 0)) b.toCoeffField σ) ∧
      ∀ s σ : ℝ, 0 < s → 0 < σ →
        homogenizationError z m s a σ =
          unitCubeHomogenizationError s .infinity (.finite 2) b (scalarMatrix σ) := by
  let Q := originCube d m
  let U := openCubeSet Q
  have hU : cube z m = translateSet z U := cubeSetAt_eq_translateSet z m
  have hμ := measurePreserving_addRight_restrict_translateSet z U
  have hmem (i j : Fin d) : MemLp (fun x ↦ translateCoeffField z a x i j) ⊤ (volumeMeasureOn U) := by
    have hm := ha.1 i j
    rw [hU] at hm
    exact hm.comp_measurePreserving hμ
  have hs : ∀ᵐ x ∂volumeMeasureOn U, symmPart (translateCoeffField z a x) = scalarMatrix ν := by
    rw [hU] at hSym
    exact hμ.quasiMeasurePreserving.ae hSym
  obtain ⟨F, hF⟩ := centered_exists_family hν hmem hs
  let b := (TriadicCoeffFamily.dilate (-m) F).coeffOn (originCube d 0)
  have he := dilated_coeff_ae F z m a hF
  refine ⟨b, he, fun σ ↦ atom_eq_of_responses σ ?_ ?_, ?_⟩
  · intro p q
    exact (response_of_unit_family F z m a hF p q).trans (book_responseJ_eq_ResponseJ ..)
  · let aT : CoeffField d := fun x ↦ matTranspose (a x)
    have hFt : ((adjointFamily F).coeffOn Q).toCoeffField =ᵐ[volumeMeasureOn U]
        translateCoeffField z aT := hF.mono fun x hx ↦ congrArg matTranspose hx
    let bt := (TriadicCoeffFamily.dilate (-m) (adjointFamily F)).coeffOn (originCube d 0)
    have hbt : CoeffOn.AEEq bt b.transpose := by
      filter_upwards [dilated_coeff_ae (adjointFamily F) z m aT hFt, he] with x hx hxe
      change bt.toCoeffField x = matTranspose (b.toCoeffField x)
      rw [hx, show b.toCoeffField x = _ from hxe]
    intro p q
    calc
      _ = responseJ _ bt p q := response_of_unit_family _ z m aT hFt p q
      _ = responseJ _ b.transpose p q := responseJ_eq_ofAEEq hbt p q
      _ = _ := book_responseJ_eq_ResponseJ ..
  · intro s σ hs₀ hσ
    rw [unitCubeHomogenizationError_dilatedFamily]
    exact error_eq_centered_family z m a ⟨σ, hσ⟩ hν hs₀ F hF hs

end AZCondensed.Necas
