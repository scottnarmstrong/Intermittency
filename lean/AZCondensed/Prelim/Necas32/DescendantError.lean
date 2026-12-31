module

public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
import AZCondensed.Prelim.Dirichlet.AtomResponse
import AZCondensed.Prelim.Necas3.AtomTransport
import Algsuperdiff.Section3.Provider.ErrorComparison.OneCube
import Algsuperdiff.Section4.Provider.Annular.AssemblyFeed
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Algsuperdiff.Section4.Support.ErrorSwitch
import Algsuperdiff.Section5.Support.CubeCarrier
import Algsuperdiff.Section24.UnitCubeMultiscale.CompatibleFamily
import Homogenization.Book.Ch02.Theorems.Dilation
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Finite
import Homogenization.CoarseGraining.Translation
import Homogenization.Geometry.TriadicCubeTranslation

/-! The three descendant bounds for the homogenization error. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Homogenization.Internal.Ch02 (book_responseJ_eq_ResponseJ)
open Algsuperdiff.Section3.Observable
open Algsuperdiff.Section3.Provider.ErrorComparison
open Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.Section5.Support (cubeSetAt_eq_translateSet)
open Algsuperdiff.Section24.UnitCubeMultiscale (exists_compatibleTriadicCoeffFamily)

namespace AZCondensed.Necas

variable {d : ℕ}

private theorem exists_translated_family [NeZero d] (z : Vec d) (m : ℤ)
    (a : CoeffField d) (ha : IsUniformlyElliptic (cube z m) a) {ν : ℝ} (hν : 0 < ν)
    (hs : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = scalarMatrix ν) :
    ∃ F : TriadicCoeffFamily d,
      (F.coeffOn (originCube d m)).toCoeffField =ᵐ[volumeMeasureOn (openCubeSet (originCube d m))]
        translateCoeffField z a := by
  obtain ⟨b, hb, _, _⟩ := exists_unit_rescaled_coeff z m a ha hν hs
  obtain ⟨F, hF⟩ := exists_compatibleTriadicCoeffFamily b
  have hFb : (F.coeffOn (originCube d 0)).toCoeffField =ᵐ[volumeMeasureOn
      (openCubeSet (originCube d 0))] b.toCoeffField := hF
  have he := eventuallyEq_comp_undilate_of_ae_eq m (hFb.trans hb)
  have hc : dilateCube m (originCube d 0) = originCube d m := by simp [dilateCube, originCube]
  have hd := (TriadicCoeffFamily.isDilation_dilate m F (originCube d 0)).coeff_ae_eq
  rw [hc] at he hd
  refine ⟨TriadicCoeffFamily.dilate m F, hd.trans (he.mono fun x hx ↦ ?_)⟩
  have hscale : (3 : ℝ) ^ m • undilateVec m x = x := by
    rw [undilateVec, triadicDilationFactor, smul_smul, mul_inv_cancel₀ (zpow_ne_zero _ three_ne_zero),
      one_smul]
  exact hx.trans (congrArg (fun y : Vec d ↦ a (y + z)) hscale)

private theorem atom_translated_eq_normalized [NeZero d] (z : Vec d) (P : TriadicCube d)
    (a : CoeffField d) (F : TriadicCoeffFamily d) (σ : PositiveScalar) {ν : ℝ}
    (hν : 0 < ν)
    (he : (F.coeffOn P).toCoeffField =ᵐ[volumeMeasureOn (openCubeSet P)] translateCoeffField z a)
    (hs : ∀ᵐ x ∂volumeMeasureOn (openCubeSet P), symmPart ((F.coeffOn P) x) = scalarMatrix ν) :
    homogenizationAtom (translateSet z (openCubeSet P)) a σ.1 =
      Book.Ch02.normalizedBlockResponseMax P F (isotropicComparatorMatrix σ) := by
  let b := F.coeffOn P
  have hJ := (Prelim.atom_response_variational_identity (cubeDomain P) b σ hν hs).1
  change Book.Ch02.normalizedBlockResponseMax P F (isotropicComparatorMatrix σ) = _ at hJ
  have hunit (e : Vec d) : vecNormSq e = 1 ↔ vecNorm e = 1 := by
    rw [← vecNorm_sq_eq_vecNormSq]
    exact pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero
  have hatom :
      homogenizationAtom (translateSet z (openCubeSet P)) a σ.1 =
        homogenizationAtom (openCubeSet P) (translateCoeffField z a) σ.1 := by
    unfold homogenizationAtom
    simp only [ResponseJ_translateSet_eq_translateCoeffField]
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨c, rfl | rfl, e, h, rfl⟩
    all_goals first | exact ⟨_, Or.inl rfl, e, h, rfl⟩ | exact ⟨_, Or.inr rfl, e, h, rfl⟩
  rw [hatom, ← homogenizationAtom_congr_ae he, hJ]
  unfold homogenizationAtom scalarResponseMax
  have hset : {r | ∃ c : CoeffField d, (c = b.toCoeffField ∨ c = fun x ↦ matTranspose (b x)) ∧
        ∃ e : Vec d, vecNormSq e = 1 ∧
          r = ResponseJ (openCubeSet P) ((Real.sqrt σ.1)⁻¹ • e) (Real.sqrt σ.1 • e) c} =
      scalarResponseSet b σ ∪ scalarResponseSet b.transpose σ := by
    ext r
    constructor
    · rintro ⟨c, rfl | rfl, e, h, rfl⟩
      · exact Or.inl ⟨e, (hunit e).1 h, (book_responseJ_eq_ResponseJ (cubeDomain P) b ..).symm⟩
      · exact Or.inr ⟨e, (hunit e).1 h, (book_responseJ_eq_ResponseJ (cubeDomain P) b.transpose ..).symm⟩
    · rintro (⟨e, h, rfl⟩ | ⟨e, h, rfl⟩)
      · exact ⟨_, Or.inl rfl, e, (hunit e).2 h, book_responseJ_eq_ResponseJ (cubeDomain P) b ..⟩
      · exact ⟨_, Or.inr rfl, e, (hunit e).2 h, book_responseJ_eq_ResponseJ (cubeDomain P) b.transpose ..⟩
  rw [show (F.coeffOn P) = b from rfl, hset]
  let e : Vec d := basisVec ⟨0, NeZero.pos d⟩
  have h := (hunit e).1 (vecNormSq_basisVec _)
  exact csSup_union (scalarResponseSet_bddAbove F P σ) ⟨_, e, h, rfl⟩
    (scalarResponseSet_transpose_bddAbove F P σ) ⟨_, e, h, rfl⟩

private theorem cellCube_eq_translate (z : Vec d) (P : TriadicCube d) :
    cube (z + triadicCubeShift P) P.scale = translateSet z (openCubeSet P) := by
  rw [openCubeSet_eq_translateSet_originCube_of_triadicCube, translateSet_translateSet, add_comm]
  exact cubeSetAt_eq_translateSet _ _

private theorem triadicCubeShift_smul (P : TriadicCube d) :
    triadicCubeShift P = (3 : ℝ) ^ P.scale • fun j ↦ (P.index j : ℝ) := by
  funext j
  exact mul_comm _ _

private theorem descendantFrame_eq (z : Vec d) (P R : TriadicCube d) (n : ℕ)
    (hR : R.scale = P.scale - (n : ℤ)) :
    translateSet z (openCubeSet (translateCube (descendantTranslationShift n P.index) R)) =
      cube (z + triadicCubeShift P + triadicCubeShift R) R.scale := by
  rw [← cellCube_eq_translate]
  have hshift : triadicCubeShift (translateCube (descendantTranslationShift n P.index) R) =
      triadicCubeShift P + triadicCubeShift R := by
    have hpow : (3 : ℝ) ^ R.scale * 3 ^ n = (3 : ℝ) ^ P.scale := by
      rw [← zpow_natCast, ← zpow_add₀ three_ne_zero, hR, sub_add_cancel]
    ext i
    simp only [triadicCubeShift, translateCube, descendantTranslationShift, cubeScaleFactor,
      Pi.add_apply, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    linear_combination ((P.index i : ℤ) : ℝ) * hpow
  rw [hshift, ← add_assoc]
  rfl

private theorem error_translated_eq_family (z : Vec d) (P : TriadicCube d)
    (a : CoeffField d) (F : TriadicCoeffFamily d) (σ : PositiveScalar)
    (s : ℝ) (hs : 0 < s) [NeZero d]
    (hAtom : ∀ R, openCubeSet R ⊆ openCubeSet P →
      homogenizationAtom (translateSet z (openCubeSet R)) a σ.1 =
        Book.Ch02.normalizedBlockResponseMax R F (isotropicComparatorMatrix σ)) :
    homogenizationError (z + triadicCubeShift P) P.scale s a σ.1 =
      HomogenizationErrorOnCube P s .infinity (.finite 2) F (isotropicComparatorMatrix σ) := by
  have hterm (n : ℕ) :
      (⨆ i : cellIndex d (P.scale - (n : ℤ)) P.scale,
        homogenizationAtom (cube (z + triadicCubeShift P +
          (3 : ℝ) ^ (P.scale - (n : ℤ)) • fun j ↦ (i.1 j : ℝ)) (P.scale - (n : ℤ))) a σ.1) =
      Book.Ch02.maxDescendantNormalizedBlockResponseAtScale P (P.scale - (n : ℤ)) F
        (isotropicComparatorMatrix σ) := by
    let l := P.scale - (n : ℤ)
    let Q := originCube d P.scale
    let shift := descendantTranslationShift n P.index
    have hl : l ≤ Q.scale := by change P.scale - (n : ℤ) ≤ P.scale; omega
    have hdesc : descendantsAtScale P l = (descendantsAtScale Q l).image (translateCube shift) := by
      have h := descendantsAtScale_translateCube P.index Q hl
      rw [show translateCube P.index Q = P by cases P; simp [translateCube, Q, originCube]] at h
      have hdepth : (Q.scale - l).toNat = n := by
        change (P.scale - (P.scale - (n : ℤ))).toNat = n
        simp
      simpa only [hdepth, shift] using h
    have hmap (R : TriadicCube d) (hR : R ∈ descendantsAtScale Q l) :
        homogenizationAtom (cube (z + triadicCubeShift P + triadicCubeShift R) R.scale) a σ.1 =
          Book.Ch02.normalizedBlockResponseMax (translateCube shift R) F (isotropicComparatorMatrix σ) := by
      have hmem : translateCube shift R ∈ descendantsAtScale P l :=
        hdesc.symm ▸ Finset.mem_image_of_mem _ hR
      rw [← descendantFrame_eq z P R n (descendant_scale_eq_of_mem_descendantsAtScale hR)]
      exact hAtom _ (openCubeSet_subset_of_mem_descendantsAtScale hl hmem)
    unfold Book.Ch02.maxDescendantNormalizedBlockResponseAtScale finsetSupReal
    change sSup (Set.range _) = sSup _
    congr 1
    ext r
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have hR : (⟨l, i⟩ : TriadicCube d) ∈ descendantsAtScale Q l :=
        (mem_descendantsAtScale_originCube_iff hl _).2 ⟨rfl, hi⟩
      refine ⟨translateCube shift ⟨l, i⟩, hdesc.symm ▸ Finset.mem_image_of_mem _ hR, ?_⟩
      simpa only [triadicCubeShift_smul, l] using (hmap ⟨l, i⟩ hR).symm
    · rintro ⟨R, hR, rfl⟩
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp (hdesc ▸ hR)
      obtain ⟨hscale, hidx⟩ := (mem_descendantsAtScale_originCube_iff hl S).1 hS
      refine ⟨⟨S.index, hidx⟩, ?_⟩
      simpa only [triadicCubeShift_smul S, hscale, l] using hmap S hS
  unfold homogenizationError
  simp only [hterm]
  rw [← tsum_mul_left]
  have hw (n : ℕ) : Book.Ch02.geometricWeight s 2 n =
      (1 - (3 : ℝ) ^ (-2 * s)) * (3 : ℝ) ^ (-2 * s * (n : ℝ)) := by
    change (1 - (3 : ℝ) ^ (-s * 2)) * (3 : ℝ) ^ (-s * 2 * (n : ℝ)) = _
    rw [show -s * 2 = -2 * s by ring]
  simp_rw [← mul_assoc, ← hw]
  rw [← homogenizationErrorOnCube_infinity_two_sq_eq_tsum P hs]
  exact Real.sqrt_sq (Algsuperdiff.Section4.Support.homogenizationErrorOnCube_infinity_two_nonneg' P hs F _)

/-- Equation (3.6). The error on a descendant bounds its own atom, decreases with the discount
exponent, and is bounded by the suitably shifted error of the parent. -/
theorem _root_.AZCondensed.homogenizationError_subcube_bounds (z : Vec d) (m l : ℤ) (hlm : l ≤ m)
    (i : Fin d → ℤ) (hi : i ∈ cellIndex d l m)
    (a : CoeffField d) (ha : IsUniformlyElliptic (cube z m) a)
    (ν σ s t : ℝ) (hν : 0 < ν) (hσ : 0 < σ)
    (hs : 0 < s) (hst : s ≤ t)
    (haSym : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)) :
    let y := z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)
    Real.sqrt (homogenizationAtom (cube y l) a σ) ≤ homogenizationError y l t a σ ∧
      homogenizationError y l t a σ ≤ homogenizationError y l s a σ ∧
      homogenizationError y l s a σ ≤
        (3 : ℝ) ^ (s * ((m - l : ℤ) : ℝ)) * homogenizationError z m s a σ := by
  by_cases hd : d = 0
  · subst d
    have hzero (V : Set (Vec 0)) : homogenizationAtom V a σ = 0 := by
      unfold homogenizationAtom
      have h : ∀ e : Vec 0, vecNormSq e ≠ 1 := by
        intro e
        simp [vecNormSq, vecDot]
      simp [h]
    have he (v : Vec 0) (k : ℤ) (r : ℝ) : homogenizationError v k r a σ = 0 := by
      simp [homogenizationError, hzero]
    simp [he, hzero]
  let : NeZero d := ⟨hd⟩
  let Q := originCube d m
  let P : TriadicCube d := ⟨l, i⟩
  let S : PositiveScalar := ⟨σ, hσ⟩
  have hP : P ∈ descendantsAtScale Q l :=
    (mem_descendantsAtScale_originCube_iff hlm P).2 ⟨rfl, hi⟩
  have hsub := openCubeSet_subset_of_mem_descendantsAtScale hlm hP
  obtain ⟨F, hF⟩ := exists_translated_family z m a ha hν haSym
  have hsym : ∀ᵐ x ∂volumeMeasureOn (openCubeSet Q), symmPart (translateCoeffField z a x) = scalarMatrix ν := by
    have hQ : cube z m = translateSet z (openCubeSet Q) := cubeSetAt_eq_translateSet z m
    rw [hQ] at haSym
    exact (measurePreserving_addRight_restrict_translateSet z (openCubeSet Q)).quasiMeasurePreserving.ae haSym
  have hAtom (R : TriadicCube d) (hR : openCubeSet R ⊆ openCubeSet Q) :
      homogenizationAtom (translateSet z (openCubeSet R)) a σ =
        Book.Ch02.normalizedBlockResponseMax R F (isotropicComparatorMatrix S) := by
    have he := (F.restrictsTo_of_subset hR).trans (ae_restrict_of_ae_restrict_of_subset hR hF)
    apply atom_translated_eq_normalized z R a F S hν he
    filter_upwards [he, ae_restrict_of_ae_restrict_of_subset hR hsym] with x hx hy
    rw [show (F.coeffOn R) x = _ from hx, hy]
  have hErrP (r : ℝ) (hr : 0 < r) :
      homogenizationError (z + triadicCubeShift P) P.scale r a σ =
        HomogenizationErrorOnCube P r .infinity (.finite 2) F (isotropicComparatorMatrix S) :=
    error_translated_eq_family z P a F S r hr (fun R hR ↦ hAtom R (hR.trans hsub))
  have hErrQ : homogenizationError z m s a σ =
      HomogenizationErrorOnCube Q s .infinity (.finite 2) F (isotropicComparatorMatrix S) := by
    have hshift : triadicCubeShift Q = 0 := by
      have hzero : (fun j ↦ (Q.index j : ℝ)) = (0 : Vec d) := by
        funext j
        rw [show Q.index j = 0 from rfl, Int.cast_zero, Pi.zero_apply]
      rw [triadicCubeShift_smul, hzero, smul_zero]
    have h := error_translated_eq_family z Q a F S s hs hAtom
    rw [hshift, add_zero] at h
    exact h
  dsimp only
  rw [← show triadicCubeShift P = (3 : ℝ) ^ l • fun j ↦ (i j : ℝ) from triadicCubeShift_smul P]
  have ht := hs.trans_le hst
  change Real.sqrt (homogenizationAtom (cube (z + triadicCubeShift P) P.scale) a σ) ≤
      homogenizationError (z + triadicCubeShift P) P.scale t a σ ∧
    homogenizationError (z + triadicCubeShift P) P.scale t a σ ≤
      homogenizationError (z + triadicCubeShift P) P.scale s a σ ∧
    homogenizationError (z + triadicCubeShift P) P.scale s a σ ≤
      (3 : ℝ) ^ (s * ((m - l : ℤ) : ℝ)) * homogenizationError z m s a σ
  rw [cellCube_eq_translate, hAtom P hsub, hErrP t ht, hErrP s hs, hErrQ, Real.sqrt_eq_rpow]
  refine ⟨rpow_half_normalizedBlockResponseMax_le_homogenizationErrorOnCube_infinity_finite
    P F _ ht one_le_two, ?_, ?_⟩
  · rcases hst.eq_or_lt with rfl | hst'
    · exact le_rfl
    · exact homogenizationErrorOnCube_infinity_finite_le_of_lt P F _ hs hst' one_le_two
  · have hb := homogenizationErrorOnCube_infinity_finite_le_of_mem_descendantsAtScale F
      (isotropicComparatorMatrix S) hs one_le_two hP
    change _ ≤ (3 : ℝ) ^ (s * (((m - l).toNat : ℕ) : ℝ)) * _ at hb
    rwa [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hlm)] at hb

end AZCondensed.Necas
