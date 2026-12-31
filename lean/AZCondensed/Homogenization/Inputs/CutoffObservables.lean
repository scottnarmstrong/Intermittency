module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.coeffField
public import AZCondensed.Frozen.Defs.sigmaBar
public import Algsuperdiff.Section3.Cutoff.Finite
import AZCondensed.Prelim.Dirichlet.AtomResponse
public import Algsuperdiff.Section3.Cutoff.Summability
public import Algsuperdiff.Section3.Cutoff.Symmetry
import Algsuperdiff.Section3.Observable.CutoffHomogenizationError
import Algsuperdiff.Section4.Provider.ExcessDecay.StabilityIndexCube
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Homogenization.CoarseGraining.Translation
import Homogenization.Geometry.TriadicCubeTranslation
import Homogenization.Internal.Ch02.Adapters

/-! # Cutoff coefficient and cube observables

Adapted from `AnomalousScaling/Prelim/HomogModel/Observables.lean` and
`AnomalousScaling/Prelim/Defs/Error.lean`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Observable
open Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Pointwise

namespace AZCondensed

variable {d : ℕ}

private theorem unit_vec_sq_iff (e : Vec d) : vecNormSq e = 1 ↔ vecNorm e = 1 := by
  rw [← vecNorm_sq_eq_vecNormSq]
  exact pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero

private theorem coeffFamily_atom_block [NeZero d] (F : TriadicCoeffFamily d)
    (R : TriadicCube d) (σ : PositiveScalar) {ν : ℝ} (hν : 0 < ν)
    (hb : ∀ᵐ x ∂volumeMeasureOn (cubeDomain R : Set (Vec d)),
      symmPart (F.coeffOn R x) = scalarMatrix ν) :
    homogenizationAtom (openCubeSet R) (F.coeffOn R).toCoeffField σ =
      Book.Ch02.normalizedBlockResponseMax R F (isotropicComparatorMatrix σ) := by
  let b := F.coeffOn R
  have hblock := (Prelim.atom_response_variational_identity (cubeDomain R) b σ hν hb).1
  change Book.Ch02.normalizedBlockResponseMax R F (isotropicComparatorMatrix σ) =
    max (scalarResponseMax b σ) (scalarResponseMax b.transpose σ) at hblock
  rw [hblock]
  have heq : {r | ∃ a : CoeffField d,
      (a = b.toCoeffField ∨
        a = fun x ↦ matTranspose (b x)) ∧
      ∃ e : Vec d, vecNormSq e = 1 ∧
        r = ResponseJ (openCubeSet R) ((Real.sqrt (σ : ℝ))⁻¹ • e)
          (Real.sqrt (σ : ℝ) • e) a} =
      scalarResponseSet b σ ∪ scalarResponseSet b.transpose σ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_union, scalarResponseSet, unit_vec_sq_iff]
    have h1 (e : Vec d) :
        ResponseJ (openCubeSet R) ((Real.sqrt (σ : ℝ))⁻¹ • e)
          (Real.sqrt (σ : ℝ) • e) b.toCoeffField =
        responseJ (cubeDomain R) b (inverseSqrtLoad σ e) (sqrtLoad σ e) := by
      rw [Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ]
      rfl
    have h2 (e : Vec d) :
        ResponseJ (openCubeSet R) ((Real.sqrt (σ : ℝ))⁻¹ • e)
          (Real.sqrt (σ : ℝ) • e) (fun x ↦ matTranspose (b x)) =
        responseJ (cubeDomain R) b.transpose (inverseSqrtLoad σ e) (sqrtLoad σ e) := by
      rw [Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ]
      rfl
    constructor
    · rintro ⟨a, ha | ha, e, he, rfl⟩
      · subst a
        exact Or.inl ⟨e, he, h1 e⟩
      · subst a
        exact Or.inr ⟨e, he, h2 e⟩
    · rintro (⟨e, he, hr⟩ | ⟨e, he, hr⟩)
      · exact ⟨_, Or.inl rfl, e, he, hr.trans (h1 e).symm⟩
      · exact ⟨_, Or.inr rfl, e, he, hr.trans (h2 e).symm⟩
  unfold homogenizationAtom
  rw [heq, scalarResponseMax, scalarResponseMax]
  have hn (a : CoeffOn (cubeDomain R)) : (scalarResponseSet a σ).Nonempty := by
    let e := basisVec (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ : Fin d)
    exact ⟨_, e, (unit_vec_sq_iff e).mp (vecNormSq_basisVec _), rfl⟩
  exact csSup_union (scalarResponseSet_bddAbove F R σ) (hn b)
    (scalarResponseSet_transpose_bddAbove F R σ) (hn b.transpose)

theorem cutoff_atom_block [NeZero d] (M : ABKModel d) (L : ℤ)
    (ω : CutoffSample d) (R : TriadicCube d) (σ : PositiveScalar) :
    homogenizationAtom (openCubeSet R) (coefficientCutoff M.nu L ω) σ =
      Book.Ch02.normalizedBlockResponseMax R (coefficientCutoffTriadicCoeffFamily M L ω)
        (isotropicComparatorMatrix σ) :=
  coeffFamily_atom_block (coefficientCutoffTriadicCoeffFamily M L ω) R σ M.nu_pos
    (Filter.Eventually.of_forall fun x ↦ symmPart_coefficientCutoff M.nu L ω x)

theorem centered_error_eq_errorOnCube [NeZero d] (m : ℤ) {s : ℝ} (hs : 0 < s)
    (σ : PositiveScalar) (a : CoeffField d) (F : TriadicCoeffFamily d) {ν : ℝ}
    (hν : 0 < ν) (ha : ∀ x, symmPart (a x) = scalarMatrix ν)
    (hF : ∀ R, (F.coeffOn R).toCoeffField = a) :
    homogenizationError 0 m s a σ =
      Book.Ch02.HomogenizationErrorOnCube (originCube d m) s .infinity (.finite 2)
        F (isotropicComparatorMatrix σ) := by
  have hatom (R : TriadicCube d) :
      homogenizationAtom (openCubeSet R) a σ =
        Book.Ch02.normalizedBlockResponseMax R F (isotropicComparatorMatrix σ) := by
    rw [← hF R]
    exact coeffFamily_atom_block F R σ hν
      (Filter.Eventually.of_forall fun x ↦ by rw [hF]; exact ha x)
  have hmax (n : ℕ) :
      (⨆ i : {i // i ∈ cellIndex d (m - (n : ℤ)) m},
        homogenizationAtom (cube (0 + (3 : ℝ) ^ (m - (n : ℤ)) • fun j ↦ (i.1 j : ℝ))
          (m - (n : ℤ))) a σ) =
      Book.Ch02.maxDescendantNormalizedBlockResponseAtScale (originCube d m) (m - (n : ℤ))
        F (isotropicComparatorMatrix σ) := by
    let k := m - (n : ℤ)
    have hkm : k ≤ m := by dsimp [k]; omega
    have hmem (i : Fin d → ℤ) :
        i ∈ cellIndex d k m ↔ (⟨k, i⟩ : TriadicCube d) ∈ descendantsAtScale (originCube d m) k := by
      rw [mem_descendantsAtScale_originCube_iff hkm]
      exact ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩
    have hcube (i : Fin d → ℤ) :
        cube (0 + (3 : ℝ) ^ k • fun j ↦ (i j : ℝ)) k = openCubeSet (⟨k, i⟩ : TriadicCube d) := by
      rw [zero_add, cube]
      conv_rhs => rw [openCubeSet_eq_translateSet_originCube_of_triadicCube]
      ext x
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, mem_translateSet_iff_sub_mem]
      change -((3 : ℝ) ^ k • fun j ↦ (i j : ℝ)) + x ∈ _ ↔ x - triadicCubeShift _ ∈ _
      have hshift : triadicCubeShift (⟨k, i⟩ : TriadicCube d) =
          (3 : ℝ) ^ k • fun j ↦ (i j : ℝ) := by
        funext j
        exact mul_comm _ _
      rw [hshift, sub_eq_add_neg, add_comm x]
    unfold Book.Ch02.maxDescendantNormalizedBlockResponseAtScale Book.Ch02.finsetSupReal iSup
    congr 1
    ext r
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨k, i.1⟩, (hmem i.1).mp i.2, by rw [hcube, hatom]⟩
    · rintro ⟨R, hR, rfl⟩
      obtain ⟨hsR, hi⟩ := (mem_descendantsAtScale_originCube_iff hkm R).mp hR
      have hR' : (⟨k, R.index⟩ : TriadicCube d) = R := by cases R; simp_all
      refine ⟨⟨R.index, (hmem R.index).mpr (by rwa [hR'])⟩, ?_⟩
      rw [hcube, hatom, hR']
  have hnon := Algsuperdiff.Section4.Provider.ExcessDecay.homogenizationErrorOnCube_infinity_two_nonneg
    (originCube d m) F (isotropicComparatorMatrix σ) hs
  rw [← Real.sqrt_sq hnon, homogenizationError,
    Book.Ch02.homogenizationErrorOnCube_infinity_two_sq_eq_tsum _ hs]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [hmax, Book.Ch02.geometricWeight_eq_old, Homogenization.geometricWeight,
    Homogenization.geometricDiscount]
  rw [← mul_assoc, show (originCube d m).scale = m from rfl,
    show -2 * s = -s * 2 by ring]
  rfl

theorem centered_cutoff_error [NeZero d] (M : ABKModel d) (m L : ℤ)
    (ω : CutoffSample d) {s : ℝ} (hs : 0 < s) (σ : PositiveScalar) :
    homogenizationError 0 m s (coefficientCutoff M.nu L ω) σ =
      Book.Ch02.HomogenizationErrorOnCube (originCube d m) s .infinity (.finite 2)
        (coefficientCutoffTriadicCoeffFamily M L ω) (isotropicComparatorMatrix σ) :=
  centered_error_eq_errorOnCube m hs σ _ _ M.nu_pos
    (symmPart_coefficientCutoff M.nu L ω) (fun _ ↦ rfl)

theorem atom_translate (z : Vec d) (Q : Set (Vec d)) (a : CoeffField d) (σ : ℝ) :
    homogenizationAtom (translateSet z Q) a σ =
      homogenizationAtom Q (translateCoeffField z a) σ := by
  unfold homogenizationAtom
  congr 1
  ext r
  constructor
  · rintro ⟨b, hb | hb, e, he, hr⟩
    · subst b
      exact ⟨_, Or.inl rfl, e, he, hr.trans (ResponseJ_translateSet_eq_translateCoeffField ..)⟩
    · subst b
      exact ⟨_, Or.inr rfl, e, he, hr.trans (ResponseJ_translateSet_eq_translateCoeffField ..)⟩
  · rintro ⟨b, hb | hb, e, he, hr⟩
    · subst b
      exact ⟨_, Or.inl rfl, e, he, hr.trans (ResponseJ_translateSet_eq_translateCoeffField ..).symm⟩
    · subst b
      exact ⟨_, Or.inr rfl, e, he, hr.trans (ResponseJ_translateSet_eq_translateCoeffField z Q _ _
        (fun x ↦ matTranspose (a x))).symm⟩

theorem error_translate (z : Vec d) (m : ℤ) (s : ℝ) (a : CoeffField d) (σ : ℝ) :
    homogenizationError z m s a σ =
      homogenizationError 0 m s (translateCoeffField z a) σ := by
  unfold homogenizationError
  congr 2
  refine tsum_congr fun n ↦ ?_
  congr 1
  refine iSup_congr fun i ↦ ?_
  rw [← atom_translate]
  congr 1
  rw [zero_add]
  ext x
  rw [mem_translateSet_iff_sub_mem, cube, cube, Set.mem_vadd_set_iff_neg_vadd_mem,
    Set.mem_vadd_set_iff_neg_vadd_mem]
  simp only [vadd_eq_add]
  abel_nf

/-- Stationary translation sends the original law to the same full-measure cutoff
carrier and commutes with the cutoff coefficient at every scale. -/
theorem exists_cutoff_sample_translate (M : ABKModel d) (z : Vec d) :
    ∃ T : (ℤ → ShellField d) → CutoffSample d,
      MeasurePreserving T M.P.toMeasure (cutoffSampleLaw M).toMeasure ∧
      (∀ᵐ ω ∂M.P.toMeasure, ∀ L,
        translateCoeffField z (coeffField M.nu L ω) = coefficientCutoff M.nu L (T ω)) := by
  have he : MeasurableEmbedding (Subtype.val : CutoffSample d → ℤ → ShellField d) :=
    MeasurableEmbedding.subtype_coe (measurableSet_lowerTailGoodSet d)
  obtain ⟨ω₀, hω₀⟩ := (ae_lowerTailGood M).exists
  obtain ⟨S, hS, hSid⟩ := he.exists_measurable_extend
    (measurable_id : Measurable (id : CutoffSample d → CutoffSample d))
    (fun _ ↦ ⟨⟨ω₀, hω₀⟩⟩)
  have hSm : MeasurePreserving S M.P.toMeasure (cutoffSampleLaw M).toMeasure := by
    refine ⟨hS, ?_⟩
    rw [← map_cutoffSampleLaw_val M, Measure.map_map hS he.measurable, hSid, Measure.map_id]
  refine ⟨translateCutoffSample z ∘ S,
    ⟨(measurable_translateCutoffSample z).comp hS, ?_⟩, ?_⟩
  · rw [← Measure.map_map (measurable_translateCutoffSample z) hS, hSm.map_eq,
      map_translateCutoffSample_cutoffSampleLaw]
  · filter_upwards [ae_lowerTailGood M] with ω hω
    intro L
    have hSω : S ω = ⟨ω, hω⟩ := congrFun hSid (⟨ω, hω⟩ : CutoffSample d)
    rw [coeffField, dite_eq_left hω, ← hSω]
    change _ = (coefficientCutoff M.nu L (translateCutoffSample z (S ω))).toFun
    rw [coefficientCutoff_translateCutoffSample]
    rfl

end AZCondensed
