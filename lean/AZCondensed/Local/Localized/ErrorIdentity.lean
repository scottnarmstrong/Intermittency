module

public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import AZCondensed.Frozen.Defs.coeffField
public import AZCondensed.Frozen.Defs.sigmaBar
public import Algsuperdiff.Section4.Support.ErrorAtoms
import AZCondensed.Prelim.Dirichlet.AtomResponse
import Algsuperdiff.Section4.Provider.ExcessDecay.TranslationTransportAssembly
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Algsuperdiff.Section4.Support.FluxCorrectedRepresentative
import Algsuperdiff.Section4.Provider.ExcessDecay.StabilityIndexCube
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Finite
import Homogenization.Internal.Ch02.Adapters
import Homogenization.CoarseGraining.Translation

/-! # Identification of the literal scalar error with ABK's corrected error

Adapted from `AnomalousScaling/Prelim/Defs/Error.lean`. The scalar response identity has already
been proved in AZCondensed.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3 Algsuperdiff.Section3.Observable
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped Pointwise

namespace AZCondensed.Local

variable {d : ℕ}

private theorem cube_eq_translateSet (z : Vec d) (k : ℤ) :
    cube z k = translateSet z (openCubeSet (originCube d k)) := by
  ext x
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_translateSet_iff_sub_mem,
    vadd_eq_add, neg_add_eq_sub]

private theorem localized_atom_translate (z : Vec d) (Q : Set (Vec d))
    (a : CoeffField d) (σ : ℝ) :
    homogenizationAtom (translateSet z Q) a σ =
      homogenizationAtom Q (translateCoeffField z a) σ := by
  unfold homogenizationAtom
  congr 1
  ext r
  constructor
  · rintro ⟨b, hb, e, he, rfl⟩
    rcases hb with rfl | rfl
    · exact ⟨_, Or.inl rfl, e, he, ResponseJ_translateSet_eq_translateCoeffField ..⟩
    · exact ⟨_, Or.inr rfl, e, he, ResponseJ_translateSet_eq_translateCoeffField ..⟩
  · rintro ⟨b, hb, e, he, rfl⟩
    rcases hb with rfl | rfl
    · exact ⟨_, Or.inl rfl, e, he, (ResponseJ_translateSet_eq_translateCoeffField ..).symm⟩
    · exact ⟨_, Or.inr rfl, e, he, (ResponseJ_translateSet_eq_translateCoeffField z Q _ _
        (fun x ↦ matTranspose (a x))).symm⟩

private theorem localized_error_translate (z : Vec d) (m : ℤ) (s : ℝ)
    (a : CoeffField d) (σ : ℝ) :
    homogenizationError z m s a σ =
      homogenizationError 0 m s (translateCoeffField z a) σ := by
  unfold homogenizationError
  congr 2
  apply tsum_congr
  intro n
  congr 1
  apply iSup_congr
  intro i
  rw [cube_eq_translateSet, cube_eq_translateSet, zero_add]
  rw [add_comm z, ← translateSet_translateSet _ z]
  exact localized_atom_translate z _ a σ

private theorem localized_atom_eq_block [NeZero d] (F : TriadicCoeffFamily d)
    (R : TriadicCube d) (σ : PositiveScalar) {ν : ℝ} (hν : 0 < ν)
    (hs : ∀ᵐ x ∂volumeMeasureOn (openCubeSet R),
      symmPart ((F.coeffOn R) x) = scalarMatrix ν) :
    homogenizationAtom (openCubeSet R) (F.coeffOn R).toCoeffField σ.1 =
      normalizedBlockResponseMax R F (isotropicComparatorMatrix σ) := by
  have hb := (Prelim.atom_response_variational_identity (cubeDomain R) (F.coeffOn R) σ hν hs).1
  change normalizedBlockResponseMax R F (isotropicComparatorMatrix σ) = _ at hb
  rw [hb]
  unfold homogenizationAtom scalarResponseMax
  have he (e : Vec d) : vecNormSq e = 1 ↔ vecNorm e = 1 := by
    rw [← vecNorm_sq_eq_vecNormSq]
    exact pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero
  have hset : {r | ∃ b : CoeffField d, (b = (F.coeffOn R).toCoeffField ∨
      b = fun x ↦ matTranspose ((F.coeffOn R) x)) ∧ ∃ e : Vec d,
      vecNormSq e = 1 ∧ r = ResponseJ (openCubeSet R) ((Real.sqrt σ.1)⁻¹ • e)
        (Real.sqrt σ.1 • e) b} =
      scalarResponseSet (F.coeffOn R) σ ∪ scalarResponseSet (F.coeffOn R).transpose σ := by
    ext r
    constructor
    · rintro ⟨b, h, e, hu, rfl⟩
      rcases h with rfl | rfl
      · exact Or.inl ⟨e, (he e).1 hu, (Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ ..).symm⟩
      · exact Or.inr ⟨e, (he e).1 hu, (Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ
          (cubeDomain R) (F.coeffOn R).transpose _ _).symm⟩
    · rintro (⟨e, hu, rfl⟩ | ⟨e, hu, rfl⟩)
      · exact ⟨_, Or.inl rfl, e, (he e).2 hu, Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ ..⟩
      · exact ⟨_, Or.inr rfl, e, (he e).2 hu, Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ ..⟩
  rw [hset]
  have hunit : ∃ e : Vec d, vecNorm e = 1 :=
    ⟨basisVec ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩,
      (he _).1 (vecNormSq_basisVec _)⟩
  obtain ⟨e, he⟩ := hunit
  exact csSup_union (scalarResponseSet_bddAbove F R σ) ⟨_, e, he, rfl⟩
    (scalarResponseSet_transpose_bddAbove F R σ) ⟨_, e, he, rfl⟩

private theorem localized_error_eq_family [NeZero d] (F : TriadicCoeffFamily d)
    (m : ℤ) (s : ℝ) (hs : 0 < s) (a : CoeffField d) (σ : PositiveScalar)
    (hf : ∀ R, (F.coeffOn R).toCoeffField = a)
    {ν : ℝ} (hν : 0 < ν) (ha : ∀ x, symmPart (a x) = scalarMatrix ν) :
    homogenizationError (0 : Vec d) m s a σ.1 =
      HomogenizationErrorOnCube (originCube d m) s .infinity (.finite 2) F
        (isotropicComparatorMatrix σ) := by
  have hterm (n : ℕ) :
      (⨆ i : {i // i ∈ cellIndex d (m - (n : ℤ)) m},
        homogenizationAtom (cube ((3 : ℝ) ^ (m - (n : ℤ)) • fun j ↦ (i.1 j : ℝ))
          (m - (n : ℤ))) a σ.1) =
      maxDescendantNormalizedBlockResponseAtScale (originCube d m) (m - (n : ℤ)) F
        (isotropicComparatorMatrix σ) := by
    unfold Book.Ch02.maxDescendantNormalizedBlockResponseAtScale Book.Ch02.finsetSupReal
    change sSup (Set.range _) = sSup _
    congr 1
    ext r
    have hcube (k : ℤ) (i : Fin d → ℤ) :
        cube ((3 : ℝ) ^ k • fun j ↦ (i j : ℝ)) k = openCubeSet (⟨k, i⟩ : TriadicCube d) := by
      rw [cube_eq_translateSet, openCubeSet_eq_translateSet_originCube_of_triadicCube
        (⟨k, i⟩ : TriadicCube d)]
      congr 1
      funext j
      exact mul_comm ((3 : ℝ) ^ k) (i j : ℝ)
    have hblock (R : TriadicCube d) : homogenizationAtom (openCubeSet R) a σ.1 =
        normalizedBlockResponseMax R F (isotropicComparatorMatrix σ) := by
      rw [← hf R]
      exact localized_atom_eq_block F R σ hν (ae_of_all _ fun x ↦ by rw [hf]; exact ha x)
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      refine ⟨⟨m - (n : ℤ), i⟩, (mem_descendantsAtScale_originCube_iff (by omega) _).2
        ⟨rfl, hi⟩, ?_⟩
      dsimp only
      rw [hcube, hblock]
    · rintro ⟨R, hR, rfl⟩
      obtain ⟨hr, hi⟩ := (mem_descendantsAtScale_originCube_iff (by omega) R).1 hR
      have hi' : R.index ∈ cellIndex d (m - (n : ℤ)) m := hi
      refine ⟨⟨R.index, hi'⟩, ?_⟩
      dsimp only
      rw [hcube, hblock]
      have hR' : (⟨m - (n : ℤ), R.index⟩ : TriadicCube d) = R := by
        cases R
        cases hr
        rfl
      rw [hR']
  unfold homogenizationError
  simp only [zero_add, hterm]
  rw [← tsum_mul_left]
  have hw (n : ℕ) : (1 - (3 : ℝ) ^ (-2 * s)) * (3 : ℝ) ^ (-2 * s * (n : ℝ)) =
      Book.Ch02.geometricWeight s 2 n := by
    unfold Book.Ch02.geometricWeight Book.Ch02.geometricDiscount
    change (1 - Real.rpow 3 (-2 * s)) * Real.rpow 3 (-2 * s * n) =
      (1 - Real.rpow 3 (-s * 2)) * Real.rpow 3 (-s * 2 * n)
    rw [show -2 * s = -s * 2 by ring]
  simp_rw [← mul_assoc, hw]
  have hh := homogenizationErrorOnCube_infinity_two_sq_eq_tsum (originCube d m) hs F
    (isotropicComparatorMatrix σ)
  change _ = ∑' l : ℕ, Book.Ch02.geometricWeight s 2 l *
    Book.Ch02.maxDescendantNormalizedBlockResponseAtScale (originCube d m) (m - (l : ℤ)) F
      (isotropicComparatorMatrix σ) at hh
  rw [← hh, Real.sqrt_sq (homogenizationErrorOnCube_infinity_two_nonneg _ _ _ hs)]

/-- The error used in the deterministic iteration agrees with the literal
ABK flux-corrected error used by the grid construction. -/
theorem homogenizationError_eq_fluxCorrectedError [NeZero d] (M : ABKModel d)
    (z : Vec d) (j L : ℤ) (hj : j ≤ L) (s : ℝ) (hs : 0 < s)
    (ω : Cutoff.CutoffSample d) :
    homogenizationError z j s
      (fun x ↦ coeffField M.nu L ω.1 x - coarseShellAverage z j L ω.1) (sigmaBar M j) =
      fluxCorrectedError M L j s (Cutoff.translateCutoffSample z ω) := by
  let ω' := Cutoff.translateCutoffSample z ω
  let F := fluxCorrectedCoeffFamily M L j (originCube d j) ω'
  let a := fluxCorrectedField M L j (originCube d j) ω'
  have hf (R : TriadicCube d) : (F.coeffOn R).toCoeffField = a :=
    fluxCorrectedCoeffFamily_coeffOn_toCoeffField M L j _ R ω'
  have hsym (x : Vec d) : symmPart (a x) = scalarMatrix M.nu := by
    ext i k
    have hA := congrFun (congrFun (Cutoff.symmPart_coefficientCutoff M.nu L ω' x) i) k
    have hS := fluxIncrementAverage_skew M L j (originCube d j) ω' i k
    simp only [a, fluxCorrectedField_apply, symmPart, Matrix.sub_apply, scalarMatrix] at hA ⊢
    linarith only [hA, hS]
  have hcoeff : translateCoeffField z
      (fun x ↦ coeffField M.nu L ω.1 x - coarseShellAverage z j L ω.1) = a := by
    unfold coeffField
    rw [dite_eq_left ω.2]
    funext x
    change Cutoff.coefficientCutoff M.nu L ω (x + z) - _ = _
    rw [← show Cutoff.coefficientCutoff M.nu L ω' x =
      Cutoff.coefficientCutoff M.nu L ω (x + z) from congrArg (fun f : RegCoeffField d ↦ f x)
        (Cutoff.coefficientCutoff_translateCutoffSample M.nu L z ω)]
    unfold a
    rw [fluxCorrectedField_apply]
    congr 1
    ext i k
    rw [coarseShellAverage, min_eq_left hj, fluxIncrementAverage_eq_cutoffAverage,
      cube_eq_translateSet]
    change volumeAverage (translateSet z _) (fun x ↦ Cutoff.finiteShellIncrement ω.1 j L x i k) = _
    rw [Book.Ch01.volumeAverage_translateSet_eq_comp_addRight]
    congr 1
    funext x
    rw [← Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ω hj]
    simp only [Matrix.sub_apply]
    rw [Cutoff.cutoff_translateCutoffSample, Cutoff.cutoff_translateCutoffSample]
    rfl
  rw [localized_error_translate, hcoeff, fluxCorrectedError_characterization]
  exact localized_error_eq_family F j s hs a (Annealed.sigmaBar M j) hf M.nu_pos hsym

end AZCondensed.Local
