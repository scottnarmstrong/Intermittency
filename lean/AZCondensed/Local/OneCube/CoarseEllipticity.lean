module

public import AZCondensed.Frozen.Defs.homogenizationError
public import Homogenization.Book.Ch02.MultiscaleEllipticity
import AZCondensed.Prelim.Dirichlet.AtomResponse
import AZCondensed.Prelim.Dirichlet.CoarseEllipticity
import Algsuperdiff.Section4.Provider.ExcessDecay.CaccioppoliInteriorPrefactor
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Algsuperdiff.Section3.Cutoff.Ellipticity
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdasUpper
import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingResponse
import Homogenization.Internal.Ch02.Adapters

/-! # The coarse ellipticity constants at the Caccioppoli indices

The ABK constants are evaluated in a family agreeing with the given coefficient
on the root cube. The response identity identifies the two multiscale errors.

Adapted from `AnomalousScaling/Prelim/Defs/CoeffFamily.lean` and
`AnomalousScaling/Prelim/Defs/Response.lean` (the essential bound and the response congruence).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3.Observable Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Pointwise

namespace AZCondensed.Local.OneCube

variable {d : ℕ}

private theorem response_ae {U : Set (Vec d)} {a b : CoeffField d}
    (h : a =ᵐ[volume.restrict U] b) (p q : Vec d) : ResponseJ U p q a = ResponseJ U p q b := by
  have hem (a b : CoeffField d) (h : a =ᵐ[volume.restrict U] b) :
      responseJValueSet U p q a ⊆ responseJValueSet U p q b := by
    rintro r ⟨u, rfl⟩
    refine ⟨⟨u.toH1, u.isHarmonic.of_ae_eq_coeff h⟩, ?_⟩
    unfold volumeAverage
    refine congrArg _ (integral_congr_ae (h.mono fun x hx ↦ ?_))
    simp only [scalarResponseIntegrand, hx]
  exact congrArg sSup (Set.Subset.antisymm (hem a b h) (hem b a h.symm))

private theorem atom_ae {U : Set (Vec d)} {a b : CoeffField d}
    (h : a =ᵐ[volume.restrict U] b) (σ : ℝ) :
    homogenizationAtom U a σ = homogenizationAtom U b σ := by
  have ht : (fun x ↦ matTranspose (a x)) =ᵐ[volume.restrict U]
      (fun x ↦ matTranspose (b x)) := h.mono (fun x hx ↦ congrArg matTranspose hx)
  unfold homogenizationAtom
  congr 1
  ext r
  constructor <;> rintro ⟨c, rfl | rfl, e, he, rfl⟩
  · exact ⟨_, Or.inl rfl, e, he, response_ae h _ _⟩
  · exact ⟨_, Or.inr rfl, e, he, response_ae ht _ _⟩
  · exact ⟨_, Or.inl rfl, e, he, response_ae h.symm _ _⟩
  · exact ⟨_, Or.inr rfl, e, he, response_ae ht.symm _ _⟩

private theorem atom_eq_block [NeZero d] (F : TriadicCoeffFamily d) (R : TriadicCube d)
    (ν σ : ℝ) (hν : 0 < ν) (hσ : 0 < σ)
    (hs : ∀ᵐ x ∂volume.restrict (openCubeSet R),
      symmPart ((F.coeffOn R).toCoeffField x) = scalarMatrix ν) :
    homogenizationAtom (openCubeSet R) (F.coeffOn R).toCoeffField σ =
      normalizedBlockResponseMax R F (scalarMatrix σ) := by
  let a := F.coeffOn R
  let s : PositiveScalar := ⟨σ, hσ⟩
  have hs' : scalarMatrix (d := d) σ = isotropicComparatorMatrix s := by
    ext i j
    simp [scalarMatrix, isotropicComparatorMatrix, s, Matrix.one_apply]
  have h := (AZCondensed.Prelim.atom_response_variational_identity (cubeDomain R) a s hν hs).1
  change normalizedBlockResponseMax R F (isotropicComparatorMatrix s) =
    max (scalarResponseMax a s) (scalarResponseMax a.transpose s) at h
  rw [hs', h]
  have hset : {r | ∃ b : CoeffField d, (b = a.toCoeffField ∨
      b = fun x ↦ matTranspose (a.toCoeffField x)) ∧ ∃ e : Vec d,
      vecNormSq e = 1 ∧ r = ResponseJ (openCubeSet R)
        ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) b} =
      scalarResponseSet a s ∪ scalarResponseSet a.transpose s := by
    have he (e : Vec d) : vecNormSq e = 1 ↔ vecNorm e = 1 := by
      rw [← vecNorm_sq_eq_vecNormSq]
      exact pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero
    ext r
    simp only [Set.mem_ofPred_eq, scalarResponseSet, Set.mem_union, ← he,
      Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ]
    constructor
    · rintro ⟨b, rfl | rfl, e, hunit, hr⟩
      · exact Or.inl ⟨e, hunit, hr⟩
      · exact Or.inr ⟨e, hunit, hr⟩
    · rintro (⟨e, he', hval⟩ | ⟨e, he', hval⟩)
      · exact ⟨_, Or.inl rfl, e, he', hval⟩
      · exact ⟨_, Or.inr rfl, e, he', hval⟩
  change sSup _ = _
  rw [hset, csSup_union (scalarResponseSet_bddAbove F R s) ?_
    (scalarResponseSet_transpose_bddAbove F R s) ?_]
  · rfl
  all_goals
    let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    let e : Vec d := Pi.single i 1
    have hu : vecNorm e = 1 := by
      apply (pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero).1
      rw [vecNorm_sq_eq_vecNormSq]
      simp [e, vecNormSq, vecDot, Pi.single_apply]
    exact ⟨_, e, hu, rfl⟩

/-- Equation (3.38). The ABK coarse ellipticity constants at `(1/8,1)` on the unit cube are bounded
by the square of one plus the coefficient error at `(1/16,∞,2)`. -/
theorem exists_unitCube_coarseEllipticity_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoeffField d) (ν σ : ℝ), 0 < ν → 0 < σ →
      (∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube 0 0))) →
      (∀ᵐ x ∂volume.restrict (cube 0 0), symmPart (a x) = ν • (1 : Mat d)) →
      ∃ F : TriadicCoeffFamily d,
        (F.coeffOn (originCube d 0)).toCoeffField =ᵐ[volume.restrict (cube 0 0)] a ∧
        max (σ⁻¹ * LambdaSq (originCube d 0) (1 / 8) (.finite 1) F)
          (σ * (lambdaSq (originCube d 0) (1 / 8) (.finite 1) F)⁻¹) ≤
          C * (1 + homogenizationError 0 0 (1 / 16) a σ) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := AZCondensed.Prelim.coarseEllipticity_le_homogenizationError d
  refine ⟨C, hC, ?_⟩
  intro a ν σ hν hσ hmem hs
  let Q := originCube d 0
  have hQ : cube (0 : Vec d) 0 = openCubeSet Q :=
    zero_vadd (Vec d) (openCubeSet Q)
  rw [hQ] at hmem hs
  have hbd (i j : Fin d) : ∃ B : ℝ, ∀ᵐ x ∂volume.restrict (openCubeSet Q),
      |a x i j| ≤ B := by
    let N := eLpNormEssSup (fun x ↦ a x i j) (volume.restrict (openCubeSet Q))
    have hN : N ≠ ∞ := by
      dsimp only [N]
      rw [← eLpNorm_exponent_top (hmem i j).aestronglyMeasurable]
      exact (hmem i j).eLpNorm_ne_top
    refine ⟨N.toReal, ?_⟩
    filter_upwards [enorm_ae_le_eLpNormEssSup (fun x ↦ a x i j)
      (volume.restrict (openCubeSet Q))] with x hx
    simpa using ENNReal.toReal_mono hN hx
  choose B hB using hbd
  let K := ∑ i, ∑ j, |B i j|
  let L := ((d : ℝ) * (d : ℝ) * K ^ 2 + ν ^ 2) / ν
  have hL : ν ≤ L := by
    apply (le_div_iff₀ hν).2
    nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
      (Nat.cast_nonneg (α := ℝ) d)) (sq_nonneg K)]
  let c : CoeffOn (cubeDomain Q) :=
    { toCoeffField := a
      lam := ν
      Lam := L
      lam_pos := hν
      lam_le_Lam := hL
      aeStronglyMeasurable := fun i j ↦ (hmem i j).aestronglyMeasurable.congr (by
        filter_upwards [ae_restrict_mem (measurableSet_openCubeSet Q)] with x hx
        simp [restrictCoeffField, cubeDomain_coe, hx])
      aeElliptic := by
        filter_upwards [hs, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hB i j] with x hx hxb
        apply Algsuperdiff.Section3.Cutoff.isEllipticMatrix_of_symmPart_and_entry_bound hν hx
        intro i j
        exact ((hxb i j).trans (le_abs_self _)).trans
          ((Finset.single_le_sum (fun k _ ↦ abs_nonneg (B i k)) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ abs_nonneg (B k l))
              (Finset.mem_univ i))) }
  let F := Homogenization.Book.Ch03.ABK26.rootPointwiseCoeffFamily Q c
  have hF : (F.coeffOn Q).toCoeffField =ᵐ[volume.restrict (openCubeSet Q)] a :=
    Homogenization.Book.Ch03.ABK26.rootPointwiseCoeffFamily_root_aeeq Q c
  refine ⟨F, hQ.symm ▸ hF, ?_⟩
  have hmax (j : ℕ) :
      Book.Ch02.maxDescendantNormalizedBlockResponseAtScale Q (0 - (j : ℤ)) F (scalarMatrix σ) =
        ⨆ i : {i // i ∈ cellIndex d (0 - (j : ℤ)) 0},
          homogenizationAtom (cube ((3 : ℝ) ^ (0 - (j : ℤ)) • fun k ↦ (i.1 k : ℝ))
            (0 - (j : ℤ))) a σ := by
    let l : ℤ := 0 - (j : ℤ)
    have hl : l ≤ 0 := by dsimp [l]; omega
    have hR (R : TriadicCube d) (hmem : R ∈ descendantsAtScale Q l) :
        normalizedBlockResponseMax R F (scalarMatrix σ) =
          homogenizationAtom (cube ((3 : ℝ) ^ l • fun k ↦ (R.index k : ℝ)) l) a σ := by
      have hR := (mem_descendantsAtScale_originCube_iff hl R).1 hmem
      have hsub := openCubeSet_subset_of_mem_descendantsAtScale (Q := Q) hl hmem
      have hA : (F.coeffOn R).toCoeffField =ᵐ[volume.restrict (openCubeSet R)] a :=
        (F.restrictsTo_of_subset hsub).trans
        (ae_restrict_of_ae_restrict_of_subset hsub hF)
      have hsym : ∀ᵐ x ∂volume.restrict (openCubeSet R),
          symmPart ((F.coeffOn R).toCoeffField x) = scalarMatrix ν := by
        filter_upwards [hA, ae_restrict_of_ae_restrict_of_subset hsub hs] with x hx hax
        rw [hx, hax]
      rw [← atom_eq_block F R ν σ hν hσ hsym, atom_ae hA]
      congr 1
      rw [openCubeSet_eq_translateSet_originCube_of_triadicCube, hR.1, cube]
      have hshift : triadicCubeShift R = (3 : ℝ) ^ l • fun k ↦ (R.index k : ℝ) := by
        ext k
        simp [triadicCubeShift, cubeScaleFactor, hR.1, mul_comm]
      rw [hshift]
      ext x
      simp [translateSet, Set.mem_vadd_set, add_comm, eq_comm]
    unfold Book.Ch02.maxDescendantNormalizedBlockResponseAtScale finsetSupReal iSup
    congr 1
    ext r
    constructor
    · rintro ⟨R, hmem, rfl⟩
      exact ⟨⟨R.index, (mem_descendantsAtScale_originCube_iff hl R).1 hmem |>.2⟩, (hR R hmem).symm⟩
    · rintro ⟨i, rfl⟩
      have hm : (⟨l, i.1⟩ : TriadicCube d) ∈ descendantsAtScale Q l :=
        (mem_descendantsAtScale_originCube_iff hl _).2 ⟨rfl, i.2⟩
      exact ⟨_, hm, hR _ hm⟩
  have he : HomogenizationErrorOnCube Q (1 / 16) .infinity (.finite 2) F (scalarMatrix σ) =
      homogenizationError 0 0 (1 / 16) a σ := by
    have hnon := Algsuperdiff.Section3.Provider.ErrorComparison.homogenizationErrorOnCube_infinity_two_nonneg
      Q F (scalarMatrix σ) (by norm_num : (0 : ℝ) < 1 / 16)
    rw [← Real.sqrt_sq hnon, homogenizationErrorOnCube_infinity_two_sq_eq_tsum Q (by norm_num)]
    unfold homogenizationError
    congr 1
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [show Q.scale = 0 from rfl, hmax]
    simp only [Book.Ch02.geometricWeight, Book.Ch02.geometricDiscount, zero_add]
    norm_num
    ring
  have h₁ := LambdaSq_finite_one_le_finite_two_half Q F (by norm_num : (0 : ℝ) < 1 / 8)
  have h₂ := lambdaSq_finite_one_inv_le_finite_two_half Q F (by norm_num : (0 : ℝ) < 1 / 8)
  norm_num at h₁ h₂
  have hb := hbound Q F (1 / 16) σ (by norm_num) hσ
  rw [he] at hb
  exact (max_le_max (mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hσ.le))
    (mul_le_mul_of_nonneg_left h₂ hσ.le)).trans hb

end AZCondensed.Local.OneCube
