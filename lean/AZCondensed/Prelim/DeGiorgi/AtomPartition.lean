module

public import AZCondensed.Frozen.Defs.homogenizationAtom
public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
public import AZCondensed.Frozen.Defs.cube
public import Homogenization.Ambient.ScalarMatrix
public import Homogenization.Sobolev.Foundations.AxisCube
public import Mathlib.LinearAlgebra.UnitaryGroup
import AZCondensed.Model.Basic.Domains
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.Dirichlet.AtomResponse
import AZCondensed.Prelim.Necas3.AtomTransport
import Algsuperdiff.Section3.Cutoff.Ellipticity
import Algsuperdiff.Section4.Provider.ExcessDecay.OffGridStabilitySubadditivity
import Homogenization.Internal.Ch02.Representatives
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Subadditivity of the scalar homogenization atom -/

public section

open MeasureTheory hiding average
open Set Homogenization Homogenization.Book.Ch02
open Homogenization.Internal.Ch02.BookCh02
open Algsuperdiff.Section3.Observable Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Prelim

variable {d : ℕ}

private theorem partition_coeffOn (U : Domain d) (a : CoeffField d)
    (ha : IsUniformlyElliptic (U : Set (Vec d)) a) {ν : ℝ} (hν : 0 < ν)
    (hs : ∀ᵐ x ∂volumeMeasureOn (U : Set (Vec d)), symmPart (a x) = ν • (1 : Mat d)) :
    ∃ b : CoeffOn U, b.toCoeffField = a ∧ b.lam = ν := by
  let μ := volumeMeasureOn (U : Set (Vec d))
  have hm : MemLp a ⊤ μ := MemLp.of_eval fun i ↦ MemLp.of_eval (ha.1 i)
  let B := lpNorm a ⊤ μ
  let Λ := ((d : ℝ) * d * B ^ 2 + ν ^ 2) / ν
  have hΛ : ν ≤ Λ := by
    dsimp [Λ]
    rw [le_div_iff₀ hν]
    nlinarith only [sq_nonneg ((d : ℝ) * B)]
  refine ⟨⟨a, ν, Λ, hν, hΛ, ?_, ?_⟩, rfl, rfl⟩
  · intro i j
    refine (ha.1 i j).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem U.measurableSet] with x hx
    simp [restrictCoeffField, hx]
  · filter_upwards [hs, ae_le_lpNorm_exponent_top hm] with x hx hb
    exact Algsuperdiff.Section3.Cutoff.isEllipticMatrix_of_symmPart_and_entry_bound hν hx
      (fun i j ↦ (norm_le_pi_norm (a x i) j).trans ((norm_le_pi_norm (a x) i).trans hb))

/-- Equation (3.3). For either orientation of the coefficient, the atom controls the squared mean
flux discrepancy of every harmonic function. -/
theorem homogenizationAtom_flux_bound [NeZero d] (D : Domain d)
    (a : CoeffField d) (ha : IsUniformlyElliptic (D : Set (Vec d)) a)
    (ν σ : ℝ) (hν : 0 < ν) (hσ : 0 < σ)
    (hs : ∀ᵐ x ∂volumeMeasureOn (D : Set (Vec d)), symmPart (a x) = scalarMatrix ν)
    (b : CoeffField d) (hb : b = a ∨ b = fun x ↦ matTranspose (a x))
    (f : AHarmonicFunction b (D : Set (Vec d))) :
    vecNormSq (volumeAverageVec (D : Set (Vec d)) (fun x ↦
      matVecMul (b x - σ • (1 : Mat d)) (f.toH1.grad x))) ≤
      2 * σ * ν * homogenizationAtom (D : Set (Vec d)) a σ *
        volumeAverage (D : Set (Vec d)) (fun x ↦ vecNormSq (f.toH1.grad x)) := by
  obtain ⟨A, rfl, _⟩ := partition_coeffOn D a ha hν hs
  let U := (D : Set (Vec d))
  let s : PositiveScalar := ⟨σ, hσ⟩
  have hσI : isotropicComparatorMatrix s = σ • (1 : Mat d) := by
    ext i j
    simp [isotropicComparatorMatrix, s, Matrix.one_apply]
  have hbs : ∃ B : CoeffOn D, (B = A ∨ B = A.transpose) ∧ B.toCoeffField = b := by
    rcases hb with rfl | rfl
    · exact ⟨A, Or.inl rfl, rfl⟩
    · exact ⟨A.transpose, Or.inr rfl, rfl⟩
  obtain ⟨B, hBA, rfl⟩ := hbs
  let E := average D (fun x ↦ vecNormSq (f.toH1.grad x))
  let Y := averageVec D (fun x ↦ matVecMul (B x - isotropicComparatorMatrix s) (f.toH1.grad x))
  let k := 2 * σ * ν
  have hk : 0 < k := by dsimp [k]; positivity
  have hY : Y = volumeAverageVec U (fun x ↦ matVecMul (B x - σ • (1 : Mat d)) (f.toH1.grad x)) := by
    dsimp only [Y]
    rw [hσI]
    rfl
  change vecNormSq (volumeAverageVec U _) ≤ k * homogenizationAtom U _ σ * E
  rw [← hY]
  have hE : 0 ≤ E := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
  have hUfin : volume U < ⊤ := D.isBoundedDomain.isBounded.measure_lt_top
  have hUpos : 0 < (volume U).toReal := ENNReal.toReal_pos
    (D.isOpen.measure_pos volume D.nonempty).ne' hUfin.ne
  by_cases hp : 0 < E
  · obtain ⟨hMax, hbound, hratio⟩ := atom_response_variational_identity D A s hν hs
    have hr := le_csSup hbound ⟨B, hBA, f, hp, rfl⟩
    have hAtomSet : {r : ℝ | ∃ c : CoeffField d,
        (c = A.toCoeffField ∨ c = fun x ↦ matTranspose (A x)) ∧ ∃ e : Vec d, vecNormSq e = 1 ∧
        r = ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) c} =
        scalarResponseSet A s ∪ scalarResponseSet A.transpose s := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_union, scalarResponseSet,
        ← vecNorm_sq_eq_vecNormSq, pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero]
      constructor
      · rintro ⟨c, rfl | rfl, e, he, rfl⟩
        · exact Or.inl ⟨e, he, (Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ D A _ _).symm⟩
        · exact Or.inr ⟨e, he, (Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ D A.transpose _ _).symm⟩
      · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
        · exact ⟨_, Or.inl rfl, e, he, Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ D A _ _⟩
        · exact ⟨_, Or.inr rfl, e, he, Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ D A.transpose _ _⟩
    have hcompact (c : CoeffOn D) : BddAbove (scalarResponseSet c s) := by
      have hc : Continuous fun e : Vec d ↦ responseJ D c (inverseSqrtLoad s e) (sqrtLoad s e) := by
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
    have hn (c : CoeffOn D) : (scalarResponseSet c s).Nonempty := by
      let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      refine ⟨_, basisVec i, ?_, rfl⟩
      rw [← pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero,
        vecNorm_sq_eq_vecNormSq, vecNormSq_basisVec]
    have hJ : homogenizationAtom U A.toCoeffField σ =
        max (scalarResponseMax A s) (scalarResponseMax A.transpose s) := by
      unfold homogenizationAtom
      rw [hAtomSet]
      exact csSup_union (hcompact A) (hn A) (hcompact A.transpose) (hn A.transpose)
    rw [hJ, ← hMax, hratio, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
    exact (div_le_iff₀ hp).mp hr
  · have hEz : E = 0 := le_antisymm (le_of_not_gt hp) hE
    have hzero : (∫ x in U, vecNormSq (f.toH1.grad x)) = 0 :=
      (mul_eq_zero.mp hEz).resolve_left (inv_ne_zero hUpos.ne')
    have hae :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ vecNormSq_nonneg _)
        (integrableOn_vecNormSq_h1Grad f.toH1)).1 hzero
    have hz : Y = 0 := by
      ext i
      change volumeAverage U _ = 0
      unfold volumeAverage
      rw [integral_congr_ae (g := fun _ ↦ 0) ?_, integral_zero, mul_zero]
      filter_upwards [hae] with x hx
      rw [vecNormSq_eq_zero hx, matVecMul_zero, Pi.zero_apply]
    rw [hEz, mul_zero, hz]
    exact le_of_eq (by simp [vecNormSq, vecDot])

private theorem partition_open_nonempty (V : Set (Vec d))
    (hV : ∃ (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (r : ℝ),
      0 < r ∧ V = matVecMul R.1 '' axisCube x r) :
    IsOpen V ∧ V.Nonempty := by
  obtain ⟨R, x, r, hr, rfl⟩ := hV
  let e := (Matrix.UnitaryGroup.toLinearEquiv R).toContinuousLinearEquiv
  have ho : IsOpen (axisCube x r) := (isOpenBoundedConvexDomain_axisCube x r).isOpen
  refine ⟨e.toHomeomorph.isOpenMap _ ho, Nonempty.image _ ⟨fun i ↦ x i + r / 2, ?_⟩⟩
  intro i _
  exact ⟨by linarith, by linarith⟩

private theorem partition_subset_cube [NeZero d] {ι : Type*} {P : ι → Set (Vec d)}
    {z : Vec d} {m : ℤ} (hopen : ∀ i, IsOpen (P i))
    (hcover : (⋃ i, P i) =ᵐ[volume] cube z m) (i : ι) :
    P i ⊆ cube z m := by
  have hsub : P i ⊆ closure (cube z m) := by
    intro x hx
    by_contra hx'
    have hpos := ((hopen i).sdiff isClosed_closure).measure_pos volume ⟨x, hx, hx'⟩
    have hsmall : P i \ closure (cube z m) ⊆ (⋃ i, P i) \ cube z m := by
      intro y hy
      exact ⟨mem_iUnion_of_mem i hy.1, fun h ↦ hy.2 (subset_closure h)⟩
    exact hpos.ne' (measure_mono_null hsmall (ae_eq_set.1 hcover).1)
  have heq : cube z m = Metric.ball z ((3 : ℝ) ^ m / 2) := by
    ext x
    rw [mem_cube_iff_coord, Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by positivity)]
    simp only [Pi.sub_apply, Real.norm_eq_abs, div_eq_mul_inv, mul_comm, one_mul]
  have hi : interior (closure (cube z m)) = cube z m := by
    rw [heq, closure_ball _ (by positivity), interior_closedBall']
  rw [← hi]
  exact (hopen i).subset_interior_iff.mpr hsub

/-- Equation (3.5). The parent atom is bounded by the volume-weighted sum of the atoms of a
countable cube partition, hence by their supremum. -/
theorem homogenizationAtom_partition_le [NeZero d] (z : Vec d) (m : ℤ)
    (a : CoeffField d) (ha : IsUniformlyElliptic (cube z m) a)
    (ν σ : ℝ) (hν : 0 < ν) (_hσ : 0 < σ)
    (hs : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d))
    (ι : Type) [Countable ι] (P : ι → Set (Vec d))
    (hgeom : ∀ i, ∃ (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (r : ℝ),
      0 < r ∧ P i = matVecMul R.1 '' axisCube x r)
    (hdisj : Pairwise (fun i j ↦ Disjoint (P i) (P j)))
    (hcover : (⋃ i, P i) =ᵐ[volume] cube z m) :
    homogenizationAtom (cube z m) a σ ≤ ∑' i,
        (volume (P i)).toReal / (volume (cube z m)).toReal * homogenizationAtom (P i) a σ ∧
      homogenizationAtom (cube z m) a σ ≤ ⨆ i, homogenizationAtom (P i) a σ := by
  classical
  let U := cube z m
  have hU := Model.cube_isDomain z m
  have hUtop : volume U < ⊤ := hU.2.1.measure_lt_top
  have hUpos : 0 < (volume U).toReal := ENNReal.toReal_pos
    (hU.1.measure_pos volume hU.2.2).ne' hUtop.ne
  let D : Domain d :=
    ⟨U, by rw [show U = cube z m from rfl, cube_eq_axisCube]; exact isOpenBoundedConvexDomain_axisCube _ _,
      hU.2.2⟩
  obtain ⟨A, hA, hAlam⟩ := partition_coeffOn D a ha hν hs
  let b := pointwiseCoeffField D A
  have hb : b =ᵐ[volume.restrict U] a := by
    simpa only [hA] using pointwiseCoeffField_ae_eq D A
  have hEll := pointwiseCoeffField_isEllipticFieldOn D A
  have hPo (i : ι) := (partition_open_nonempty (P i) (hgeom i)).1
  have hPm (i : ι) := (hPo i).measurableSet
  have hsub := partition_subset_cube hPo hcover
  have hPtop (i : ι) := (measure_mono (hsub i)).trans_lt hUtop
  have hPpos (i : ι) : 0 < (volume (P i)).toReal := ENNReal.toReal_pos
    ((hPo i).measure_pos volume (partition_open_nonempty (P i) (hgeom i)).2).ne' (hPtop i).ne
  have hPa (i : ι) : b =ᵐ[volume.restrict (P i)] a :=
    ae_restrict_of_ae_restrict_of_subset (hsub i) hb
  have hEq (i : ι) : homogenizationAtom (P i) b σ = homogenizationAtom (P i) a σ :=
    Necas.homogenizationAtom_congr_ae (hPa i) σ
  have hEllP (i : ι) : IsEllipticFieldOn A.lam A.Lam (P i) b := by
    refine ⟨?_, fun x hx ↦ hEll.2 x (hsub i hx)⟩
    have h := (pointwiseCoeffField_measurable D A).indicator (hPm i)
    have he : (fun x j k ↦ if x ∈ P i then b x j k else 0) = (P i).indicator b := by
      funext x j k
      by_cases hx : x ∈ P i <;> simp [hx, Set.indicator]
    rw [he]
    exact h
  let C := A.lam⁻¹ * (A.Lam ^ 2 * (Real.sqrt σ)⁻¹ ^ 2 + (Real.sqrt σ) ^ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity [A.lam_pos]
  have hload (i : ι) (c : CoeffField d) (hc : IsEllipticFieldOn A.lam A.Lam (P i) c)
      (e : Vec d) (he : vecNormSq e = 1) :
      ResponseJ (P i) ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) c ≤ C := by
    let : IsFiniteMeasure (volumeMeasureOn (P i)) := isFiniteMeasure_restrict.2 (hPtop i).ne
    simpa only [C, vecNormSq_smul, he, mul_one] using
      responseJ_le_plainUpperBound_of_isEllipticFieldOn hc (hPpos i).ne'
        ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e)
  have hB (i : ι) : C ∈ upperBounds {r : ℝ | ∃ c : CoeffField d,
      (c = b ∨ c = fun x ↦ matTranspose (b x)) ∧ ∃ e : Vec d, vecNormSq e = 1 ∧
      r = ResponseJ (P i) ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) c} := by
    rintro r ⟨c, rfl | rfl, e, he, rfl⟩
    · exact hload i _ (hEllP i) e he
    · exact hload i _ (isEllipticFieldOn_adjointCoeffField (hEllP i)) e he
  have hle (i : ι) : homogenizationAtom (P i) b σ ≤ C := Real.sSup_le (hB i) hC
  have hnonneg (i : ι) : 0 ≤ homogenizationAtom (P i) b σ := by
    apply Real.sSup_nonneg
    rintro r ⟨c, _, e, _, rfl⟩
    exact responseJ_nonneg _ _ _ _
  have htotal : ∑' i, volume (P i) = volume U :=
    (measure_iUnion hdisj hPm).symm.trans (measure_congr hcover)
  have hw : Summable (fun i ↦ (volume (P i)).toReal) :=
    ENNReal.summable_toReal (htotal ▸ hUtop.ne)
  let M (i : ι) := homogenizationAtom (P i) b σ
  have hsum : Summable (fun i ↦ (volume (P i)).toReal * M i) :=
    (hw.mul_right C).of_nonneg_of_le (fun i ↦ mul_nonneg ENNReal.toReal_nonneg (hnonneg i))
      (fun i ↦ mul_le_mul_of_nonneg_left (hle i) ENNReal.toReal_nonneg)
  have hcover' : volume (U \ ⋃ i, P i) = 0 := (ae_eq_set.1 hcover).2
  have hpar (c : CoeffField d) (hc : IsEllipticFieldOn A.lam A.Lam U c)
      (heq : c = b ∨ c = fun x ↦ matTranspose (b x)) (e : Vec d) (he : vecNormSq e = 1) :
      ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) c ≤
        (volume U).toReal⁻¹ * ∑' i, (volume (P i)).toReal * M i :=
    responseJ_le_tsum_of_countable_cover hU.1 hUtop hUpos.ne' hc P hPo hPm hsub hdisj
      hPtop (fun i ↦ (hPpos i).ne') hcover' M
      (fun i ↦ le_csSup ⟨C, hB i⟩ ⟨c, heq, e, he, rfl⟩) hsum
  have hh : homogenizationAtom U b σ ≤ (volume U).toReal⁻¹ *
      ∑' i, (volume (P i)).toReal * M i := by
    apply Real.sSup_le ?_ (mul_nonneg (by positivity)
      (tsum_nonneg fun i ↦ mul_nonneg ENNReal.toReal_nonneg (hnonneg i)))
    rintro r ⟨c, rfl | rfl, e, he, rfl⟩
    · exact hpar _ hEll (Or.inl rfl) e he
    · exact hpar _ (isEllipticFieldOn_adjointCoeffField hEll) (Or.inr rfl) e he
  rw [← Necas.homogenizationAtom_congr_ae hb σ]
  have hfirst : homogenizationAtom U b σ ≤
      ∑' i, (volume (P i)).toReal / (volume U).toReal * M i := by
    refine hh.trans_eq ?_
    rw [← hsum.tsum_mul_left]
    exact tsum_congr fun i ↦ by rw [div_eq_mul_inv]; ring
  refine ⟨by simpa only [M, hEq] using hfirst, ?_⟩
  have hmax (i : ι) : M i ≤ ⨆ i, M i :=
    le_ciSup (show BddAbove (range M) from ⟨C, by rintro _ ⟨i, rfl⟩; exact hle i⟩) i
  have hmono := hsum.tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_left (hmax i)
    ENNReal.toReal_nonneg) (hw.mul_right (⨆ i, M i))
  have hv : ∑' i, (volume (P i)).toReal = (volume U).toReal := by
    rw [← ENNReal.tsum_toReal_eq (fun i ↦ (hPtop i).ne), htotal]
  rw [tsum_mul_right, hv] at hmono
  have h := hh.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  rw [← mul_assoc, inv_mul_cancel₀ hUpos.ne', one_mul] at h
  simpa only [M, hEq] using h

end AZCondensed.Prelim
