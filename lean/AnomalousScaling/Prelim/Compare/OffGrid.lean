module

public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section4.Provider.ExcessDecay.OffGridStabilityArith
import AnomalousScaling.Prelim.Pullback.Solution
import Algsuperdiff.Section4.Provider.ExcessDecay.OffGridComposeAssembly
import Homogenization.CoarseGraining.Translation
import Homogenization.Internal.Ch02.Adapters

/-!
# The error on a cube off the triadic grid

If `y + w + □_k ⊆ y + □_n`, then `ℰ_t` of the smaller cube is controlled by `ℰ_u` of the larger
one for `u < t`. This is ABK26's off-grid stability, used for the cubes meeting a face in
`l.pre.compare`(b).
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch02
open Algsuperdiff.Section4.Provider.ExcessDecay

namespace AnomalousScaling

variable {d : ℕ}

theorem compare_rotCube_one (x : Vec d) (k : ℤ) : rotCube (1 : Mat d) x k = cube x k :=
  (Set.image_congr fun y _ ↦ Matrix.one_mulVec y).trans (Set.image_id _)

theorem compare_isUniformlyElliptic_mono {U V : Set (Vec d)} {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (h : V ⊆ U) : IsUniformlyElliptic V a := by
  obtain ⟨hmem, lam, hlam, hco⟩ := ha
  exact ⟨fun i j ↦ (hmem i j).mono_measure (Measure.restrict_mono h le_rfl), lam, hlam,
    ae_restrict_of_ae_restrict_of_subset h hco⟩

/-- The triadic family with one representative on every cube. -/
private def compare_family (b : CoeffField d) {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam)
    (hb : Measurable fun x i j ↦ b x i j) (hell : ∀ x, IsEllipticMatrix lam Lam (b x)) :
    TriadicCoeffFamily d where
  coeffOn Q :=
    { toCoeffField := b
      lam := lam
      Lam := Lam
      lam_pos := hlam
      lam_le_Lam := hle
      aeStronglyMeasurable := fun i j ↦ by
        classical
        have h : Measurable fun x ↦ if x ∈ openCubeSet Q then b x i j else 0 :=
          Measurable.ite (measurableSet_openCubeSet Q)
            (measurable_pi_iff.1 (measurable_pi_iff.1 hb i) j) measurable_const
        have heq : (fun x ↦ restrictCoeffField (openCubeSet Q) b x i j) =
            fun x ↦ if x ∈ openCubeSet Q then b x i j else 0 := funext fun x ↦ by
          by_cases hx : x ∈ openCubeSet Q <;> simp [restrictCoeffField, hx]
        exact (heq ▸ h).aestronglyMeasurable
      aeElliptic := Filter.Eventually.of_forall hell }
  restrictsTo_of_subset _ := Filter.EventuallyEq.rfl

/-- A uniformly elliptic field on `y + □_n` has, after translation, a representative which is
elliptic at every point. -/
private theorem compare_exists_representative {y : Vec d} {n : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube y n) a) :
    ∃ (b : CoeffField d) (lam Lam : ℝ), 0 < lam ∧ lam ≤ Lam ∧
      (Measurable fun x i j ↦ b x i j) ∧ (∀ x, IsEllipticMatrix lam Lam (b x)) ∧
      b =ᵐ[volume.restrict (openCubeSet (originCube d n))] rigidPull 1 y a := by
  classical
  have ha' : IsUniformlyElliptic (rotCube 1 y n) a := by rwa [compare_rotCube_one]
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull (one_mem _) ha'
  set c := F.coeffOn (originCube d n) with hc
  set b := Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField
    (cubeDomain (originCube d n)) c with hb
  refine ⟨b, c.lam, c.Lam, c.lam_pos, c.lam_le_Lam,
    Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_measurable _ c, fun x ↦ ?_,
    (Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_ae_eq _ c).trans hF⟩
  by_cases hx : x ∈ (Homogenization.Internal.Ch02.BookCh02.goodSetData
      (cubeDomain (originCube d n)) c).set
  · simpa [hb, Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField, hx] using
      (Homogenization.Internal.Ch02.BookCh02.goodSetData
        (cubeDomain (originCube d n)) c).elliptic x hx
  · simpa [hb, Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField, hx] using
      Homogenization.Internal.Ch02.BookCh02.isEllipticMatrix_smul_one
        (d := d) c.lam_pos c.lam_le_Lam

/-- The families of a cube `y + □_n` and of a cube `y + w + □_k` inside it, off the triadic grid,
with one representative `b` of the field: `A` is the family of the translate by `y`, which is `b` on
every cube, and `G` the one of the translate by `y + w`, which is `b(· + w)` on every cube. -/
theorem compare_exists_offGrid_families {y w : Vec d} {k n : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube y n) a) (hsub : cube (y + w) k ⊆ cube y n) :
    ∃ (b : CoeffField d) (lam Lam : ℝ) (A G : TriadicCoeffFamily d),
      (∀ S, (A.coeffOn S).toCoeffField = b) ∧
      (∀ S, (G.coeffOn S).toCoeffField = translateCoeffField w b) ∧
      IsFamilyOn A n (rigidPull 1 y a) ∧ IsFamilyOn G k (rigidPull 1 (y + w) a) ∧
      IsEllipticFieldOn lam Lam (translateSet w (cubeSet (originCube d k))) b ∧
      translateSet w (cubeSet (originCube d k)) ⊆ cubeSet (originCube d n) := by
  obtain ⟨b, lam, Lam, hlam, hle, hb, hell, hae⟩ := compare_exists_representative ha
  have hbw : Measurable fun x i j ↦ translateCoeffField w b x i j :=
    hb.comp (measurable_id.add_const w)
  -- the open and half-open containments
  have h3k : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  have hin : ∀ x ∈ openCubeSet (originCube d k), x + w ∈ openCubeSet (originCube d n) := by
    intro x hx
    have h : y + w + x ∈ cube y n := hsub ⟨x, hx, rfl⟩
    obtain ⟨z, hz, h'⟩ := h
    have : z = x + w := by
      change y + z = y + w + x at h'
      rw [add_assoc, add_comm w] at h'
      exact add_left_cancel h'
    exact this ▸ hz
  have hw : ∀ i, -((3 : ℝ) ^ n / 2) ≤ w i - (3 : ℝ) ^ k / 2 ∧
      w i + (3 : ℝ) ^ k / 2 ≤ (3 : ℝ) ^ n / 2 := by
    intro i
    have hmem : ∀ r : ℝ, |r| < (3 : ℝ) ^ k / 2 →
        -((3 : ℝ) ^ n / 2) < r + w i ∧ r + w i < (3 : ℝ) ^ n / 2 := by
      intro r hr
      have hx : (Pi.single i r : Vec d) ∈ openCubeSet (originCube d k) := by
        rw [mem_openCubeSet_originCube_iff]
        intro j
        rcases eq_or_ne j i with rfl | hj
        · rw [Pi.single_eq_same]
          exact ⟨by linarith [(abs_lt.1 hr).1], by linarith [(abs_lt.1 hr).2]⟩
        · rw [Pi.single_eq_of_ne hj]
          constructor <;> linarith
      have h := (mem_openCubeSet_originCube_iff.1 (hin _ hx)) i
      rw [Pi.add_apply, Pi.single_eq_same] at h
      constructor <;> linarith [h.1, h.2]
    constructor
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have h := hmem (-((3 : ℝ) ^ k / 2) + min ε ((3 : ℝ) ^ k) / 2) (by
        rw [abs_lt]
        have h1 := lt_min hε h3k
        have h2 := min_le_right ε ((3 : ℝ) ^ k)
        constructor <;> linarith)
      linarith [h.1, min_le_left ε ((3 : ℝ) ^ k)]
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have h := hmem ((3 : ℝ) ^ k / 2 - min ε ((3 : ℝ) ^ k) / 2) (by
        rw [abs_lt]
        have h1 := lt_min hε h3k
        have h2 := min_le_right ε ((3 : ℝ) ^ k)
        constructor <;> linarith)
      linarith [h.2, min_le_left ε ((3 : ℝ) ^ k)]
  have hcontain : translateSet w (cubeSet (originCube d k)) ⊆ cubeSet (originCube d n) := by
    intro x hx
    rw [mem_translateSet_iff_sub_mem, mem_cubeSet_originCube_iff] at hx
    rw [mem_cubeSet_originCube_iff]
    intro i
    have h := hx i
    rw [Pi.sub_apply] at h
    constructor <;> linarith [h.1, h.2, (hw i).1, (hw i).2]
  have hEll : IsEllipticFieldOn lam Lam (translateSet w (cubeSet (originCube d k))) b := by
    classical
    refine ⟨?_, fun x _ ↦ hell x⟩
    refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
    refine Measurable.ite ?_ (measurable_pi_iff.1 (measurable_pi_iff.1 hb i) j) measurable_const
    have h : translateSet w (cubeSet (originCube d k)) =
        (fun x ↦ x - w) ⁻¹' cubeSet (originCube d k) :=
      Set.ext fun x ↦ mem_translateSet_iff_sub_mem
    rw [h]
    exact (measurable_id.sub_const w) (measurableSet_cubeSet _)
  refine ⟨b, lam, Lam, compare_family b hlam hle hb hell,
    compare_family (translateCoeffField w b) hlam hle hbw (fun x ↦ hell _), fun _ ↦ rfl,
    fun _ ↦ rfl, hae, ?_, hEll, hcontain⟩
  have hmp := (measurePreserving_add_right volume w).restrict_preimage
    (measurableSet_openCubeSet (originCube d n))
  have h := ae_restrict_of_ae_restrict_of_subset
    (show openCubeSet (originCube d k) ⊆ (fun x ↦ x + w) ⁻¹' openCubeSet (originCube d n)
      from hin) (hmp.quasiMeasurePreserving.ae hae)
  filter_upwards [h] with x hx
  refine (show translateCoeffField w b x = b (x + w) from rfl).trans (hx.trans ?_)
  unfold rigidPull
  rw [add_assoc, add_comm w]

/-- **Off-grid stability of `ℰ`**: if `y + w + □_k ⊆ y + □_n` and `0 < u < t ≤ 1/2`, then
`ℰ_t(y+w+□_k) ≤ C(d,t,u)^{1/2} 3^{u(n-k)} ℰ_u(y+□_n)`. -/
theorem compare_homogErrorS_offGrid [NeZero d] {y w : Vec d} {k n : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube y n) a) {σ : ℝ} (hσ : 0 < σ) {t u : ℝ} (hu : 0 < u)
    (hut : u < t) (ht : t ≤ 1 / 2) (hkn : k ≤ n) (hsub : cube (y + w) k ⊆ cube y n) :
    homogErrorS t 1 (y + w) k a σ ≤
      Real.sqrt (offGridStabilityConst d t u) *
        ((3 : ℝ) ^ (u * ((n : ℝ) - k)) * homogErrorS u 1 y n a σ) := by
  obtain ⟨b, lam, Lam, A, G, hA, hG, hae, hGfam, hEll, hcontain⟩ :=
    compare_exists_offGrid_families ha hsub
  have hmain := offGridErrorFunctional_le (w := w) (P := originCube d k) (K := originCube d n)
    A (σ • (1 : Mat d)) hu hut ht hA hEll hcontain
  -- the large cube
  have hbig : homogErrorS u 1 y n a σ =
      HomogenizationErrorOnCube (originCube d n) u .infinity (.finite 2) A (σ • (1 : Mat d)) :=
    homogError_eq (F := A) hae u _ _ σ
  -- the small cube
  have hsmall : offGridErrorFunctional w (originCube d k) t b (σ • (1 : Mat d)) =
      homogErrorS t 1 (y + w) k a σ := by
    have hmax : ∀ R : TriadicCube d, offGridBlockResponseMax w R b (σ • (1 : Mat d)) =
        Ch02.normalizedBlockResponseMax R G (σ • (1 : Mat d)) := by
      intro R
      have h : ∀ P Q : BlockVec d, setDoubledResponseJ (offGridCube w R) b P Q =
          doubledResponseJ (cubeDomain R) (G.coeffOn R) P Q := fun P Q ↦ by
        rw [← setDoubledResponseJ_openCubeSet R G (translateCoeffField w b) (hG R)]
        unfold setDoubledResponseJ offGridCube
        rw [ResponseJ_translateSet_eq_translateCoeffField,
          ResponseJ_translateSet_eq_translateCoeffField]
        rfl
      unfold offGridBlockResponseMax offGridBlockResponseValueSet Ch02.normalizedBlockResponseMax
        Ch02.normalizedBlockResponseValueSet
      simp only [h]
    have hshell : ∀ j : ℤ, offGridShellMax w (originCube d k) j b (σ • (1 : Mat d)) =
        Ch02.maxDescendantNormalizedBlockResponseAtScale (originCube d k) j G (σ • (1 : Mat d)) :=
      fun j ↦ by
        unfold offGridShellMax Ch02.maxDescendantNormalizedBlockResponseAtScale
        simp only [hmax]
    have ha' : IsUniformlyElliptic (rotCube 1 (y + w) k) a := by
      rw [compare_rotCube_one]
      exact compare_isUniformlyElliptic_mono ha hsub
    have h := hasSum_homogErrorS_sq (one_mem _) ha' (hu.trans hut) hσ
    have hterm : ∀ l : ℕ, Ch02.geometricWeight t 2 l *
          offGridShellMax w (originCube d k) ((originCube d k).scale - (l : ℤ)) b
            (σ • (1 : Mat d)) =
        (1 - (3 : ℝ) ^ (-(2 * t))) * (3 : ℝ) ^ (-(2 * t) * l) *
          sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes 1 (y + w) k (k - l)) := fun l ↦ by
      rw [hshell, sSup_coarseJ_triadicSubcubes (one_mem _) hGfam (by lia) hσ]
      unfold Ch02.geometricWeight Ch02.geometricDiscount
      change (1 - (3 : ℝ) ^ (-t * 2)) * (3 : ℝ) ^ (-t * 2 * (l : ℝ)) * _ = _
      rw [show -t * 2 = -(2 * t) by ring]
      rfl
    unfold offGridErrorFunctional
    rw [tsum_congr hterm, h.tsum_eq,
      Real.sqrt_sq (homogErrorS_nonneg (hu.trans hut) _ _ _ _ _)]
  rw [hsmall, ← hbig] at hmain
  have hexp : ((((originCube d n).scale - (originCube d k).scale).toNat : ℕ) : ℝ) =
      (n : ℝ) - k := by
    change (((n - k).toNat : ℕ) : ℝ) = (n : ℝ) - k
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (sub_nonneg.2 hkn), Int.cast_sub]
  rwa [hexp] at hmain

end AnomalousScaling
