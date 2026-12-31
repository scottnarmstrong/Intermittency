module

public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Measurable
import Algsuperdiff.Section3.Provider.BadEvents.LiteralMeasurabilityEngine
import Homogenization.Book.Ch02.Theorems.DeterministicIdentities
import Homogenization.CoarseGraining.CoarseBounds.AeBridge

/-!
# Measurability of `𝔍` and `ℰ_s` for jointly measurable fields

The measurability convention of AZ `sections/05-preliminaries.tex:29` for fields which need not
be continuous in space (the modified fields of the graded patch). If `(x, ω) ↦ a_ω(x)` is jointly
measurable and every `a_ω` is uniformly elliptic on bounded sets, then `ω ↦ 𝔍(Q; a_ω, σ)` and
`ω ↦ ℰ_s(x + □_l; a_ω, σ)` are measurable. The response is the coarse-grained energy `μ`, which
is measurable along a measurable source of coefficient fields (ABK's engine over
CoarseGraining).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02

namespace AnomalousScaling.LocalStability

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private theorem modified_subset_originCube {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    ∃ j : ℤ, U ⊆ openCubeSet (originCube d j) := by
  obtain ⟨R, hR⟩ := hU.subset_ball (0 : Vec d)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * R) (by norm_num : (1 : ℝ) < 3)
  refine ⟨n, fun y hy ↦ mem_openCubeSet_originCube_iff.2 fun i ↦ ?_⟩
  have h : |y i| < R := (norm_le_pi_norm y i).trans_lt (by simpa using hR hy)
  rw [zpow_natCast]
  have h2 := abs_lt.1 h
  constructor <;> linarith only [h2.1, h2.2, hn]

/-- The response of an origin cube is measurable, and continuous along a line of slopes. -/
private theorem modified_responseJ_origin [NeZero d] {B : Ω → CoeffField d}
    (hm : ∀ i j, Measurable fun p : Vec d × Ω ↦ B p.2 p.1 i j)
    (hB : ∀ ω (U : Set (Vec d)), Bornology.IsBounded U → IsUniformlyElliptic U (B ω))
    (k : ℤ) (α β : ℝ) :
    (∀ e : Vec d,
        Measurable fun ω ↦ ResponseJ (openCubeSet (originCube d k)) (α • e) (β • e) (B ω)) ∧
      ∀ ω, Continuous fun e : Vec d ↦
        ResponseJ (openCubeSet (originCube d k)) (α • e) (β • e) (B ω) := by
  set Q := originCube d k
  have hx : ∀ ω i j, Measurable fun x ↦ B ω x i j := fun ω i j ↦
    (hm i j).comp (measurable_id.prodMk measurable_const)
  have hω : ∀ x i j, Measurable fun ω ↦ B ω x i j := fun x i j ↦
    (hm i j).comp (measurable_const.prodMk measurable_id)
  have hloc : ∀ ω i j, LocallyIntegrable (fun x ↦ B ω x i j) volume := fun ω i j ↦
    locallyIntegrable_iff.2 fun K hK ↦ by
      have : IsFiniteMeasure (volume.restrict K) :=
        isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
      exact ((hB ω K hK.isBounded).1 i j).integrable le_top
  let X : Ω → RegCoeffField d := fun ω ↦ ⟨B ω, hx ω, hloc ω⟩
  have hX : Measurable X := by
    refine measurable_iff_comap_le.2 ?_
    change MeasurableSpace.comap X (pointwiseSigmaR d ⊔ entryTestSigmaR d) ≤ _
    rw [MeasurableSpace.comap_sup]
    refine sup_le ?_ ?_
    · rw [pointwiseSigmaR, MeasurableSpace.comap_comp]
      exact measurable_iff_comap_le.1 (Measurable.of_eval fun x ↦ Measurable.of_eval fun i ↦
        Measurable.of_eval fun j ↦ hω x i j)
    · refine measurable_iff_comap_le.1 (measurable_generateFrom ?_)
      rintro _ ⟨i, j, φ, hφ, t, ht, rfl⟩
      have h : Measurable fun ω ↦ ∫ x, B ω x i j * φ x ∂volume :=
        (StronglyMeasurable.integral_prod_left' (μ := volume)
          (f := fun p : Vec d × Ω ↦ B p.2 p.1 i j * φ p.1)
          ((hm i j).mul (hφ.measurable.comp measurable_fst)).stronglyMeasurable).measurable
      exact h ht
  have hell : ∀ ω, Homogenization.Book.Ch04.AELocallyUniformlyEllipticField (X ω) := by
    intro ω R
    obtain ⟨j, hj⟩ := modified_subset_originCube (isBounded_openCubeSet R)
    obtain ⟨F, hF⟩ := exists_isFamilyOn (hB ω _ (isBounded_openCubeSet (originCube d j)))
    set c := F.coeffOn (originCube d j)
    have h : ∀ᵐ x ∂volume.restrict (openCubeSet (originCube d j)),
        IsEllipticMatrix c.lam c.Lam (B ω x) := by
      filter_upwards [c.aeElliptic, hF] with x h1 h2
      rwa [← h2]
    refine ⟨c.lam, c.Lam, c.lam_pos, c.lam_le_Lam, (isOpen_openCubeSet R).measurableSet,
      fun i l ↦ ?_, ae_restrict_of_ae_restrict_of_subset hj h⟩
    refine (hx ω i l).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem (isOpen_openCubeSet R).measurableSet] with x hxR
    simp [restrictCoeffField, X, hxR]
  have hc : ∀ ω, ∃ c : CoeffOn (cubeDomain Q),
      c.toCoeffField =ᵐ[volume.restrict (openCubeSet Q)] B ω := fun ω ↦ by
    obtain ⟨F, hF⟩ := exists_isFamilyOn (hB ω _ (isBounded_openCubeSet Q))
    exact ⟨F.coeffOn Q, hF⟩
  refine ⟨fun e ↦ ?_, fun ω ↦ ?_⟩
  · have heq : (fun ω ↦ ResponseJ (openCubeSet Q) (α • e) (β • e) (B ω)) = fun ω ↦
        Mu (cubeSet Q) (-(α • e), β • e) (X ω).toFun - vecDot (α • e) (β • e) := by
      funext ω
      obtain ⟨c, hcB⟩ := hc ω
      rw [← responseJ_congr_ae hcB, ← responseJ_cubeSet_eq_openCubeSet_of_triadicCube,
        ResponseJ_cubeSet_eq_Mu_neg_left_sub_vecDot, Mu_cubeSet_eq_openCubeSet_of_triadicCube,
        Mu_cubeSet_eq_openCubeSet_of_triadicCube]
      exact congrArg (· - _) (Mu_congr_of_ae_eq hcB _)
    rw [heq]
    exact (Algsuperdiff.Section3.Provider.BadEvents.measurable_comp_Mu_cubeSet hX hell Q _).sub
      measurable_const
  · obtain ⟨c, hcB⟩ := hc ω
    have heq : (fun e : Vec d ↦ ResponseJ (openCubeSet Q) (α • e) (β • e) (B ω)) = fun e ↦
        (1 / 2 : ℝ) * blockVecDot (-(α • e), β • e)
          (blockMatVecMul (Homogenization.Book.Ch02.coarseBlockMatrix (cubeDomain Q) c)
            (-(α • e), β • e)) -
          vecDot (α • e) (β • e) := by
      funext e
      rw [← responseJ_congr_ae hcB]
      exact (Homogenization.Internal.Ch02.book_responseJ_eq_ResponseJ
          (cubeDomain Q) c _ _).symm.trans
        (Homogenization.Internal.Ch02.BookCh02.responseJ_eq_block_quadratic (cubeDomain Q) c _ _)
    rw [heq]
    unfold blockVecDot blockMatVecMul vecDot matVecMul
    fun_prop

private theorem modified_coarseJ_origin [NeZero d] {B : Ω → CoeffField d}
    (hm : ∀ i j, Measurable fun p : Vec d × Ω ↦ B p.2 p.1 i j)
    (hB : ∀ ω (U : Set (Vec d)), Bornology.IsBounded U → IsUniformlyElliptic U (B ω))
    (k : ℤ) (σ : ℝ) :
    Measurable fun ω ↦ coarseJ (openCubeSet (originCube d k)) (B ω) σ := by
  set U := openCubeSet (originCube d k)
  have h1 := modified_responseJ_origin hm hB k (Real.sqrt σ)⁻¹ (Real.sqrt σ)
  have h2 := modified_responseJ_origin (B := fun ω ↦ adjointCoeffField (B ω))
    (fun i j ↦ hm j i) (fun ω V hV ↦ compare_isUniformlyElliptic_adjoint (hB ω V hV))
    k (Real.sqrt σ)⁻¹ (Real.sqrt σ)
  set g : Ω → Vec d → ℝ := fun ω e ↦
    max (ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) (B ω))
      (ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) (adjointCoeffField (B ω)))
  set S : Set (Vec d) := {e | vecNorm e = 1}
  have hS : IsCompact S := by
    have hvc : Continuous fun e : Vec d ↦ vecNorm e :=
      continuous_norm.comp (PiLp.continuous_toLp 2 _)
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hvc continuous_const)
      (isBounded_iff_forall_norm_le.2 ⟨1, fun e he ↦ ?_⟩)
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦
      (PiLp.norm_apply_le (WithLp.toLp 2 e) i).trans he.le
  obtain ⟨D, hDS, hD, hSD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have hval : ∀ ω, coarseJ U (B ω) σ = sSup (g ω '' S) := fun ω ↦
    congrArg sSup (Set.ext fun m ↦ by
      simp only [coarseJValueSet, Set.mem_image, Set.mem_ofPred_eq, S, g, eq_comm])
  have hdense : ∀ ω, sSup (g ω '' S) = sSup (g ω '' D) := by
    intro ω
    have hg : Continuous (g ω) := (h1.2 ω).max (h2.2 ω)
    rcases S.eq_empty_or_nonempty with h | h
    · have hD0 : D = ∅ := Set.subset_empty_iff.1 (h ▸ hDS)
      rw [h, hD0]
    have hDne : D.Nonempty := closure_nonempty_iff.1 (h.mono hSD)
    have hbdd := (hS.image hg).bddAbove
    refine le_antisymm (csSup_le (h.image _) ?_)
      (csSup_le_csSup hbdd (hDne.image _) (Set.image_mono hDS))
    rintro _ ⟨e, he, rfl⟩
    have hmem : g ω e ∈ closure (g ω '' D) :=
      image_closure_subset_closure_image hg (Set.mem_image_of_mem _ (hSD he))
    exact closure_minimal (fun y hy ↦ le_csSup (hbdd.mono (Set.image_mono hDS)) hy)
      isClosed_Iic hmem
  simp only [hval, hdense]
  exact Measurable.sSup hD (f := fun e ω ↦ g ω e) fun e _ ↦ (h1.1 e).max (h2.1 e)

/-- `𝔍(x + □_k; a_ω, σ)` is measurable for a jointly measurable family of fields. -/
private theorem modified_measurable_coarseJ [NeZero d] {A : Ω → CoeffField d}
    (hm : ∀ i j, Measurable fun p : Vec d × Ω ↦ A p.2 p.1 i j)
    (hA : ∀ ω (U : Set (Vec d)), Bornology.IsBounded U → IsUniformlyElliptic U (A ω))
    (x : Vec d) (k : ℤ) (σ : ℝ) : Measurable fun ω ↦ coarseJ (cube x k) (A ω) σ := by
  have hpull : ∀ a : CoeffField d, rigidPull 1 x a = fun y ↦ a (y + x) := fun a ↦ by
    funext y
    have h1 : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
    rw [rigidPull, h1, Matrix.one_mul, Matrix.mul_one]
    exact congrArg a (Matrix.one_mulVec _)
  have heq : ∀ ω, coarseJ (cube x k) (A ω) σ =
      coarseJ (openCubeSet (originCube d k)) (fun y ↦ A ω (y + x)) σ := fun ω ↦ by
    rw [← compare_rotCube_one, ← hpull]
    exact coarseJ_image_rigid (one_mem _) x _ _ _
  simp only [heq]
  refine modified_coarseJ_origin (B := fun ω y ↦ A ω (y + x))
    (fun i j ↦ (hm i j).comp ((measurable_fst.add_const x).prodMk measurable_snd))
    (fun ω U hU ↦ ?_) k σ
  have hmp := (measurePreserving_add_right (volume : Measure (Vec d)) x).restrict_preimage_emb
    (MeasurableEquiv.addRight x).measurableEmbedding ((fun y ↦ y + x) '' U)
  rw [Set.preimage_image_eq U (add_left_injective x)] at hmp
  have hbdd : Bornology.IsBounded ((fun y ↦ y + x) '' U) := by
    obtain ⟨C, hC⟩ := hU.exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨C + ‖x‖, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (hC y hy) le_rfl)
  obtain ⟨hmem, lam, hlam, hco⟩ := hA ω _ hbdd
  exact ⟨fun i j ↦ (hmem i j).comp_measurePreserving hmp, lam, hlam,
    hmp.quasiMeasurePreserving.ae hco⟩

/-- `ℰ_s(x + □_l; a_ω, σ)` is measurable for a jointly measurable family of fields. -/
theorem modified_measurable_homogErrorS [NeZero d] {A : Ω → CoeffField d}
    (hm : ∀ i j, Measurable fun p : Vec d × Ω ↦ A p.2 p.1 i j)
    (hA : ∀ ω (U : Set (Vec d)), Bornology.IsBounded U → IsUniformlyElliptic U (A ω))
    (x : Vec d) (l : ℤ) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    Measurable fun ω ↦ homogErrorS s 1 x l (A ω) σ := by
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hsq : Measurable fun ω ↦ homogErrorS s 1 x l (A ω) σ ^ 2 := by
    have h : (fun ω ↦ homogErrorS s 1 x l (A ω) σ ^ 2) = fun ω ↦ ∑' n : ℕ,
        (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * n) *
          sSup ((fun Q ↦ coarseJ Q (A ω) σ) '' triadicSubcubes (1 : Mat d) x l (l - n)) :=
      funext fun ω ↦
        (hasSum_homogErrorS_sq hR (hA ω _ (rotCube_isDomain hR x l).2.1) hs hσ).tsum_eq.symm
    rw [h]
    refine Measurable.tsum fun n ↦ Measurable.const_mul ?_ _
    set Q : (Fin d → ℤ) → Set (Vec d) := fun z ↦
      cube (x + (3 : ℝ) ^ (l - n) • fun i ↦ (z i : ℝ)) (l - n) with hQ
    have himage : triadicSubcubes (1 : Mat d) x l (l - n) = Q '' (cellIndex d (l - n) l) := by
      ext U
      simp only [triadicSubcubes, Set.mem_ofPred_eq, Set.mem_image, hQ, compare_rotCube_one,
        eq_comm]
    simp only [himage, Set.image_image]
    exact Measurable.sSup (finite_cellIndex d (l - n) l).countable
      (f := fun z ω ↦ coarseJ (Q z) (A ω) σ)
      fun z _ ↦ modified_measurable_coarseJ hm hA _ _ _
  have h : (fun ω ↦ homogErrorS s 1 x l (A ω) σ) =
      fun ω ↦ Real.sqrt (homogErrorS s 1 x l (A ω) σ ^ 2) :=
    funext fun ω ↦ (Real.sqrt_sq (homogErrorS_nonneg hs ..)).symm
  rw [h]
  exact hsq.sqrt

end AnomalousScaling.LocalStability
