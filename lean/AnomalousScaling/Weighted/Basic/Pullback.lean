module

public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Prelim.Defs.Rotation
import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Weighted.Defs.Continuity
import all AnomalousScaling.Prelim.Defs.Rotation

/-!
# The pullback identities of a window

AZ Lemma `l.wt.basic`(a), the pullback identity of Definition `d.wt.window`
(`sections/08-weighted.tex:21,55,98`): `S*_V(a) = S*_{(I,0,l)}(a^V)` with
`a^V = Rᵗ a(R(x + ·)) R` on `□_l`. The affine observable obeys the same identity
(`sections/08-weighted.tex:102`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support (normalizedL2On IsDivFormWeakSolutionOn)
open scoped ENNReal Pointwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-- The cube of the window `(I, 0, l)` is `□_l`. -/
theorem carrier_baseWindow (l : ℤ) : (baseWindow d l).carrier = cube (0 : Vec d) l := by
  have h : matVecMul (1 : Mat d) = id := funext Matrix.one_mulVec
  change matVecMul (1 : Mat d) '' cube (0 : Vec d) l = _
  rw [h, Set.image_id]

/-- `□_l = T⁻¹ W_V` for `T z = R(z + x)`. -/
theorem carrier_baseWindow_eq_preimage (V : Window d) :
    (baseWindow d V.scale).carrier =
      (fun z ↦ matVecMul (V.rot : Mat d) (z + V.centre)) ⁻¹' V.carrier := by
  rw [carrier_baseWindow]
  exact cube_zero_eq_preimage_rotCube V.rot.2 V.centre V.scale

private theorem inverseMotion_apply {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (y z : Vec d) :
    matVecMul (matTranspose Q) (matVecMul Q (z + y) + -matVecMul Q y) = z := by
  rw [show matVecMul Q (z + y) = matVecMul Q z + matVecMul Q y from Matrix.mulVec_add Q z y,
    add_neg_cancel_right, matVecMul_transpose_matVecMul hQ]

private theorem motion_inverseMotion {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (y x : Vec d) :
    matVecMul Q (matVecMul (matTranspose Q) (x + -matVecMul Q y) + y) = x := by
  rw [show ∀ w, matVecMul Q (w + y) = matVecMul Q w + matVecMul Q y from
      fun w ↦ Matrix.mulVec_add Q w y, matVecMul_matVecMul_transpose hQ, neg_add_cancel_right]

private theorem preimage_inverseMotion {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {y : Vec d} {U U' : Set (Vec d)} (hU' : U' = (fun z ↦ matVecMul Q (z + y)) ⁻¹' U) :
    U = (fun x ↦ matVecMul (matTranspose Q) (x + -matVecMul Q y)) ⁻¹' U' := by
  ext x
  rw [hU', Set.mem_preimage, Set.mem_preimage, motion_inverseMotion hQ]

private theorem measurableEmbedding_motion {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (y : Vec d) :
    MeasurableEmbedding fun z ↦ matVecMul Q (z + y) := by
  have hm : ∀ (A : Mat d) (w : Vec d), Measurable fun z ↦ matVecMul A (z + w) := fun A w ↦
    ((Matrix.mulVecLin A).continuous_of_finiteDimensional.comp
      (continuous_id.add continuous_const)).measurable
  exact (⟨⟨fun z ↦ matVecMul Q (z + y),
    fun x ↦ matVecMul (matTranspose Q) (x + -matVecMul Q y), inverseMotion_apply hQ y,
    motion_inverseMotion hQ y⟩, hm Q y, hm _ _⟩ : Vec d ≃ᵐ Vec d).measurableEmbedding

private theorem translateSet_eq_preimage_matVecMul {Q : Mat d} {y : Vec d}
    {U U' : Set (Vec d)} (hU' : U' = (fun z ↦ matVecMul Q (z + y)) ⁻¹' U) :
    translateSet y U' = matVecMul Q ⁻¹' U ∧ translateSet (-y) (translateSet y U') = U' := by
  constructor <;> ext z
  · rw [mem_translateSet_iff_sub_mem, hU', Set.mem_preimage, Set.mem_preimage, sub_add_cancel]
  · rw [mem_translateSet_iff_sub_mem, mem_translateSet_iff_sub_mem, sub_neg_eq_add,
      add_sub_cancel_right]

private theorem exists_h1_rigidPull {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {y : Vec d} {U U' : Set (Vec d)} (hU' : U' = (fun z ↦ matVecMul Q (z + y)) ⁻¹' U)
    (u : H1Function U) :
    ∃ u' : H1Function U', (u'.toFun = fun z ↦ u.toFun (matVecMul Q (z + y))) ∧
      u'.grad = rigidPullVec Q y u.grad := by
  obtain ⟨hrot, hback⟩ := translateSet_eq_preimage_matVecMul hU'
  have h : ∀ W : Set (Vec d), translateSet (-y) (translateSet y U') = W →
      ∃ u' : H1Function W, (u'.toFun = fun z ↦ u.toFun (matVecMul Q (z + y))) ∧
        u'.grad = rigidPullVec Q y u.grad := by
    rintro W rfl
    refine ⟨(H1Function.rotatePull hQ hrot u).translate (-y), funext fun x ↦ ?_,
      funext fun x ↦ ?_⟩
    · change (H1Function.rotatePull hQ hrot u).toFun (x - -y) = _
      rw [H1Function.rotatePull_toFun, sub_neg_eq_add]
    · change (H1Function.rotatePull hQ hrot u).grad (x - -y) = _
      rw [H1Function.rotatePull_grad, sub_neg_eq_add, rigidPullVec]
  exact h U' hback

private theorem exists_h10_rigidPull {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {y : Vec d} {U U' : Set (Vec d)} (hU' : U' = (fun z ↦ matVecMul Q (z + y)) ⁻¹' U)
    (u : H10Function U) :
    ∃ u' : H10Function U', u'.toH1Function.grad = rigidPullVec Q y u.toH1Function.grad := by
  obtain ⟨hrot, hback⟩ := translateSet_eq_preimage_matVecMul hU'
  have h : ∀ W : Set (Vec d), translateSet (-y) (translateSet y U') = W →
      ∃ u' : H10Function W, u'.toH1Function.grad = rigidPullVec Q y u.toH1Function.grad := by
    rintro W rfl
    refine ⟨(H10Function.rotatePull hQ hrot u).translate (-y), funext fun x ↦ ?_⟩
    change (H1Function.rotatePull hQ hrot u.toH1Function).grad (x - -y) = _
    rw [H1Function.rotatePull_grad, sub_neg_eq_add, rigidPullVec]
  exact h U' hback

/-- An admissible pair, pulled back by `x ↦ Q(x + y)`: the values, the gradient, the equation and
the normalized size. -/
theorem exists_pair_rigidPull {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {y : Vec d} {U U' : Set (Vec d)} (hU' : U' = (fun z ↦ matVecMul Q (z + y)) ⁻¹' U)
    (σbar : ℤ → ℝ) (Cδ : ℝ) (l : ℤ) {a : CoeffField d} {u : H1Function U} {g : Vec d → Vec d}
    (hg : MemVectorL2 U g) (hsol : IsDivFormWeakSolutionOn a U u g) :
    ∃ u' : H1Function U', (u'.toFun = fun z ↦ u.toFun (matVecMul Q (z + y))) ∧
      u'.grad = rigidPullVec Q y u.grad ∧
      MemVectorL2 U' (rigidPullVec Q y g) ∧
      IsDivFormWeakSolutionOn (rigidPull Q y a) U' u' (rigidPullVec Q y g) ∧
      normalizedSize σbar Cδ l U' u'.toFun (rigidPullVec Q y g) ≤
        normalizedSize σbar Cδ l U u.toFun g := by
  have hmp := measurePreserving_cubeMotion hQ y hU'
  have hemb := measurableEmbedding_motion hQ y
  have hQt := orthogonal_transpose_mem hQ
  obtain ⟨u', hu1, hu2⟩ := exists_h1_rigidPull hQ hU' u
  refine ⟨u', hu1, hu2, (Matrix.mulVecLin (matTranspose Q)).toContinuousLinearMap.comp_memLp'
    (hg.comp_measurePreserving hmp), fun φ' ↦ ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_h10_rigidPull hQt (preimage_inverseMotion hQ hU') φ'
    have hφ' : ∀ z, φ.toH1Function.grad (matVecMul Q (z + y)) =
        matVecMul Q (φ'.toH1Function.grad z) := fun z ↦ by
      rw [hφ, rigidPullVec, inverseMotion_apply hQ,
        show matTranspose (matTranspose Q) = Q from Matrix.transpose_transpose Q]
    have hpair : ∀ v z, vecDot (matVecMul (matTranspose Q) v) (φ'.toH1Function.grad z) =
        vecDot v (φ.toH1Function.grad (matVecMul Q (z + y))) := fun v z ↦ by
      rw [hφ', ← vecDot_matVecMul_orthogonal hQ, matVecMul_matVecMul_transpose hQ]
    have h1 : (∫ z in U', vecDot (matVecMul (rigidPull Q y a z) (u'.grad z))
          (φ'.toH1Function.grad z)) =
        ∫ x in U, vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x) := by
      rw [← hmp.integral_comp hemb]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      have hflux : matVecMul (rigidPull Q y a z) (u'.grad z) = matVecMul (matTranspose Q)
          (matVecMul (a (matVecMul Q (z + y))) (u.grad (matVecMul Q (z + y)))) := by
        rw [hu2]
        change (matTranspose Q * a (matVecMul Q (z + y)) * Q).mulVec
          ((matTranspose Q).mulVec (u.grad (matVecMul Q (z + y)))) =
            (matTranspose Q).mulVec ((a (matVecMul Q (z + y))).mulVec
              (u.grad (matVecMul Q (z + y))))
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, orthogonal_mul_transpose hQ, Matrix.mul_one,
          Matrix.mulVec_mulVec]
      simp only [hflux, hpair]
    have h2 : (∫ z in U', vecDot (rigidPullVec Q y g z) (φ'.toH1Function.grad z)) =
        ∫ x in U, vecDot (g x) (φ.toH1Function.grad x) := by
      rw [← hmp.integral_comp hemb]
      exact integral_congr_ae (ae_of_all _ fun z ↦ hpair _ z)
    rw [h1, h2]
    exact hsol φ
  · have hvol : volume U' = volume U := by
      have h := hmp.measure_preimage_emb hemb Set.univ
      simpa only [Set.preimage_univ, Measure.restrict_apply_univ] using h
    have havg : ∀ f : Vec d → ℝ,
        volumeAverage U' (fun z ↦ f (matVecMul Q (z + y))) = volumeAverage U f := fun f ↦ by
      rw [volumeAverage, volumeAverage, hvol, hmp.integral_comp hemb]
    have hosc : cubeOscillation U' l u'.toFun = cubeOscillation U l u.toFun := by
      simp only [cubeOscillation, normalizedL2On, hu1, havg]
      rw [havg fun x ↦ (u.toFun x - volumeAverage U u.toFun) ^ 2]
    have hhol : holderHalfSeminorm U' (rigidPullVec Q y g) ≤ holderHalfSeminorm U g := by
      refine le_iInf₂ fun g' hg' ↦ iInf₂_le_of_le (rigidPullVec Q y g') ?_ ?_
      · filter_upwards [hmp.quasiMeasurePreserving.ae hg'] with z hz
        rw [rigidPullVec, rigidPullVec, hz]
      · refine iSup₂_le fun x hx ↦ iSup₂_le fun z hz ↦ ?_
        rw [hU'] at hx hz
        refine le_iSup₂_of_le _ hx (le_iSup₂_of_le _ hz (le_of_eq ?_))
        have e1 : vecNorm (rigidPullVec Q y g' x - rigidPullVec Q y g' z) =
            vecNorm (g' (matVecMul Q (x + y)) - g' (matVecMul Q (z + y))) := by
          rw [rigidPullVec, rigidPullVec, show ∀ v w, matVecMul (matTranspose Q) v -
              matVecMul (matTranspose Q) w = matVecMul (matTranspose Q) (v - w) from
            fun v w ↦ (Matrix.mulVec_sub _ v w).symm, vecNorm_matVecMul_orthogonal hQt]
        have e2 : vecNorm (matVecMul Q (x + y) - matVecMul Q (z + y)) = vecNorm (x - z) := by
          rw [show matVecMul Q (x + y) - matVecMul Q (z + y) = matVecMul Q (x - z) by
            change Q.mulVec (x + y) - Q.mulVec (z + y) = Q.mulVec (x - z)
            rw [← Matrix.mulVec_sub, add_sub_add_right_eq_sub], vecNorm_matVecMul_orthogonal hQ]
        rw [e1, e2]
    rw [normalizedSize, normalizedSize, hosc, sizeDelta, sizeDelta]
    gcongr

private theorem image_motion_rotCube_one (Q : Mat d) (y w : Vec d) (n : ℤ) :
    (fun z ↦ matVecMul Q (z + y)) '' rotCube 1 w n = rotCube Q (y + w) n := by
  have h : matVecMul (1 : Mat d) = id := funext Matrix.one_mulVec
  simp only [rotCube, h, Set.image_id, cube, ← Set.image_vadd, Set.image_image, vadd_eq_add,
    add_assoc]
  exact Set.image_congr fun x _ ↦ congrArg _ (by abel)

/-- The pairing of `e'` with the average of `g^{R,x}` over a cell of `□_l`. -/
private theorem vecDot_average_rigidPull {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (y : Vec d) {S : Set (Vec d)} {G : Vec d → Vec d}
    (hG : MemVectorL2 ((fun z ↦ matVecMul Q (z + y)) '' S) G)
    (hS : IsFiniteMeasure (volume.restrict S)) (e' : Vec d) :
    vecDot e' (volumeAverageVec S (rigidPullVec Q y G)) =
      vecDot (matVecMul Q e')
        (volumeAverageVec ((fun z ↦ matVecMul Q (z + y)) '' S) G) := by
  have hemb := measurableEmbedding_motion hQ y
  have hmp := measurePreserving_cubeMotion hQ y
    (hemb.injective.preimage_image S).symm
  have hvol : volume ((fun z ↦ matVecMul Q (z + y)) '' S) = volume S := by
    have h := hmp.measure_preimage_emb hemb Set.univ
    simpa only [Set.preimage_univ, Measure.restrict_apply_univ] using h.symm
  have hint : ∀ i, Integrable (fun z ↦ G (matVecMul Q (z + y)) i) (volume.restrict S) :=
    fun i ↦ (MemLp.eval (hG.comp_measurePreserving hmp) i).integrable one_le_two
  have havg : volumeAverageVec S (rigidPullVec Q y G) = matVecMul (matTranspose Q)
      (volumeAverageVec ((fun z ↦ matVecMul Q (z + y)) '' S) G) := by
    funext i
    change volumeAverage S (fun z ↦ ∑ j, matTranspose Q i j * G (matVecMul Q (z + y)) j) =
      ∑ j, matTranspose Q i j * volumeAverage ((fun z ↦ matVecMul Q (z + y)) '' S) fun x ↦ G x j
    simp only [volumeAverage, hvol]
    rw [integral_finsetSum _ fun j _ ↦ (hint j).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, hmp.integral_comp hemb fun x ↦ G x j]
    ring
  rw [havg, ← vecDot_matVecMul_orthogonal hQ, matVecMul_matVecMul_transpose hQ]

/-- `𝒞_{(I,0,l)}(g^V) = 𝒞_V(g)` for `g^V = Rᵗ g(R(x + ·))`. -/
theorem windowCellMoment_rigidPull {n : ℤ} {V : Window d} (hn : n + 2 ≤ V.scale)
    (e' : Vec d) (p : ℝ) {G : Vec d → Vec d} (hG : MemVectorL2 V.carrier G) :
    windowCellMoment n e' p (baseWindow d V.scale) (rigidPullVec V.rot V.centre G) =
      windowCellMoment n e' p V G := by
  refine congrArg (· / _) (finsum_mem_congr rfl fun z hz ↦ ?_)
  set w : Vec d := (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)
  have himage := image_motion_rotCube_one (V.rot : Mat d) V.centre w n
  have hfin : IsFiniteMeasure (volume.restrict (rotCube (1 : Mat d) w n)) :=
    isFiniteMeasure_restrict.2 (rotCube_isDomain (one_mem _) w n).2.1.measure_lt_top.ne
  have h := vecDot_average_rigidPull V.rot.2 V.centre (S := rotCube (1 : Mat d) w n) (G := G)
    (himage ▸ hG.mono_measure (Measure.restrict_mono (cell_subset_carrier hn hz) le_rfl)) hfin e'
  rw [himage] at h
  rw [← h, show (baseWindow d V.scale).centre + w = w from zero_add w,
    show matVecMul ((baseWindow d V.scale).rot : Mat d) e' = e' from Matrix.one_mulVec e']
  rfl

/-- **The pullback identity** (`d.wt.window`, `l.wt.basic`(a)):
`S*_V(a) = S*_{(I,0,l)}(a^V)`. -/
theorem maximalObservable_rigidPull (σbar : ℤ → ℝ) (Cδ : ℝ) {n : ℤ} (e' : Vec d) (p : ℝ)
    {V : Window d} (hn : n + 2 ≤ V.scale) (a : CoeffField d) :
    maximalObservable σbar Cδ n e' p V a = maximalObservable σbar Cδ n e' p
      (baseWindow d V.scale) (rigidPull V.rot V.centre a) := by
  have hQ := V.rot.2
  have hV := carrier_baseWindow_eq_preimage V
  have hback := preimage_inverseMotion hQ hV
  refine le_antisymm ?_ ?_
  · refine iSup_le fun u ↦ iSup_le fun g ↦ iSup_le fun hu ↦ iSup_le fun hN ↦ ?_
    obtain ⟨u', -, hgrad, hg', hsol', hN'⟩ :=
      exists_pair_rigidPull hQ hV σbar Cδ V.scale hu.1 hu.2
    rw [← windowCellMoment_rigidPull hn e' p u.grad_memVectorL2, ← hgrad]
    exact le_maximalObservable n e' p ⟨hg', hsol'⟩ (hN'.trans hN)
  · refine iSup_le fun u' ↦ iSup_le fun g' ↦ iSup_le fun hu ↦ iSup_le fun hN ↦ ?_
    obtain ⟨u, -, hgrad, hg, hsol, hN'⟩ := exists_pair_rigidPull (orthogonal_transpose_mem hQ)
      hback σbar Cδ V.scale hu.1 hu.2
    have hfield : rigidPull (matTranspose (V.rot : Mat d))
        (-matVecMul (V.rot : Mat d) V.centre) (rigidPull V.rot V.centre a) = a := by
      rw [rigidPull_rigidPull (orthogonal_transpose_mem hQ),
        orthogonal_mul_transpose hQ,
        show matTranspose (matTranspose (V.rot : Mat d)) = V.rot from Matrix.transpose_transpose _,
        neg_add_cancel]
      funext x
      have h1 : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
      simp only [rigidPull, h1, Matrix.one_mul, Matrix.mul_one, add_zero,
        show matVecMul (1 : Mat d) x = x from Matrix.one_mulVec x]
    rw [hfield] at hsol
    have hcancel : rigidPullVec V.rot V.centre u.grad = u'.grad := by
      funext z
      rw [rigidPullVec, hgrad, rigidPullVec, inverseMotion_apply hQ,
        show matTranspose (matTranspose (V.rot : Mat d)) = V.rot from Matrix.transpose_transpose _,
        matVecMul_transpose_matVecMul hQ]
    rw [← hcancel, windowCellMoment_rigidPull hn e' p u.grad_memVectorL2]
    exact le_maximalObservable n e' p ⟨hg, hsol⟩ (hN'.trans hN)

/-- The affine observable obeys the pullback identity: `S°_V(a) = S°_{(I,0,l)}(a^V)`. -/
theorem affineObservable_rigidPull [NeZero d] {n : ℤ} (e' : Vec d) (p : ℝ) {V : Window d}
    (hn : n + 2 ≤ V.scale) (a : CoeffField d) :
    affineObservable n e' p V a =
      affineObservable n e' p (baseWindow d V.scale) (rigidPull V.rot V.centre a) := by
  have hQ := V.rot.2
  have hV := carrier_baseWindow_eq_preimage V
  have hell : IsUniformlyElliptic V.carrier a ↔
      IsUniformlyElliptic (baseWindow d V.scale).carrier (rigidPull V.rot V.centre a) := by
    refine ⟨fun h ↦ h.rigidPull hQ hV, fun h ↦ ?_⟩
    have h' := h.rigidPull (orthogonal_transpose_mem hQ) (preimage_inverseMotion hQ hV)
    rwa [rigidPull_rigidPull (orthogonal_transpose_mem hQ), orthogonal_mul_transpose hQ,
      show matTranspose (matTranspose (V.rot : Mat d)) = V.rot from Matrix.transpose_transpose _,
      neg_add_cancel, show rigidPull 1 0 a = a from funext fun x ↦ by
        simp only [rigidPull, show matTranspose (1 : Mat d) = 1 from Matrix.transpose_one,
          Matrix.one_mul, Matrix.mul_one, add_zero,
          show matVecMul (1 : Mat d) x = x from Matrix.one_mulVec x]] at h'
  refine iSup_congr_Prop hell fun hb ↦ ?_
  have ha := hell.2 hb
  have hC : ∀ ξ : Vec d,
      windowCellMoment n e' p V (solutionGrad V.carrier (isDomain_window V) a ha ξ 0) =
        windowCellMoment n e' p (baseWindow d V.scale) (solutionGrad
          (baseWindow d V.scale).carrier (isDomain_window _) (rigidPull V.rot V.centre a) hb
          (matVecMul (matTranspose (V.rot : Mat d)) ξ) 0) := fun ξ ↦ by
    refine congrArg (· / _) (finsum_mem_congr rfl fun z hz ↦ ?_)
    set w : Vec d := (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)
    have hsub : rotCube (1 : Mat d) w n ⊆ (baseWindow d V.scale).carrier := by
      have h := cell_subset_carrier (V := baseWindow d V.scale) hn hz
      rwa [show (baseWindow d V.scale).centre + w = w from zero_add w] at h
    have h := volumeAverageVec_solutionGrad_rigidPull (U := V.carrier)
      (V := (baseWindow d V.scale).carrier) hQ V.centre
      (isOpenBoundedConvexDomain_rotCube V.rot.2 V.centre V.scale)
      (isOpenBoundedConvexDomain_rotCube (baseWindow d V.scale).rot.2 _ _) hV
      (isDomain_window V) (isDomain_window _) ha hb ξ hsub
    rw [image_motion_rotCube_one] at h
    rw [h, vecDot_matVecMul_orthogonal hQ,
      show (baseWindow d V.scale).centre + w = w from zero_add w,
      show matVecMul ((baseWindow d V.scale).rot : Mat d) e' = e' from Matrix.one_mulVec e']
    rfl
  refine le_antisymm (iSup₂_le fun ξ hξ ↦ ?_) (iSup₂_le fun η hη ↦ ?_)
  · rw [hC]
    exact le_iSup₂_of_le (matVecMul (matTranspose (V.rot : Mat d)) ξ)
      (by rwa [vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem hQ)]) le_rfl
  · refine le_iSup₂_of_le (matVecMul (V.rot : Mat d) η)
      (by rwa [vecNorm_matVecMul_orthogonal hQ]) (le_of_eq ?_)
    rw [hC, matVecMul_transpose_matVecMul hQ]

end AnomalousScaling.Weighted
