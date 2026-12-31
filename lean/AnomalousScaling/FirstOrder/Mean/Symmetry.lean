module

public import AnomalousScaling.Frozen.Defs.meanSlope
public import AnomalousScaling.Frozen.Defs.rotCube
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Frozen.eq_freshMatrix_iff
import AnomalousScaling.Proof.Recurrence.Cells
public import AnomalousScaling.Prelim.Pullback.Environment
import Homogenization.Probability.Scalarization
import Homogenization.Probability.RandomField
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Signed-permutation covariance of the coarse slope

The action on pairs and the change of variables of AZ Theorem 3.15 (13:505–507).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.TwoLevel
open scoped Matrix.Norms.Elementwise Pointwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ} {n L' L m : ℤ}

/-- A signed permutation matrix acts on the lattice of cells by an additive equivalence `T` of the cell indices: it maps lattice points to lattice points, preserves the origin cubes and the subcube index sets. -/
theorem mean_signedPermutation_geometry {R : Mat d} (hR : IsSignedPermutationMatrix R) :
    ∃ T : (Fin d → ℤ) ≃+ (Fin d → ℤ),
      (∀ n z, latticePt n (T z) = matVecMul R (latticePt n z)) ∧
      (∀ l (x : Vec d), matVecMul R x ∈ cube 0 l ↔ x ∈ cube 0 l) ∧
      ∀ n k l z, T z ∈ subcubeIndex d n k l ↔ z ∈ subcubeIndex d n k l := by
  obtain ⟨σ, s, hs, hR⟩ := hR
  classical
  let ε (i : Fin d) : ℤ := if s i = 1 then 1 else -1
  have he (i : Fin d) : ε i = 1 ∨ ε i = -1 := by dsimp [ε]; split <;> simp
  have hes (i : Fin d) : (ε i : ℝ) = s i := by
    rcases hs i with hi | hi <;> norm_num [ε, hi]
  have hee (i : Fin d) : ε i * ε i = 1 := by
    rcases he i with hh | hh <;> simp [hh]
  let T : (Fin d → ℤ) ≃+ (Fin d → ℤ) :=
    { toFun := fun z i ↦ ε (σ.symm i) * z (σ.symm i)
      invFun := fun z i ↦ ε i * z (σ i)
      left_inv := fun z ↦ funext fun i ↦ by simp [← mul_assoc, hee]
      right_inv := fun z ↦ funext fun i ↦ by simp [← mul_assoc, hee]
      map_add' := fun x y ↦ funext fun i ↦ by simp [mul_add] }
  have hmul (x : Vec d) (i : Fin d) : matVecMul R x i = s (σ.symm i) * x (σ.symm i) := by
    change (∑ j, R i j * x j) = _
    rw [Finset.sum_eq_single (σ.symm i)]
    · rw [hR, σ.apply_symm_apply, ite_eq_left rfl]
    · intro j _ hj
      have hn : i ≠ σ j := fun hh ↦ hj (by rw [hh, σ.symm_apply_apply])
      rw [hR, ite_eq_right hn, zero_mul]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  have hl (n : ℤ) (z : Fin d → ℤ) : latticePt n (T z) = matVecMul R (latticePt n z) := by
    funext i
    rw [hmul]
    change (3 : ℝ) ^ n * ((ε (σ.symm i) * z (σ.symm i) : ℤ) : ℝ) =
      s (σ.symm i) * ((3 : ℝ) ^ n * (z (σ.symm i) : ℝ))
    rw [Int.cast_mul, hes]
    ring
  have hcube (l : ℤ) (x : Vec d) : matVecMul R x ∈ cube 0 l ↔ x ∈ cube 0 l := by
    simp only [cube, zero_vadd, mem_openCubeSet_originCube_iff, hmul]
    have hsign (i : Fin d) : (-(1 / 2 : ℝ) * 3 ^ l < s i * x i ∧
        s i * x i < (1 / 2 : ℝ) * 3 ^ l) ↔
        (-(1 / 2 : ℝ) * 3 ^ l < x i ∧ x i < (1 / 2 : ℝ) * 3 ^ l) := by
      rcases hs i with h | h
      · simp only [h, one_mul]
      · simp only [h, neg_mul, one_mul]
        constructor <;> intro H <;> constructor <;> linarith only [H.1, H.2]
    simp only [hsign]
    exact (σ.symm.surjective.forall (p := fun i ↦
      -(1 / 2 : ℝ) * 3 ^ l < x i ∧ x i < (1 / 2 : ℝ) * 3 ^ l)).symm
  refine ⟨T, hl, hcube, fun n k l z ↦ ?_⟩
  have hz : T z ∈ cellIndex d n l ↔ z ∈ cellIndex d n l := by
    change latticePt n (T z) ∈ openCubeSet (originCube d l) ↔
      latticePt n z ∈ openCubeSet (originCube d l)
    rw [hl]
    simpa only [cube, zero_vadd] using hcube l (latticePt n z)
  change ((∀ i, (3 : ℤ) ^ (k - n).toNat ∣ ε (σ.symm i) * z (σ.symm i)) ∧ _) ↔ _
  rw [hz]
  apply and_congr_left'
  have hdiv (i : Fin d) : (3 : ℤ) ^ (k - n).toNat ∣ ε i * z i ↔ (3 : ℤ) ^ (k - n).toNat ∣ z i := by
    rcases he i with hi | hi <;> simp [hi]
  simp only [hdiv]
  exact (σ.symm.surjective.forall (p := fun i ↦ (3 : ℤ) ^ (k - n).toNat ∣ z i)).symm

private def mean_pairEquiv (T : (Fin d → ℤ) ≃+ (Fin d → ℤ))
    (hT : ∀ k l z, T z ∈ subcubeIndex d n k l ↔ z ∈ subcubeIndex d n k l) :
    pairIndex d n L' L m ≃ pairIndex d n L' L m :=
  (T.toEquiv.prodCongr T.toEquiv).subtypeEquiv fun i ↦ by
    change (i.1 ∈ subcubeIndex d n (L - 2) (m - 2) ∧
      i.2 - i.1 ∈ subcubeIndex d n (L' - 2) (L - 2)) ↔
      (T i.1 ∈ subcubeIndex d n (L - 2) (m - 2) ∧
      T i.2 - T i.1 ∈ subcubeIndex d n (L' - 2) (L - 2))
    rw [← map_sub, hT, hT]

/-- A rotation preserving the origin cubes maps the cube `x + □_l` to the cube `Rx + □_l`. -/
theorem mean_rotCube_eq_cube {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hpres : ∀ l (x : Vec d), matVecMul R x ∈ cube 0 l ↔ x ∈ cube 0 l)
    (x : Vec d) (l : ℤ) : rotCube R x l = cube (matVecMul R x) l := by
  have hpre : (cube (0 : Vec d) l) = matVecMul R ⁻¹' cube 0 l :=
    Set.ext fun p ↦ (hpres l p).symm
  have himg : matVecMul R '' cube 0 l = cube 0 l := by
    calc
      _ = matVecMul R '' (matVecMul R ⁻¹' cube 0 l) := congrArg _ hpre
      _ = _ := Set.image_preimage_eq _ fun y ↦ ⟨_, matVecMul_matVecMul_transpose hR y⟩
  change matVecMul R '' (x +ᵥ openCubeSet (originCube d l)) = _
  rw [show openCubeSet (originCube d l) = cube 0 l by rw [cube, zero_vadd]]
  calc
    _ = matVecMul R x +ᵥ (matVecMul R '' cube 0 l) := by
      ext p
      simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨q, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨_, ⟨w, hw, rfl⟩, (Matrix.mulVec_add R x w).symm⟩
      · rintro ⟨q, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨x + w, ⟨w, hw, rfl⟩, Matrix.mulVec_add R x w⟩
    _ = _ := by rw [himg]; simp only [cube, zero_vadd]

private theorem mean_windowFresh_eq {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i i' : pairIndex d n L' L m)
    (hU : rotCube R 0 m = cube (latticePt n (0 : Fin d → ℤ)) m)
    (hD : rotCube R (0 + latticePt n i.1.1) (L - 2) = cube (latticePt n i'.1.1) (L - 2))
    (ω : ℤ → ShellField d) :
    windowFresh M hs R 0 i ω = blockFresh M hs i' ω := by
  let : NeZero d := neZero_of_model M
  apply Matrix.mulVec_injective
  funext ξ
  change matVecMul (windowFresh M hs R 0 i ω) ξ = matVecMul (blockFresh M hs i' ω) ξ
  have H (U : Set (Vec d)) (h : rotCube R 0 m = U)
      (hdom : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (g : VectorL2 U)
      (hg : g =ᵐ[volume.restrict U] fun p ↦ matVecMul (shellBand ω L m p) ξ) :
      matVecMul (windowFresh M hs R 0 i ω) ξ =
        volumeAverageVec (rotCube R (0 + latticePt n i.1.1) (L - 2)) (fun p ↦
          solutionGrad U hdom (fun _ ↦ sigmaBar M L • (1 : Mat d))
            (const_isUniformlyElliptic (Annealed.sigmaBar M L).2 _) ξ g p - ξ) := by
    subst U
    exact matVecMul_windowFresh M hs hR 0 i ω ξ g hg
  have hfresh (g : ℕ) (hg : m - (g : ℤ) = L)
      (hQ : MeasurableSet (cube (latticePt n i'.1.1) (L - 2)) ∧
        cube (latticePt n i'.1.1) (L - 2) ⊆ cube (latticePt n (0 : Fin d → ℤ)) m ∧
        0 < volume (cube (latticePt n i'.1.1) (L - 2))) :
      matVecMul (freshMatrix M (latticePt n 0) m g _ hQ ω) ξ =
        matVecMul (windowFresh M hs R 0 i ω) ξ := by
    rw [(eq_freshMatrix_iff M _ m g _ hQ ω _).1 rfl ξ]
    subst L
    have hh := H _ hU (cube_isDomain _ m)
      ((memLp_freshForcing (latticePt n 0) m g ω ξ).toLp _)
      (MemLp.coeFn_toLp _)
    rw [hD] at hh
    exact hh.symm
  exact (hfresh (m - L).toNat (by omega) _).symm

private theorem mean_windowSlope_eq {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i i' : pairIndex d n L' L m)
    (hU : rotCube R 0 m = cube (latticePt n (0 : Fin d → ℤ)) m)
    (hW : rotCube R (0 + latticePt n i.1.1) L = cube (latticePt n i'.1.1) L)
    (hD : rotCube R (0 + latticePt n i.1.1) (L - 2) = cube (latticePt n i'.1.1) (L - 2))
    (hW' : rotCube R (0 + latticePt n i.1.2) L' = cube (latticePt n i'.1.2) L')
    (ω : ℤ → ShellField d) :
    windowSlope M hs R 0 i ω = coarseSlope M hs i' ω := by
  let : NeZero d := neZero_of_model M
  have hfresh := mean_windowFresh_eq hR M hs i i' hU hD ω
  apply (eq_coarseSlope_iff M hs i' ω _).2
  intro ξ
  have hu (U : Set (Vec d)) (h : rotCube R 0 m = U)
      (hdom : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) :
      windowU M n m R 0 ω ξ =ᵐ[volume.restrict U]
        solutionFun U hdom (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω hdom.2.1) ξ 0 := by
    subst U
    exact (windowU_ae_eq M hR n m 0 ω ξ).1
  have hv (W : Set (Vec d)) (h : rotCube R (0 + latticePt n i.1.1) L = W)
      (hdom : IsOpen W ∧ Bornology.IsBounded W ∧ W.Nonempty) :
      windowV M hs R 0 i ω ξ =ᵐ[volume.restrict W]
        solutionFun W hdom (coeffField M.nu L ω)
          (coeffField_isUniformlyElliptic M.nu_pos L ω hdom.2.1)
          (matVecMul (1 + windowFresh M hs R 0 i ω) ξ) 0 := by
    subst W
    exact windowV_ae_eq M hs hR 0 i ω ξ
  have hu' : windowU M n m R 0 ω ξ =ᵐ[volume.restrict (cube (latticePt n 0) m)]
      twoU M n m ω ξ := hu _ hU (cube_isDomain _ m)
  have hv' : windowV M hs R 0 i ω ξ =ᵐ[volume.restrict (cube (latticePt n i'.1.1) L)]
      twoV M hs i' ω ξ := by
    rw [twoV, ← hfresh]
    exact hv _ hW (cube_isDomain _ L)
  have hsub := (subcube_subset_cube (x := i'.1.1) (v := i'.1.2) le_rfl hs.2.1 i'.2.2).2.1
  have hsub' := (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i'.2.1)).2.1
  have he : coarseCorrection M hs i' ω ξ =ᵐ[volume.restrict (cube (latticePt n i'.1.2) L')]
      windowW M hs R 0 i ω ξ := by
    filter_upwards [coarseCorrection_ae_eq_twoW M hs i' ω ξ,
      ae_restrict_of_ae_restrict_of_subset hsub
        (ae_restrict_of_ae_restrict_of_subset hsub' hu'),
      ae_restrict_of_ae_restrict_of_subset hsub hv'] with p hp hpu hpv
    rw [hp, twoW, windowW, hpu, hpv]
  have H (Q : Set (Vec d)) (h : rotCube R (0 + latticePt n i.1.2) L' = Q)
      (hdom : IsOpen Q ∧ Bornology.IsBounded Q ∧ Q.Nonempty) (f : ScalarL2 Q)
      (hf : f =ᵐ[volume.restrict Q] windowW M hs R 0 i ω ξ) :
      matVecMul (windowSlope M hs R 0 i ω) ξ = affineSlope Q hdom f := by
    subst Q
    exact matVecMul_windowSlope M hs hR 0 i ω ξ f hf
  exact H _ hW' (cube_isDomain _ L') _ he

/-- A signed permutation reindexes the pairs and conjugates the coarse slope. -/
theorem coarseSlope_signedPermutation (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) {R : Mat d} (hR : IsSignedPermutationMatrix R) :
    ∃ e : pairIndex d n L' L m ≃ pairIndex d n L' L m,
      (∀ i, latticePt n (e i).1.1 = matVecMul R (latticePt n i.1.1) ∧
        latticePt n (e i).1.2 = matVecMul R (latticePt n i.1.2)) ∧
      ∀ i ω, coarseSlope M hs i (envPull R 0 ω) = R.transpose * coarseSlope M hs (e i) ω * R := by
  have hRo : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    exact hR.mul_transpose_self
  obtain ⟨T, hT, hpres, hsub⟩ := mean_signedPermutation_geometry hR
  let e : pairIndex d n L' L m ≃ pairIndex d n L' L m := mean_pairEquiv T (hsub n)
  refine ⟨e, fun i ↦ ⟨hT n i.1.1, hT n i.1.2⟩, fun i ω ↦ ?_⟩
  have hc (z : Fin d → ℤ) (l : ℤ) :
      rotCube R (0 + latticePt n z) l = cube (latticePt n (T z)) l := by
    rw [zero_add, mean_rotCube_eq_cube hRo hpres, hT]
  have H := mean_windowSlope_eq hRo M hs i (e i)
    (by rw [mean_rotCube_eq_cube hRo hpres, show matVecMul R 0 = 0 from Matrix.mulVec_zero _, latticePt_zero])
    (hc i.1.1 L) (hc i.1.1 (L - 2)) (hc i.1.2 L') ω
  rw [← H, windowSlope, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    show R.transpose * R = 1 from hR.transpose_mul_self, Matrix.one_mul,
    Matrix.mul_assoc, hR.transpose_mul_self, Matrix.mul_one]

/-- The expected coarse slope averaged over the pairs is the scalar matrix given by its trace. -/
theorem average_integral_coarseSlope_eq [NeZero d] (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hint : ∀ i, Integrable (coarseSlope M hs i) M.P.toMeasure) :
    (Nat.card (pairIndex d n L' L m) : ℝ)⁻¹ •
        ∑ᶠ i : pairIndex d n L' L m, ∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure =
      meanSlope M hs • (1 : Mat d) := by
  classical
  let I := pairIndex d n L' L m
  let : Fintype I := @Fintype.ofFinite I (AnomalousScaling.Proof.finite_pairIndex d n L' L m)
  let A (i : I) := ∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure
  let B : Mat d := (Nat.card I : ℝ)⁻¹ • ∑ i, A i
  have hconj {R : Mat d} (hR : IsSignedPermutationMatrix R) : R.transpose * B * R = B := by
    obtain ⟨e, -, he⟩ := coarseSlope_signedPermutation M hs hR
    have hrotate : envPull R 0 = ShellField.rotateSequence R hR := by
      funext ω k
      apply ShellField.ext
      intro x
      rw [envPull, shellPull_apply, ShellField.rotateSequence_apply, ShellField.rotate_apply,
        rigidPull, add_zero]
    have hmap : M.P.toMeasure.map (envPull R 0) = M.P.toMeasure := by
      rw [hrotate]
      simpa only [ProbabilityMeasure.toMeasure_map] using
        congrArg ProbabilityMeasure.toMeasure (M.J3.hyperoctahedral R hR)
    let C : Mat d →L[ℝ] Mat d :=
      ((LinearMap.mulRight ℝ R).comp (LinearMap.mulLeft ℝ R.transpose)).toContinuousLinearMap
    have hC (i : I) : C (A (e i)) = A i := by
      calc
        _ = ∫ ω, R.transpose * coarseSlope M hs (e i) ω * R ∂M.P.toMeasure :=
          (C.integral_comp_comm (hint (e i))).symm
        _ = A i := by
          simp only [← he i]
          have hsm : AEStronglyMeasurable (coarseSlope M hs i) (M.P.toMeasure.map (envPull R 0)) :=
            hmap.symm ▸ (hint i).aestronglyMeasurable
          simpa only [hmap] using (integral_map (measurable_envPull R 0).aemeasurable hsm).symm
    change C B = B
    dsimp only [B]
    rw [map_smul, map_sum]
    congr 1
    rw [← e.sum_comp (fun i ↦ C (A i))]
    exact Finset.sum_congr rfl fun i _ ↦ hC i
  have hscalar : IsScalarMatrix B := by
    apply isScalarMatrix_of_isSignFlipInvariant_of_isSwapInvariant
    · intro i
      simpa only [signFlipMatrix, Matrix.diagonal_transpose] using
        hconj (isSignedPermutationMatrix_signFlipMatrix i)
    · intro i j
      simpa only [Matrix.transpose_swap] using hconj (isSignedPermutationMatrix_swap i j)
  obtain ⟨b, hb⟩ := hscalar
  change (Nat.card I : ℝ)⁻¹ • ∑ᶠ i, A i = _
  rw [finsum_eq_sum_of_fintype]
  change B = _
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hmu : meanSlope M hs = b := by
    change (d : ℝ)⁻¹ * Matrix.trace ((Nat.card I : ℝ)⁻¹ • ∑ᶠ i, A i) = b
    rw [finsum_eq_sum_of_fintype]
    change (d : ℝ)⁻¹ * Matrix.trace B = b
    rw [hb, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp
  rw [hmu, hb]

end AnomalousScaling.FirstOrder
