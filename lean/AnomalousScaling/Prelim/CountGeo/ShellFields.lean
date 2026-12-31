module

public import AnomalousScaling.Prelim.CountGeo.Family
public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Frozen.Defs.coeffField
public import Algsuperdiff.Assumptions.ShellField.J2Observable
import Algsuperdiff.Section3.Cutoff.Limit
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty

/-!
# The field `K` and the matrix `H_Q` on a Whitney cube

AZ, proof of Lemma `l.pre.count`, Step 2 (`sections/05-preliminaries.tex:255-259`): on a cube `Q`,
`ã = a_m - (k_m - k_l)_U = a_{l'-2} + K - (K)_Q + H_Q` (off the exceptional set), with
`K = ∑_{k=l'-1}^m j_k`; `K` is a skew field of class `W^{2,∞}`, `H_Q` is a skew matrix, and `|H_Q|`
is bounded by the shells on `U`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixNorm matrixOperatorNorm matrixNorm_eq_matrixOperatorNorm
  vecNorm)
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

/-- `K = ∑_{k=l'-1}^m j_k`. -/
@[expose] def countK (ω : ℤ → ShellField d) (l' m : ℤ) : Vec d → Mat d :=
  fun z ↦ ∑ k ∈ Finset.Ioc (l' - 2) m, ω k z

/-- `H_Q = ∑_{k=l'-1}^{l} (j_k)_Q + ∑_{k=l+1}^m ((j_k)_Q - (j_k)_U)`. -/
@[expose] noncomputable def countH (ω : ℤ → ShellField d) (Q U : Set (Vec d)) (l' l m : ℤ) :
    Mat d :=
  ∑ k ∈ Finset.Ioc (l' - 2) l, volumeAverageMat Q (fun z ↦ ω k z) +
    ∑ k ∈ Finset.Ioc l m,
      (volumeAverageMat Q (fun z ↦ ω k z) - volumeAverageMat U (fun z ↦ ω k z))

/-! ### Averages over cubes -/

/-- The Euclidean operator of a matrix, linearly: `|A| = ‖countOpCLM d A‖`. -/
@[expose] noncomputable def countOpCLM (d : ℕ) :
    Mat d →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A
      map_add' := map_add _
      map_smul' := fun c A ↦ map_smul _ c A }

theorem matrixOperatorNorm_eq_norm_countOpCLM (A : Mat d) :
    matrixOperatorNorm A = ‖countOpCLM d A‖ := rfl

theorem volume_cube (c : Vec d) (l : ℤ) :
    (volume (cube c l)).toReal = cubeVolume (originCube d l) := by
  rw [cube, measure_vadd, volume_openCubeSet_toReal]

theorem integrableOn_shell (j : ShellField d) (c : Vec d) (l : ℤ) :
    IntegrableOn (fun z ↦ j z) (cube c l) volume := by
  have hb : Bornology.IsBounded (cube c l) :=
    (Metric.isBounded_ball (x := c) (r := (3 : ℝ) ^ l / 2)).subset fun y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      exact mem_cube_iff_norm_sub_lt.1 hy
  exact (j.1.1.continuous.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
    subset_closure

theorem volumeAverageMat_eq_smul_integral {U : Set (Vec d)} {f : Vec d → Mat d}
    (hf : IntegrableOn f U volume) :
    volumeAverageMat U f = (volume U).toReal⁻¹ • ∫ x in U, f x := by
  funext i j
  have h := ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).integral_comp_comm hf
  change (volume U).toReal⁻¹ * ∫ x in U, f x i j = (volume U).toReal⁻¹ * (∫ x in U, f x) i j
  exact congrArg _ h

/-- If `|f - A| ≤ M` on a cube then `|(f)_U - A| ≤ M`. -/
theorem matrixOperatorNorm_average_sub_le {c : Vec d} {l : ℤ} {f : Vec d → Mat d}
    (hf : IntegrableOn f (cube c l) volume) (A : Mat d) {M : ℝ}
    (h : ∀ x ∈ cube c l, matrixOperatorNorm (f x - A) ≤ M) :
    matrixOperatorNorm (volumeAverageMat (cube c l) f - A) ≤ M := by
  have hv : 0 < (volume (cube c l)).toReal := by
    rw [volume_cube]
    exact cubeVolume_pos _
  have : IsFiniteMeasure (volume.restrict (cube c l)) :=
    isFiniteMeasure_restrict.2 fun htop ↦ by simp [htop] at hv
  set L := countOpCLM d with hL
  have hLn : ∀ B : Mat d, matrixOperatorNorm B = ‖L B‖ := matrixOperatorNorm_eq_norm_countOpCLM
  have hg : IntegrableOn (fun x ↦ f x - A) (cube c l) volume := hf.sub (integrable_const A)
  have havg : volumeAverageMat (cube c l) f - A =
      (volume (cube c l)).toReal⁻¹ • ∫ x in cube c l, (f x - A) := by
    rw [integral_sub hf (integrable_const A), setIntegral_const, smul_sub, measureReal_def,
      inv_smul_smul₀ hv.ne', volumeAverageMat_eq_smul_integral hf]
  have hint : ‖∫ x in cube c l, L (f x - A)‖ ≤ M * (volume (cube c l)).toReal :=
    norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.2 fun htop ↦ by simp [htop] at hv)
      fun x hx ↦ h x hx
  have hcomm := L.integral_comp_comm hg
  replace hint := (congrArg norm hcomm).symm.trans_le hint
  rw [hLn, havg, map_smul, norm_smul, norm_inv, Real.norm_of_nonneg hv.le, inv_mul_le_iff₀ hv,
    mul_comm]
  exact hint

/-- The oscillation of a shell between two points of a cube of scale `l`. -/
theorem matrixOperatorNorm_shell_sub_le (j : ShellField d) {c : Vec d} {l : ℤ} {M : ℝ}
    (hM : ∀ z ∈ cube c l, ShellField.matrixDerivativeNorm (ShellField.deriv j z) ≤ M)
    {v w : Vec d} (hv : v ∈ cube c l) (hw : w ∈ cube c l) :
    matrixOperatorNorm (j v - j w) ≤ M * (Real.sqrt d * (3 : ℝ) ^ l) := by
  have hM0 : 0 ≤ M := (ShellField.matrixDerivativeNorm_nonneg _).trans (hM v hv)
  have hconv : Convex ℝ (cube c l) := by
    have h : cube c l = Metric.ball c ((3 : ℝ) ^ l / 2) := by
      ext y
      rw [Metric.mem_ball, dist_eq_norm, mem_cube_iff_norm_sub_lt]
    rw [h]
    exact convex_ball _ _
  set L := countOpCLM d with hL
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, w + t • (v - w) ∈ cube c l := fun t ht ↦
    hconv.add_smul_sub_mem hw hv ht
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ ↦ L (j (w + t • (v - w))))
      (L (ShellField.deriv j (w + t • (v - w)) (v - w))) (Set.Icc (0 : ℝ) 1) t := fun t _ ↦ by
    have hpath : HasDerivAt (fun s : ℝ ↦ w + s • (v - w)) (v - w) t := by
      simpa using ((hasDerivAt_id t).smul_const (v - w)).const_add w
    exact (L.hasFDerivAt.comp_hasDerivAt t
      ((j.hasFDerivAt _).comp_hasDerivAt t hpath)).hasDerivWithinAt
  have hnorm : vecNorm (v - w) ≤ Real.sqrt d * (3 : ℝ) ^ l := by
    have h : ∀ u ∈ cube c l, vecNorm (u - c) ≤ Real.sqrt d * ((3 : ℝ) ^ l / 2) := fun u hu ↦ by
      rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hu
      exact Provider.Stream.vecNorm_le_of_mem_openCubeSet_originCube hu
    have htri : vecNorm (v - w) ≤ vecNorm (v - c) + vecNorm (w - c) := by
      have := norm_sub_le (WithLp.toLp 2 (v - c)) (WithLp.toLp 2 (w - c))
      rwa [← WithLp.toLp_sub, sub_sub_sub_cancel_right] at this
    linarith only [htri, h v hv, h w hw]
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖L (ShellField.deriv j (w + t • (v - w)) (v - w))‖ ≤ M * (Real.sqrt d * (3 : ℝ) ^ l) :=
    fun t ht ↦
      (Provider.Stream.matrixOperatorNorm_apply_le_matrixDerivativeNorm_mul_vecNorm _ _).trans
        (mul_le_mul (hM _ (hmem t ⟨ht.1, ht.2.le⟩)) hnorm
          (Homogenization.Book.Ch02.vecNorm_nonneg _) hM0)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h
  rwa [← map_sub] at h

/-! ### The identity for `ã` -/

/-- **`05:255-258`**: off the exceptional set,
`a_m - (k_m - k_l)_U = a_{l'-2} + K - (K)_Q + H_Q`. -/
theorem coeffField_sub_average_eq {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω) (ν : ℝ)
    {l' l m : ℤ} (hl' : l' - 2 ≤ l) (hlm : l ≤ m) (c y : Vec d) (k k' : ℤ) (z : Vec d) :
    coeffField ν m ω z -
        volumeAverageMat (cube c k) (fun w ↦ coeffField ν m ω w - coeffField ν l ω w) =
      coeffField ν (l' - 2) ω z +
        (countK ω l' m z - volumeAverageMat (cube y k') (countK ω l' m)) +
        countH ω (cube y k') (cube c k) l' l m := by
  classical
  have hdiff : ∀ {n n' : ℤ}, n ≤ n' → ∀ w : Vec d,
      coeffField ν n' ω w - coeffField ν n ω w = ∑ i ∈ Finset.Ioc n n', ω i w := by
    intro n n' hn w
    simp only [coeffField, dite_eq_left hω, Cutoff.coefficientCutoff_apply,
      add_sub_add_left_eq_sub]
    rw [Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, hω⟩ hn,
      Cutoff.finiteShellIncrement_apply]
    rfl
  have havg : ∀ (s : Finset ℤ) (c : Vec d) (k : ℤ),
      volumeAverageMat (cube c k) (fun w ↦ ∑ i ∈ s, ω i w) =
        ∑ i ∈ s, volumeAverageMat (cube c k) (fun w ↦ ω i w) := fun s c k ↦ by
    funext a b
    have hint : ∀ i ∈ s, IntegrableOn (fun w ↦ ω i w a b) (cube c k) volume := fun i _ ↦
      (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.integrable_comp
        (integrableOn_shell (ω i) c k)
    simp only [Matrix.sum_apply, volumeAverageMat, volumeAverage]
    rw [integral_finsetSum s hint, Finset.mul_sum]
  have hsplit : ∀ f : ℤ → Mat d, ∑ i ∈ Finset.Ioc (l' - 2) m, f i =
      ∑ i ∈ Finset.Ioc (l' - 2) l, f i + ∑ i ∈ Finset.Ioc l m, f i := fun f ↦ by
    rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc hl' hlm]
  have hm : coeffField ν m ω z = coeffField ν (l' - 2) ω z + countK ω l' m z := by
    rw [countK, ← hdiff (hl'.trans hlm)]
    abel
  have hKavg : volumeAverageMat (cube y k') (countK ω l' m) =
      ∑ i ∈ Finset.Ioc (l' - 2) m, volumeAverageMat (cube y k') (fun w ↦ ω i w) := havg _ _ _
  rw [hm, show (fun w ↦ coeffField ν m ω w - coeffField ν l ω w) =
      fun w ↦ ∑ i ∈ Finset.Ioc l m, ω i w from funext (hdiff hlm), havg, hKavg, countH,
    Finset.sum_sub_distrib, hsplit]
  abel

/-! ### Skewness, regularity and the size of `H_Q` -/

/-- `K ∈ W^{2,∞}` is skew on every cube. -/
theorem isSkewW2Infty_countK (ω : ℤ → ShellField d) (l' m : ℤ) (y : Vec d) (k : ℤ) :
    IsSkewW2Infty (cube y k) (countK ω l' m) := by
  have hD : ∀ z : Vec d, HasFDerivAt (countK ω l' m)
      (∑ i ∈ Finset.Ioc (l' - 2) m, ShellField.deriv (ω i) z) z := fun z ↦
    HasFDerivAt.fun_sum fun i _ ↦ (ω i).hasFDerivAt z
  refine ⟨fun z _ ↦ ?_, fun z _ ↦ (hD z).differentiableAt, ?_⟩
  · change Matrix.transpose (∑ i ∈ Finset.Ioc (l' - 2) m, ω i z) = -_
    rw [Matrix.transpose_sum, countK, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext a b
    exact (ω i).2.2.2 z b a
  · have hc1 : ContDiff ℝ 1 (fderiv ℝ (countK ω l' m)) := by
      rw [show fderiv ℝ (countK ω l' m) =
          fun z ↦ ∑ i ∈ Finset.Ioc (l' - 2) m, ShellField.deriv (ω i) z from
        funext fun z ↦ (hD z).fderiv]
      exact ContDiff.sum fun i _ ↦ (ω i).contDiff_deriv
    obtain ⟨L, hL⟩ := hc1.contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_closedBall y ((3 : ℝ) ^ k / 2)) (isCompact_closedBall _ _)
    refine ⟨L, hL.mono fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (mem_cube_iff_norm_sub_lt.1 hz).le

/-- `H_Q` is a skew matrix. -/
theorem matTranspose_countH (ω : ℤ → ShellField d) (Q U : Set (Vec d)) (l' l m : ℤ) :
    matTranspose (countH ω Q U l' l m) = -countH ω Q U l' l m := by
  have havg : ∀ (V : Set (Vec d)) (k : ℤ),
      Matrix.transpose (volumeAverageMat V fun z ↦ ω k z) =
        -volumeAverageMat V fun z ↦ ω k z := fun V k ↦ by
    funext i j
    change volumeAverage V (fun z ↦ ω k z j i) = -volumeAverage V (fun z ↦ ω k z i j)
    rw [volumeAverage, volumeAverage, ← mul_neg, ← integral_neg]
    exact congrArg _ (integral_congr_ae (.of_forall fun z ↦ (ω k).2.2.2 z j i))
  change Matrix.transpose _ = -_
  simp only [countH, Matrix.transpose_add, Matrix.transpose_sum, Matrix.transpose_sub, havg,
    neg_add, ← Finset.sum_neg_distrib, neg_sub_neg, neg_sub]

/-- **`05:259`**: `|H_Q|` is at most the sum of `sup_U |j_k|` over `k ∈ [l'-1, l]` and of
`√d 3^l sup_U |∇j_k|` over `k ∈ (l, m]`, for `Q ⊆ U` of scales `k'` and `l`. -/
theorem matrixNorm_countH_le (ω : ℤ → ShellField d) {y c : Vec d} {k' l' l m : ℤ}
    (hQU : cube y k' ⊆ cube c l) {A B : ℤ → ℝ}
    (hA : ∀ k, ∀ z ∈ cube c l, matrixOperatorNorm (ω k z) ≤ A k)
    (hB : ∀ k, ∀ z ∈ cube c l, ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) z) ≤ B k) :
    matrixNorm (countH ω (cube y k') (cube c l) l' l m) ≤
      ∑ k ∈ Finset.Ioc (l' - 2) l, A k +
        ∑ k ∈ Finset.Ioc l m, B k * (Real.sqrt d * (3 : ℝ) ^ l) := by
  have hLn : ∀ M : Mat d, matrixOperatorNorm M = ‖countOpCLM d M‖ :=
    matrixOperatorNorm_eq_norm_countOpCLM
  rw [matrixNorm_eq_matrixOperatorNorm, hLn, countH, map_add, map_sum, map_sum]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k _ ↦ ?_)) ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k _ ↦ ?_)))
  · have h := matrixOperatorNorm_average_sub_le (integrableOn_shell (ω k) y k') 0
      (M := A k) fun z hz ↦ by
        rw [sub_zero]
        exact hA k z (hQU hz)
    rwa [sub_zero, hLn] at h
  · rw [← hLn]
    have hsymm : ∀ M N : Mat d, matrixOperatorNorm (M - N) = matrixOperatorNorm (N - M) :=
      fun M N ↦ by rw [hLn, hLn, ← neg_sub, map_neg, norm_neg]
    have h := matrixOperatorNorm_average_sub_le (integrableOn_shell (ω k) c l)
      (volumeAverageMat (cube y k') (fun z ↦ ω k z))
      (M := B k * (Real.sqrt d * (3 : ℝ) ^ l)) fun v hv ↦ by
        rw [hsymm]
        exact matrixOperatorNorm_average_sub_le (integrableOn_shell (ω k) y k') _ fun z hz ↦
          matrixOperatorNorm_shell_sub_le (ω k) (hB k) (hQU hz) hv
    rwa [hsymm] at h

end AnomalousScaling
