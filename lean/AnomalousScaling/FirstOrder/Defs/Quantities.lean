module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.Defs.Seminorms
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Transport
import all AnomalousScaling.Prelim.HomogDet2.ZeroTrace

/-!
# The quantities of one cube in the first-order term

AZ §13 (`sections/13-first-order.tex:22-35`): for a cube `U = x + □_t`, the norm
`‖g‖_{L̲²(U)}`, the normalized energy `𝖾(U;v)`, the two sizes `𝖿(U;g)` and `𝗊(U;g)` of a
forcing, and the errors `ε(U;η)`, `ε^♭(U;η)` of a field, with `𝗊 ≤ 2σ⁻¹‖g‖` (`13:28`) and the
monotonicity of the errors in the index (`13:35`).

Throughout §13, `σ = σ̄_{L'}` is `AnomalousScaling.sigmaBar M L'`; here `σ` is a positive number. The
oscillation `M(U;v)` is `AnomalousScaling.cubeOscillation`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_nonneg)
open Homogenization.Book.Ch02 (vecNorm vecNorm_sq_eq_vecNormSq)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- `𝖾(U;v) = σ^{-1/2} ν^{1/2} ‖∇v‖_{L̲²(U)}`, as a function of `G = ∇v`, with the Euclidean
norm. -/
@[expose] noncomputable def foEnergy (σ ν : ℝ) (U : Set (Vec d)) (G : Vec d → Vec d) : ℝ :=
  (Real.sqrt σ)⁻¹ * (Real.sqrt ν * normalizedL2On U fun y ↦ vecNorm (G y))

/-- `𝖿(U;g) = σ⁻¹ 3^{st} 𝔥_s(g;U)` for the cube `U = x + □_t`. It is meaningful when
`𝔥_s(g;U) ≠ ∞`. -/
@[expose] noncomputable def foForcing (σ s : ℝ) (x : Vec d) (t : ℤ) (g : Vec d → Vec d) : ℝ :=
  σ⁻¹ * ((3 : ℝ) ^ (s * t) * (fracSeminorm s (cube x t) g).toReal)

/-- `𝗊(U;g) = σ⁻¹ 3^{-t/4} [g - (g)_U]_{B^{-1/4}_{2,2}(U)}` for the cube `U = x + □_t`. -/
@[expose] noncomputable def foNegForcing (σ : ℝ) (x : Vec d) (t : ℤ) (g : Vec d → Vec d) : ℝ :=
  σ⁻¹ * ((3 : ℝ) ^ (-(t : ℝ) / 4) *
    (besovNegSeminorm (1 / 4) 1 x t fun y ↦ g y - volumeAverageVec (cube x t) g).toReal)

/-- The error of index `t` of `U = x + □_l` in the field `η`:
`inf_H ℰ_t(U; η - H, σ)` over the constant antisymmetric matrices `H`. AZ's `ε(U;η)` is the
index `s/8`, and `ε^♭(U;η)` the index `1/16`. -/
@[expose] noncomputable def foError [NeZero d] (t σ : ℝ) (x : Vec d) (l : ℤ)
    (η : CoeffField d) : ℝ :=
  ⨅ H : {H : Mat d // matTranspose H = -H}, homogErrorS t 1 x l (fun y ↦ η y - H.1) σ

theorem foEnergy_nonneg (σ ν : ℝ) (U : Set (Vec d)) (G : Vec d → Vec d) :
    0 ≤ foEnergy σ ν U G :=
  mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _))

theorem foForcing_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (s : ℝ) (x : Vec d) (t : ℤ) (g : Vec d → Vec d) :
    0 ≤ foForcing σ s x t g :=
  mul_nonneg (inv_nonneg.2 hσ)
    (mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg)

theorem foNegForcing_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (x : Vec d) (t : ℤ) (g : Vec d → Vec d) :
    0 ≤ foNegForcing σ x t g :=
  mul_nonneg (inv_nonneg.2 hσ)
    (mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg)

/-! ### The errors -/

private theorem foError_bddBelow [NeZero d] {t : ℝ} (ht : 0 < t) (σ : ℝ) (x : Vec d) (l : ℤ)
    (η : CoeffField d) : BddBelow (Set.range fun H : {H : Mat d // matTranspose H = -H} ↦
      homogErrorS t 1 x l (fun y ↦ η y - H.1) σ) :=
  ⟨0, by rintro _ ⟨H, rfl⟩; exact homogErrorS_nonneg ht ..⟩

private instance foSkew_nonempty : Nonempty {H : Mat d // matTranspose H = -H} :=
  ⟨⟨0, by rw [neg_zero]; exact Matrix.transpose_zero⟩⟩

/-- The error is at most the error of any shifted field. -/
theorem foError_le [NeZero d] {t : ℝ} (ht : 0 < t) (σ : ℝ) (x : Vec d) (l : ℤ)
    (η : CoeffField d) {H : Mat d} (hH : matTranspose H = -H) :
    foError t σ x l η ≤ homogErrorS t 1 x l (fun y ↦ η y - H) σ :=
  ciInf_le (foError_bddBelow ht σ x l η) ⟨H, hH⟩

/-- A lower bound of all the shifted errors is a lower bound of the error. -/
theorem le_foError [NeZero d] {t σ : ℝ} {x : Vec d} {l : ℤ} {η : CoeffField d} {c : ℝ}
    (h : ∀ H : Mat d, matTranspose H = -H → c ≤ homogErrorS t 1 x l (fun y ↦ η y - H) σ) :
    c ≤ foError t σ x l η :=
  le_ciInf fun H ↦ h H.1 H.2

/-- A shift whose error is close to the infimum. -/
theorem exists_homogErrorS_lt_of_foError_lt [NeZero d] {t σ : ℝ} {x : Vec d} {l : ℤ}
    {η : CoeffField d} {c : ℝ} (h : foError t σ x l η < c) :
    ∃ H : Mat d, matTranspose H = -H ∧ homogErrorS t 1 x l (fun y ↦ η y - H) σ < c := by
  obtain ⟨H, hH⟩ := exists_lt_of_ciInf_lt h
  exact ⟨H.1, H.2, hH⟩

theorem foError_nonneg [NeZero d] {t : ℝ} (ht : 0 < t) (σ : ℝ) (x : Vec d) (l : ℤ)
    (η : CoeffField d) : 0 ≤ foError t σ x l η :=
  le_foError fun _ _ ↦ homogErrorS_nonneg ht ..

/-- **`13:35`**: the error decreases in the index; so `ε^♭ ≤ ε` when `s/8 ≤ 1/16`. -/
theorem foError_antitone [NeZero d] {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) (σ : ℝ) (x : Vec d)
    (l : ℤ) (η : CoeffField d) : foError u σ x l η ≤ foError t σ x l η :=
  le_foError fun _ hH ↦ (foError_le (ht.trans_le htu) σ x l η hH).trans
    (homogErrorS_antitone ht htu ..)

/-! ### The negative size of a forcing -/

/-- The variance is at most the second moment, on a set of finite measure. -/
theorem foVariance_le {U : Set (Vec d)} [IsFiniteMeasure (volume.restrict U)]
    (hU : (volume U).toReal ≠ 0) {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    ∫ y in U, (f y - volumeAverage U f) ^ 2 ≤ ∫ y in U, f y ^ 2 := by
  set c := volumeAverage U f with hc
  have h1 : Integrable f (volume.restrict U) := hf.integrable one_le_two
  have hI : ∫ y in U, f y = (volume U).toReal * c := by
    rw [hc, volumeAverage, mul_inv_cancel_left₀ hU]
  have h2 : ∫ y in U, (f y - c) ^ 2 = (∫ y in U, f y ^ 2) - (volume U).toReal * c ^ 2 := by
    have he : (fun y ↦ (f y - c) ^ 2) = fun y ↦ f y ^ 2 - 2 * c * f y + c ^ 2 :=
      funext fun y ↦ by ring
    have h3 : Integrable (fun y ↦ f y ^ 2 - 2 * c * f y) (volume.restrict U) :=
      hf.integrable_sq.sub (h1.const_mul _)
    rw [he, integral_add h3 (integrable_const _),
      integral_sub hf.integrable_sq (h1.const_mul _), integral_const_mul, hI, integral_const,
      measureReal_restrict_apply_univ, measureReal_def, smul_eq_mul]
    ring
  rw [h2]
  exact sub_le_self _ (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))

/-- Removing the mean does not increase `‖g‖_{L̲²(U)}`. -/
private theorem foAverage_sub_le {U : Set (Vec d)} [IsFiniteMeasure (volume.restrict U)]
    (hU : (volume U).toReal ≠ 0) {g : Vec d → Vec d} (hg : MemVectorL2 U g) :
    (volumeAverage U fun y ↦ vecNormSq (g y - volumeAverageVec U g)) ≤
      volumeAverage U fun y ↦ vecNormSq (g y) := by
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ENNReal.toReal_nonneg)
  have hsplit : ∀ F : Vec d → Vec d, MemVectorL2 U F →
      ∫ y in U, vecNormSq (F y) = ∑ i, ∫ y in U, F y i ^ 2 := fun F hF ↦ by
    simp only [vecNormSq, vecDot, ← sq]
    exact integral_finsetSum _ fun i _ ↦ (hF.eval i).integrable_sq
  have hg' : MemVectorL2 U fun y ↦ g y - volumeAverageVec U g :=
    MemLp.sub hg (memLp_const _)
  rw [hsplit _ hg', hsplit _ hg]
  exact Finset.sum_le_sum fun i _ ↦ foVariance_le hU (hg.eval i)

/-- **`13:28`**: `𝗊(U;g) ≤ 2σ⁻¹‖g‖_{L̲²(U)}`. -/
theorem foNegForcing_le [NeZero d] {σ : ℝ} (hσ : 0 < σ) (x : Vec d) (t : ℤ)
    {g : Vec d → Vec d} (hg : MemVectorL2 (cube x t) g) :
    foNegForcing σ x t g ≤ 2 * σ⁻¹ * normalizedL2On (cube x t) (fun y ↦ vecNorm (g y)) := by
  set F : Vec d → Vec d := fun y ↦ g y - volumeAverageVec (cube x t) g with hF
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hfin : IsFiniteMeasure (volume.restrict (cube x t)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top x t).ne
  have hvol : (volume (cube x t)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (volume_cube_pos x t).ne' (volume_cube_lt_top x t).ne).ne'
  have hFm : MemVectorL2 (rotCube (1 : Mat d) x t) F := by
    rw [compare_rotCube_one]
    exact MemLp.sub hg (memLp_const _)
  have hpull : rigidPullVec 1 x F = fun y ↦ F (y + x) := funext fun y ↦ by
    have h : ∀ v : Vec d, matVecMul (1 : Mat d) v = v := fun v ↦ Matrix.one_mulVec v
    have ht : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
    simp only [rigidPullVec, ht, h]
  have hF0 : MemVectorL2 (openCubeSet (originCube d t)) (rigidPullVec 1 x F) :=
    memVectorL2_rigidPullVec h1 hFm
  have havg : (volumeAverage (openCubeSet (originCube d t))
        fun y ↦ vecNormSq (rigidPullVec 1 x F y)) =
      volumeAverage (cube x t) fun y ↦ vecNormSq (F y) := by
    have h := volumeAverage_comp_rigid h1 x (cube x t) fun y ↦ vecNormSq (F y)
    have hpre := preimage_rigid_rotCube h1 x 0 t
    rw [add_zero, cube_zero_eq, compare_rotCube_one] at hpre
    have he : ∀ y : Vec d, matVecMul (1 : Mat d) (y + x) = y + x := fun y ↦ Matrix.one_mulVec _
    rw [hpre] at h
    simp only [he] at h
    rw [hpull]
    exact h
  have hB := besovNegSeminorm_sq_le_average (s := 1 / 4) (by norm_num) t hF0
  rw [besovNegSeminorm_rigidPullVec h1 _ x t hFm, havg] at hB
  set V := volumeAverage (cube x t) fun y ↦ vecNormSq (g y) with hV
  have hV0 : 0 ≤ V :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
  have hK : (1 - (3 : ℝ) ^ (-(2 * (1 / 4 : ℝ))))⁻¹ ≤ 4 := by
    have h : (3 : ℝ) ^ (-(2 * (1 / 4 : ℝ))) ≤ 3 / 4 := by
      rw [show -(2 * (1 / 4 : ℝ)) = -(1 / 2) by norm_num, Real.rpow_neg zero_le_three,
        ← Real.sqrt_eq_rpow, inv_le_comm₀ (Real.sqrt_pos.2 three_pos) (by norm_num)]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    rw [inv_le_comm₀ (by linarith only [h]) (by norm_num)]
    linarith only [h]
  have hsq : (3 : ℝ) ^ (2 * (1 / 4) * (t : ℝ)) = ((3 : ℝ) ^ ((t : ℝ) / 4)) ^ 2 := by
    rw [← Real.rpow_mul_natCast zero_le_three]
    congr 1
    push_cast
    ring
  have hB' : besovNegSeminorm (1 / 4) 1 x t F ≤
      ENNReal.ofReal (2 * (3 : ℝ) ^ ((t : ℝ) / 4) * Real.sqrt V) := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (hB.trans ?_)
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, mul_pow, Real.sq_sqrt hV0, hsq]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (mul_le_mul_of_nonneg_right
      (hK.trans_eq (by norm_num)) (sq_nonneg _)) (foAverage_sub_le hvol hg) ?_
      (mul_nonneg (by norm_num) (sq_nonneg _)))
    exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
  have hB'' := ENNReal.toReal_le_of_le_ofReal (by positivity) hB'
  have h3 : (3 : ℝ) ^ (-(t : ℝ) / 4) * (3 : ℝ) ^ ((t : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add three_pos, neg_div, neg_add_cancel, Real.rpow_zero]
  calc foNegForcing σ x t g
      ≤ σ⁻¹ * ((3 : ℝ) ^ (-(t : ℝ) / 4) * (2 * (3 : ℝ) ^ ((t : ℝ) / 4) * Real.sqrt V)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB''
          (Real.rpow_nonneg zero_le_three _)) (inv_nonneg.2 hσ.le)
    _ = 2 * σ⁻¹ * normalizedL2On (cube x t) (fun y ↦ vecNorm (g y)) := by
        simp only [normalizedL2On, vecNorm_sq_eq_vecNormSq, ← hV]
        linear_combination (2 * σ⁻¹ * Real.sqrt V) * h3

end AnomalousScaling.FirstOrder
