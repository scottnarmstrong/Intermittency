module

public import AnomalousScaling.Frozen.Defs.cellMatrix
public import MatrixChaos.Frozen.Defs.frobNorm
import AnomalousScaling.Frozen.eq_cellMatrix_iff
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Exponents.Conventions.FaceLe.Entry
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-!
# (e.ex.face)(i), the upper bound `|𝔹| ≤ C_d 3^{m-n}` (08:25-29)

For `ν > 0` every cell matrix of `□_m` at scale `n` has `|𝔹 ξ| ≤ C_d 3^{m-n} |ξ|` and `|𝔹|_F ≤ C_d 3^{m-n}`, for every
environment: by `eq_cellMatrix_iff` `𝔹 ξ` is the mean gradient of the solution over the cell
(`exconv_cubeAverage_sub_le`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Finset
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ}

private theorem exconv_cell_subset {n m : ℤ} (hl : n + 2 ≤ m) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n (m - 2)) :
    cube ((3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n ⊆ openCubeSet (originCube d m) := by
  intro z hz
  rw [mem_cube_iff_norm_sub_lt] at hz
  have h1 : (3 : ℝ) ^ n ≤ 3 ^ (m - 2) := zpow_le_zpow_right₀ (by norm_num) (by lia)
  have h2 : (3 : ℝ) ^ (m - 2) * 9 = 3 ^ m := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
    field_simp
    norm_num
  have hn := (mem_openCubeSet_originCube_iff.1 hy)
  rw [mem_openCubeSet_originCube_iff]
  intro j
  have h3 := (abs_lt.1 ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (z - (3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) j).trans_lt hz))
  have := hn j
  simp only [Pi.sub_apply] at h3
  constructor <;> nlinarith [this.1, this.2, h3.1, h3.2]

/-- **(e.ex.face)(i), upper bound.** There is `C` depending only on `d` such that for `ν > 0`, every cell matrix
`𝔹 = 𝔹_y` of `□_m` at scale `n` (`n + 2 ≤ m`) and every environment, `|𝔹 ξ| ≤ C 3^{m-n} |ξ|` and
`|𝔹|_F ≤ C 3^{m-n}`. -/
theorem exconv_face_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν : ℝ} (hν : 0 < ν) {n m : ℤ} (hl : n + 2 ≤ m) {y : Fin d → ℤ}
      (hy : y - 0 ∈ cellIndex d n (m - 2)) (ω : ℤ → ShellField d),
      (∀ ξ : Vec d, vecNorm (matVecMul (cellMatrix hν hl hy ω) ξ) ≤ C * (3 : ℝ) ^ (m - n) * vecNorm ξ) ∧
      MatrixChaos.frobNorm (cellMatrix hν hl hy ω) ≤ C * (3 : ℝ) ^ (m - n) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  set K : ℝ := d * (1 + 2 * d) with hK
  refine ⟨d * K, by positivity, fun {ν} hν {n m} hl {y} hy ω ↦ ?_⟩
  have hxe : (3 : ℝ) ^ n • (fun i : Fin d ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = 0 := by
    funext i
    simp
  have hE : ∀ ξ : Vec d, matVecMul (cellMatrix hν hl hy ω) ξ = cubeAverage hν m 0 ω
      (cube ((3 : ℝ) ^ n • fun i ↦ (y i : ℝ)) n) ξ := fun ξ ↦ by
    have := (eq_cellMatrix_iff hν hl hy ω _).1 rfl ξ
    rwa [hxe] at this
  have hp : (1 : ℝ) ≤ 3 ^ (m - n) := one_le_zpow₀ (by norm_num) (by lia)
  have hunit : ∀ ξ : Vec d, vecNorm (matVecMul (cellMatrix hν hl hy ω) ξ) ≤ K * 3 ^ (m - n) * vecNorm ξ := by
    intro ξ
    have hξi : ∀ j, |ξ j| ≤ vecNorm ξ := fun j ↦ PiLp.norm_apply_le (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d)) j
    have hsum : ∑ j, |ξ j| ≤ d * vecNorm ξ :=
      (Finset.sum_le_sum fun j _ ↦ hξi j).trans_eq (by simp)
    have h3 : (3 : ℝ) ^ m / 3 ^ n = 3 ^ (m - n) := (zpow_sub₀ (by norm_num) _ _).symm
    have hy' : y ∈ cellIndex d n (m - 2) := by simpa using hy
    have hvn := vecNorm_nonneg ξ
    have hG : ∀ i, |matVecMul (cellMatrix hν hl hy ω) ξ i| ≤ (1 + 2 * d) * 3 ^ (m - n) * vecNorm ξ := fun i ↦ by
      have h := exconv_cubeAverage_sub_le hν (by lia : n ≤ m) ω (exconv_cell_subset hl hy') ξ i
      rw [← hE] at h
      have h' : 2 * ((∑ j, |ξ j|) * (3 : ℝ) ^ m) / 3 ^ n ≤ 2 * d * 3 ^ (m - n) * vecNorm ξ := by
        rw [show 2 * ((∑ j, |ξ j|) * (3 : ℝ) ^ m) / 3 ^ n = 2 * (∑ j, |ξ j|) * (3 ^ m / 3 ^ n) by ring, h3]
        nlinarith [mul_le_mul_of_nonneg_right hsum (zpow_pos (by norm_num : (0 : ℝ) < 3) (m - n)).le]
      have := abs_sub_abs_le_abs_sub (matVecMul (cellMatrix hν hl hy ω) ξ i) (ξ i)
      nlinarith [hξi i, abs_nonneg (ξ i), mul_le_mul_of_nonneg_right hp hvn]
    set G := matVecMul (cellMatrix hν hl hy ω) ξ
    have hs : vecNorm G ≤ ∑ i, |G i| := by
      refine (pow_le_pow_iff_left₀ (vecNorm_nonneg _) (sum_nonneg fun i _ ↦ abs_nonneg _) two_ne_zero).1 ?_
      rw [vecNorm_sq_eq_vecNormSq]
      change ∑ i, G i * G i ≤ _
      simp only [← abs_mul_abs_self (G _), ← sq]
      exact sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (G i)
    refine hs.trans ((sum_le_sum fun i _ ↦ hG i).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hK]
    ring
  refine ⟨fun ξ ↦ ?_, ?_⟩
  · refine (hunit ξ).trans ?_
    have : 0 ≤ K * 3 ^ (m - n) * vecNorm ξ :=
      mul_nonneg (mul_nonneg (by rw [hK]; positivity) (zpow_pos (by norm_num : (0 : ℝ) < 3) _).le)
        (vecNorm_nonneg ξ)
    nlinarith [mul_nonneg (sub_nonneg.2 hd1) this]
  · refine le_of_sq_le_sq (?_ : _ ^ 2 ≤ _ ^ 2) (by positivity)
    rw [MatrixChaos.frobNorm_sq_eq_sum_entries, sum_comm]
    have hc : ∀ c : Fin d, ∑ a, cellMatrix hν hl hy ω a c ^ 2 ≤ (K * 3 ^ (m - n)) ^ 2 := fun c ↦ by
      have he : vecNorm (Pi.single c (1 : ℝ) : Vec d) = 1 := by simp [vecNorm]
      have h := hunit (Pi.single c 1)
      rw [he, mul_one] at h
      have hv : vecNorm (matVecMul (cellMatrix hν hl hy ω) (Pi.single c 1)) ^ 2 =
          ∑ a, cellMatrix hν hl hy ω a c ^ 2 := by
        rw [vecNorm_sq_eq_vecNormSq]
        simp [vecNormSq, vecDot, matVecMul, pow_two, Pi.single_apply]
      rw [← hv]
      exact pow_le_pow_left₀ (vecNorm_nonneg _) h 2
    refine (sum_le_sum fun c _ ↦ hc c).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [sq_nonneg (K * 3 ^ (m - n)), mul_nonneg (sq_nonneg (K * (3 : ℝ) ^ (m - n))) (sub_nonneg.2 hd1)]

end IntermittentField
