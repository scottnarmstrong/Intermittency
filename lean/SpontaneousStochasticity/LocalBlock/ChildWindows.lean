module

public import SpontaneousStochasticity.LocalBlock.CellAssignment
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Child windows relative to the parent and to the good energy patches -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization

/-- Each child assigned to a parent sits inside the core where the
parent Hessian bound is used. -/
theorem localBlock_childCore_subset {d M : ℕ} {a l : Fin d → ℤ}
    (j k1 : ℤ) (hk1 : 2 ≤ k1)
    (hM : 2 * (M : ℝ) + 1 = (3 : ℝ) ^ (k1 + 1))
    (hl : l ∈ localBlock_childIndices M a) :
    let n1 := j + k1
    let y : Vec d := (3 : ℝ) ^ (j - 1) • fun i => (l i : ℝ)
    let z : Vec d := (3 : ℝ) ^ n1 • fun i => (a i : ℝ)
    openCube y ((3 : ℝ) ^ (j + 2)) ⊆ openCube z ((3 : ℝ) ^ (n1 + 2)) := by
  intro n1 y z x hx
  let B := (3 : ℝ) ^ n1
  let b := (3 : ℝ) ^ (j - 1)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  have he : b * (2 * (M : ℝ) + 1) = B := by
    rw [hM]
    dsimp only [b, B, n1]
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  have hsmall : (3 : ℝ) ^ (j + 2) ≤ B :=
    zpow_le_zpow_right₀ (by norm_num) (by dsimp only [n1]; omega)
  have hlarge : (3 : ℝ) ^ (n1 + 2) = 9 * B := by
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num [B]
    ring
  apply Set.mem_pi.2
  intro i hi
  have hh := localBlock_mem_childIndices.mp hl i
  have hzlo := mul_le_mul_of_nonneg_left hh.1 hb.le
  have hzhi := mul_lt_mul_of_pos_left hh.2 hb
  have hyi : z i - B / 2 ≤ y i ∧ y i < z i + B / 2 := by
    change B * (a i : ℝ) - B / 2 ≤ b * (l i : ℝ) ∧ b * (l i : ℝ) < B * (a i : ℝ) + B / 2
    rw [mul_sub, ← mul_assoc, ← mul_div_assoc, he] at hzlo
    rw [mul_add, ← mul_assoc, ← mul_div_assoc, he] at hzhi
    exact ⟨hzlo, hzhi⟩
  have hxi := Set.mem_pi.1 hx i hi
  change y i - (3 : ℝ) ^ (j + 2) / 2 < x i ∧ x i < y i + (3 : ℝ) ^ (j + 2) / 2 at hxi
  change z i - (3 : ℝ) ^ (n1 + 2) / 2 < x i ∧ x i < z i + (3 : ℝ) ^ (n1 + 2) / 2
  rw [hlarge]
  exact ⟨by linarith only [hyi.1, hxi.1, hsmall, hB], by linarith only [hyi.2, hxi.2, hsmall, hB]⟩

private noncomputable def localBlock_patchShift (i : Fin 3) : ℝ :=
  if i = 0 then -3 / 4 else if i = 1 then 0 else 3 / 4

private theorem localBlock_patchShift_abs (i : Fin 3) : |localBlock_patchShift i| ≤ 3 / 4 := by
  fin_cases i <;> norm_num [localBlock_patchShift]

/-- Every fine ellipticity window meeting a child is covered by the same
(3^d) child-scale patches. The triple of each patch fits inside the
child Dirichlet cube. -/
theorem localBlock_childEnergyPatches {d : ℕ} (m k : ℤ) (hk : 2 ≤ k) (z : Vec d) :
    ∃ a : (Fin d → Fin 3) → Vec d,
      (∀ i, openCube (a i) ((3 : ℝ) ^ (m + k + 1)) ⊆ openCube z ((3 : ℝ) ^ (m + k + 2))) ∧
      ∀ y : Vec d,
        (openCube y ((3 : ℝ) ^ m) ∩ openCube z ((3 : ℝ) ^ (m + k))).Nonempty →
        openCube y ((3 : ℝ) ^ (m + 2)) ⊆ ⋃ i, openCube (a i) ((3 : ℝ) ^ (m + k)) := by
  let b := (3 : ℝ) ^ (m + k)
  let t := (3 : ℝ) ^ m
  have hb : 0 < b := by dsimp [b]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have htb : 9 * t ≤ b := by
    dsimp only [b, t]
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm 9]
    apply mul_le_mul_of_nonneg_left _ ht.le
    exact (show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num).le.trans
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hk)
  let a (l : Fin d → Fin 3) : Vec d := fun i => z i + b * localBlock_patchShift (l i)
  have hB : (3 : ℝ) ^ (m + k + 2) = 9 * b := by
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num [b]
    ring
  have hT : (3 : ℝ) ^ (m + 2) = 9 * t := by
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num [t]
    ring
  refine ⟨a, ?_, ?_⟩
  · intro l x hx
    apply Set.mem_pi.2
    intro i hi
    have hxi := Set.mem_pi.1 hx i hi
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)] at hxi
    change z i + b * localBlock_patchShift (l i) - b * 3 / 2 < x i ∧
      x i < z i + b * localBlock_patchShift (l i) + b * 3 / 2 at hxi
    change z i - (3 : ℝ) ^ (m + k + 2) / 2 < x i ∧ x i < z i + (3 : ℝ) ^ (m + k + 2) / 2
    rw [hB]
    have hL := mul_le_mul_of_nonneg_left (abs_le.mp (localBlock_patchShift_abs (l i))).1 hb.le
    have hU := mul_le_mul_of_nonneg_left (abs_le.mp (localBlock_patchShift_abs (l i))).2 hb.le
    exact ⟨by linarith only [hxi.1, hL, hb], by linarith only [hxi.2, hU, hb]⟩
  · rintro y ⟨w, hwy, hwz⟩ x hxy
    have hh (i : Fin d) : z i - 5 * b / 4 < x i ∧ x i < z i + 5 * b / 4 := by
      have hw₁ := Set.mem_pi.1 hwy i (Set.mem_univ _)
      have hw₂ := Set.mem_pi.1 hwz i (Set.mem_univ _)
      have hx := Set.mem_pi.1 hxy i (Set.mem_univ _)
      change y i - t / 2 < w i ∧ w i < y i + t / 2 at hw₁
      change z i - b / 2 < w i ∧ w i < z i + b / 2 at hw₂
      change y i - (3 : ℝ) ^ (m + 2) / 2 < x i ∧ x i < y i + (3 : ℝ) ^ (m + 2) / 2 at hx
      rw [hT] at hx
      exact ⟨by linarith only [hw₁.2, hw₂.1, hx.1, htb, hb],
        by linarith only [hw₁.1, hw₂.2, hx.2, htb, hb]⟩
    let l (i : Fin d) : Fin 3 := if x i - z i < -b / 4 then 0 else if x i - z i ≤ b / 4 then 1 else 2
    refine Set.mem_iUnion.2 ⟨l, Set.mem_pi.2 (fun i _ => ?_)⟩
    change z i + b * localBlock_patchShift (l i) - b / 2 < x i ∧
      x i < z i + b * localBlock_patchShift (l i) + b / 2
    unfold l
    split_ifs with h₀ h₁ <;> norm_num [localBlock_patchShift] <;> constructor <;>
      linarith [(hh i).1, (hh i).2]

end SpontaneousStochasticity.LocalBlock
