module

public import IntermittentField.Inviscid.Cells.Diff
public import IntermittentField.Inviscid.Scaling.Average
import AnomalousScaling.TwoLevel.Defs.Box

/-!
# Scaling of the inviscid cell matrices (07:302-307)

If `3^{-k} u⁰_{m+k}[ξ](3^k y; ω) = u⁰_m[ξ](y; ω')` on `□̄_m`, then `𝔹^{(m+k,0)}_{3^k Q}(ω) = 𝔹^{(m,0)}_Q(ω')` for
every cell `Q ⊆ □_m`: the faces and the averages dilate.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form SpontaneousStochasticity
open scoped Pointwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem ivcells_smul_cube (c : Vec d) (n k : ℤ) :
    (3 : ℝ) ^ k • cube c n = cube ((3 : ℝ) ^ k • c) (n + k) := by
  have hk : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos (by norm_num) k
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hk.ne', TwoLevel.chain_cube_eq_pi, TwoLevel.chain_cube_eq_pi]
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo, Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun i ↦ ?_
  rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  set t : ℝ := (3 : ℝ) ^ k with ht
  set a : ℝ := (3 : ℝ) ^ n with ha
  have e1 : t⁻¹ * (t * c i - a * t / 2) = c i - a / 2 := by field_simp
  have e2 : t⁻¹ * (t * c i + a * t / 2) = c i + a / 2 := by field_simp
  have e3 : t * (t⁻¹ * x i) = x i := mul_inv_cancel_left₀ hk.ne' _
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := mul_lt_mul_of_pos_left h1 hk
    have h2' := mul_lt_mul_of_pos_left h2 hk
    rw [e3] at h1' h2'
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have h1' := mul_lt_mul_of_pos_left h1 (inv_pos.2 hk)
    have h2' := mul_lt_mul_of_pos_left h2 (inv_pos.2 hk)
    rw [e1] at h1'
    rw [e2] at h2'
    constructor <;> linarith

omit [NeZero d] in
theorem ivcells_update_smul (r : ℝ) (x : Vec d) (i : Fin d) (s : ℝ) :
    Function.update (r • x) i (r * s) = r • Function.update x i s := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem ivcells_cellMatrix_scale {ω ω' : ℤ → ShellField d} {m k n : ℤ} {c : Vec d}
    (hsc : ∀ ξ : Vec d, ∀ y ∈ closure (cube (0 : Vec d) m),
      ((3 : ℝ) ^ k)⁻¹ * inviscidSolution (m + k) ξ ω ((3 : ℝ) ^ k • y) = inviscidSolution m ξ ω' y)
    (hQ : cube c n ⊆ cube 0 m) :
    inviscidCellMatrix (m + k) ((3 : ℝ) ^ k • c) (n + k) ω = inviscidCellMatrix m c n ω' := by
  have hr : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos (by norm_num) k
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hQm : MeasurableSet (cube c n) := (cube_isDomain c n).1.measurableSet
  ext i j
  have hmem := ivcells_update_mem_closure hQ i
  simp only [inviscidCellMatrix, Matrix.of_apply]
  rw [← ivcells_smul_cube, ivscale_volumeAverage hr]
  have hu : ∀ y ∈ closure (cube (0 : Vec d) m), inviscidSolution (m + k) (Pi.single j 1) ω ((3 : ℝ) ^ k • y) =
      (3 : ℝ) ^ k * inviscidSolution m (Pi.single j 1) ω' y := fun y hy ↦ by
    rw [← hsc _ y hy, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have e1 : ((3 : ℝ) ^ k • c) i + (3 : ℝ) ^ (n + k) / 2 = (3 : ℝ) ^ k * (c i + (3 : ℝ) ^ n / 2) := by
    simp only [Pi.smul_apply, smul_eq_mul, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]; ring
  have e2 : ((3 : ℝ) ^ k • c) i - (3 : ℝ) ^ (n + k) / 2 = (3 : ℝ) ^ k * (c i - (3 : ℝ) ^ n / 2) := by
    simp only [Pi.smul_apply, smul_eq_mul, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]; ring
  have hv : volumeAverage (cube c n) (fun x ↦ inviscidSolution (m + k) (Pi.single j 1) ω
        (Function.update ((3 : ℝ) ^ k • x) i (((3 : ℝ) ^ k • c) i + (3 : ℝ) ^ (n + k) / 2)) -
      inviscidSolution (m + k) (Pi.single j 1) ω
        (Function.update ((3 : ℝ) ^ k • x) i (((3 : ℝ) ^ k • c) i - (3 : ℝ) ^ (n + k) / 2))) =
      (3 : ℝ) ^ k * volumeAverage (cube c n) (fun x ↦ inviscidSolution m (Pi.single j 1) ω'
        (Function.update x i (c i + (3 : ℝ) ^ n / 2)) -
        inviscidSolution m (Pi.single j 1) ω' (Function.update x i (c i - (3 : ℝ) ^ n / 2))) := by
    unfold volumeAverage
    rw [setIntegral_congr_fun hQm (g := fun x ↦ (3 : ℝ) ^ k * (inviscidSolution m (Pi.single j 1) ω'
        (Function.update x i (c i + (3 : ℝ) ^ n / 2)) -
        inviscidSolution m (Pi.single j 1) ω' (Function.update x i (c i - (3 : ℝ) ^ n / 2)))) fun x hx ↦ ?_,
      integral_const_mul]
    · ring
    · simp only
      rw [e1, e2, ivcells_update_smul, ivcells_update_smul,
        hu _ (hmem x hx _ ⟨by linarith, le_rfl⟩), hu _ (hmem x hx _ ⟨le_rfl, by linarith⟩)]
      ring
  rw [hv, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), mul_inv]
  field_simp

end IntermittentField
