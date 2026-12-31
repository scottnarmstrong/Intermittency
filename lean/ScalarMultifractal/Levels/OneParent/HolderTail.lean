module

public import ScalarMultifractal.Levels.OneParent.Energy
public import ScalarMultifractal.Levels.Parent.GlobalTests
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.Weighted.Base.CellFlux
import Mathlib.Algebra.BigOperators.Pi

/-!
# The mean gradients in small cells

Source: `sections/07-levels.tex:109` (proof of Proposition 7.5, Step 3: "For `i > β₃ m`, `|(∇u)_{G'}| ≤ C ℓ(G')^{-1}
osc u ≤ C 3^{β₂ m} 3^{(i-n')/2}` by the Hölder test"). The solutions are linear in the slope, so the Hölder test for
the coordinate slopes gives the bound for every unit slope.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open ScalarMultifractal.Levels.Parent

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ} [NeZero d]

/-- The Hölder test for every unit slope. -/
private theorem exists_holder_representative {M : ABKModel d} {β₂ : ℝ} {m : ℕ} {ω : ℤ → ShellField d} (h : HolderTest M β₂ m ω) {ξ : Vec d}
    (hξ : vecNorm ξ = 1) : ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (cube (0 : Vec d) 0)] ivlim_sol 0 ξ ω ⟨M.nu, M.nu_pos⟩ ∧
      HalfHolderOn (d * (3 : ℝ) ^ (β₂ * m)) v (closure (cube 0 0)) := by
  classical
  choose v hv hvc hvh using h
  have h0 : ivlim_sol 0 (0 : Vec d) ω ⟨M.nu, M.nu_pos⟩ =ᵐ[volume.restrict (cube (0 : Vec d) 0)] 0 := by
    have h1 := ivlim_sol_comb 0 ω ⟨M.nu, M.nu_pos⟩ 0 0 (0 : Vec d) 0
    simp only [zero_smul, add_zero, zero_mul] at h1
    exact h1
  have key (s : Finset (Fin d)) : (fun x ↦ ∑ a ∈ s, ξ a * v a x) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      ivlim_sol 0 (∑ a ∈ s, ξ a • (Pi.single a 1 : Vec d)) ω ⟨M.nu, M.nu_pos⟩ := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact h0.symm
    | insert a s ha ih =>
      have h1 := ivlim_sol_comb 0 ω ⟨M.nu, M.nu_pos⟩ (ξ a) 1 (Pi.single a 1 : Vec d) (∑ a ∈ s, ξ a • (Pi.single a 1 : Vec d))
      rw [one_smul] at h1
      rw [Finset.sum_insert ha]
      filter_upwards [h1, ih, hv a] with x hx1 hx2 hx3
      rw [hx1, Finset.sum_insert ha, hx2, hx3, one_mul]
  refine ⟨fun x ↦ ∑ a, ξ a * v a x, ?_, fun q hq ↦ ?_⟩
  · have h1 := key Finset.univ
    have e : ∑ a, ξ a • (Pi.single a 1 : Vec d) = ξ := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    rwa [e] at h1
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]))
    rw [← mul_sub, abs_mul]
    have h1 : |ξ a| ≤ 1 := (PiLp.norm_apply_le (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d)) a).trans_eq hξ
    exact (mul_le_mul h1 (hvh a q hq) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

omit [NeZero d] in
private theorem euclideanDist_le_dim (x y : Vec d) : euclideanDist x y ≤ d * ‖x - y‖ := by
  have h : euclideanDist x y = vecNorm (x - y) := by
    change Real.sqrt (vecNormSq (x - y)) = _
    rw [← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)]
  rw [h]
  exact (TwoLevel.chain_vecNorm_le_sum (x - y)).trans ((Finset.sum_le_sum fun a _ ↦ norm_le_pi_norm (x - y) a).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))

/-- **The mean gradients in small cells.** -/
theorem vecNorm_volumeAverageVec_grad_le {M : ABKModel d} {β₂ : ℝ} {m : ℕ} {ω : ℤ → ShellField d} (h : HolderTest M β₂ m ω) {ξ : Vec d}
    (hξ : vecNorm ξ = 1) {u : H1Function (cube (0 : Vec d) 0)}
    (hu : u.toFun =ᵐ[volume.restrict (cube 0 0)] ivlim_sol 0 ξ ω ⟨M.nu, M.nu_pos⟩) (y : Vec d) (n : ℤ) (r : ℕ)
    (hy : cube y (n - r) ⊆ cube 0 0) :
    vecNorm (volumeAverageVec (cube y (n - r)) u.grad) ≤ 2 * d ^ 3 * (3 : ℝ) ^ (β₂ * m) * (3 : ℝ) ^ (-(n : ℝ) / 2) * 2 ^ r := by
  obtain ⟨v, hv, hvh⟩ := exists_holder_representative h hξ
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  set k := n - (r : ℤ) with hk
  set κ := (3 : ℝ) ^ (β₂ * m) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos three_pos _
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have hyc : y ∈ cube y k := mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity)
  set A : ℝ := d * κ * (d * (3 : ℝ) ^ k) ^ (1 / 2 : ℝ) with hA
  have hA0 : 0 ≤ A := by positivity
  have hb : ∀ᵐ x ∂volume.restrict (cube y k), |u.toFun x - v y| ≤ A := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hy hu, ae_restrict_of_ae_restrict_of_subset hy hv,
      ae_restrict_mem (measurableSet_cube y k)] with x h1 h2 hx
    rw [h1, ← h2]
    refine (hvh (x, y) ⟨subset_closure (hy hx), subset_closure (hy hyc)⟩).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.sqrt_nonneg _) ?_ (by norm_num)) (by positivity)
    have h4 := mem_cube_iff_norm_sub_lt.1 hx
    refine (euclideanDist_le_dim x y).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
    linarith
  have hc (a : Fin d) := Weighted.abs_volumeAverage_grad_le_of_ae_cellBound (u.restrict (cube_isDomain y k).1 hy) (v y) hA0 hb a
  have h1 : vecNorm (volumeAverageVec (cube y k) u.grad) ≤ d * (2 * A * (3 : ℝ) ^ (-k)) :=
    (TwoLevel.chain_vecNorm_le_sum _).trans ((Finset.sum_le_sum (g := fun _ ↦ 2 * A * (3 : ℝ) ^ (-k)) fun a _ ↦ hc a).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  refine h1.trans ?_
  have h2 : (d * (3 : ℝ) ^ k) ^ (1 / 2 : ℝ) ≤ d * (3 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) h3.le, ← Real.rpow_intCast, ← Real.rpow_mul three_pos.le, mul_one_div]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg three_pos.le _)
    exact (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)).trans_eq (Real.rpow_one _)
  have h4 : (3 : ℝ) ^ ((k : ℝ) / 2) * (3 : ℝ) ^ (-k) ≤ (3 : ℝ) ^ (-(n : ℝ) / 2) * 2 ^ r := by
    have e : (3 : ℝ) ^ ((k : ℝ) / 2) * (3 : ℝ) ^ (-k) = (3 : ℝ) ^ (-(n : ℝ) / 2) * (3 : ℝ) ^ ((r : ℝ) * (1 / 2)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
      congr 1
      rw [hk]
      push_cast
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg three_pos.le _)
    rw [mul_comm, Real.rpow_mul three_pos.le, Real.rpow_natCast]
    refine pow_le_pow_left₀ (Real.rpow_nonneg three_pos.le _) ?_ r
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
    norm_num
  calc d * (2 * A * (3 : ℝ) ^ (-k)) ≤ d * (2 * (d * κ * (d * (3 : ℝ) ^ ((k : ℝ) / 2))) * (3 : ℝ) ^ (-k)) := by rw [hA]; gcongr
    _ = 2 * d ^ 3 * κ * ((3 : ℝ) ^ ((k : ℝ) / 2) * (3 : ℝ) ^ (-k)) := by ring
    _ ≤ 2 * d ^ 3 * κ * ((3 : ℝ) ^ (-(n : ℝ) / 2) * 2 ^ r) := by gcongr
    _ = _ := by ring

end ScalarMultifractal.Levels.OneParent
