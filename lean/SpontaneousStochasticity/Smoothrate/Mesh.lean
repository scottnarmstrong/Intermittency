module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # The triadic mesh and the viscosity blocks -/

public section

namespace SpontaneousStochasticity.Smoothrate

private theorem inv_pow_interval {x b : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (hb : 1 < b) :
    ∃ n : ℕ, b ^ (-(n : ℤ) - 1) < x ∧ x ≤ b ^ (-(n : ℤ)) := by
  have hb₀ : 0 < b := zero_lt_one.trans hb
  obtain ⟨n, hlo, hhi⟩ :=
    exists_nat_pow_near_of_lt_one hx hx₁ (inv_pos.mpr hb₀) (inv_lt_one_of_one_lt₀ hb)
  refine ⟨n, ?_, ?_⟩
  · rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      ← inv_pow]
    exact hlo
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact hhi

/-- The mesh selection at line 573, including the boundary convention at exact powers. -/
theorem exists_operator_mesh (d : ℕ) (kappa : ℝ) (hk : 0 ≤ kappa) (i : ℕ) :
    ∃ ell : ℕ,
      (3 : ℝ) ^ (-(ell : ℤ) - 1) < (2 : ℝ) ^ (-kappa * (i : ℝ) / (6 * (d : ℝ))) ∧
      (2 : ℝ) ^ (-kappa * (i : ℝ) / (6 * (d : ℝ))) ≤ (3 : ℝ) ^ (-(ell : ℤ)) := by
  have hexp : -kappa * (i : ℝ) / (6 * (d : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk)
      (Nat.cast_nonneg i)) (by positivity)
  have hlo : 0 < (2 : ℝ) ^ (-kappa * (i : ℝ) / (6 * (d : ℝ))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hhi : (2 : ℝ) ^ (-kappa * (i : ℝ) / (6 * (d : ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp
  exact inv_pow_interval hlo hhi (by norm_num)

/-- Every viscosity in `(0,1]` lies in one of the source's closed dyadic blocks. -/
theorem exists_operator_viscosity_block {nu : ℝ} (hnu : 0 < nu) (hle : nu ≤ 1) :
    ∃ i : ℕ, nu ∈ Set.Icc ((2 : ℝ) ^ (-(i : ℤ) - 1)) ((2 : ℝ) ^ (-(i : ℤ))) := by
  obtain ⟨i, hlo, hhi⟩ := inv_pow_interval hnu hle (by norm_num : (1 : ℝ) < 2)
  exact ⟨i, hlo.le, hhi⟩

/-- Two indices meeting the source's strict lower and weak upper mesh inequalities coincide. -/
theorem operator_mesh_unique (d : ℕ) (kappa : ℝ) (i a b : ℕ)
    (ha₁ : (3 : ℝ) ^ (-(a : ℤ) - 1) < (2 : ℝ) ^ (-kappa * (i : ℝ) / (6 * (d : ℝ))))
    (ha₂ : (2 : ℝ) ^ (-kappa * (i : ℝ) / (6 * (d : ℝ))) ≤ (3 : ℝ) ^ (-(a : ℤ)))
    (hb₁ : (3 : ℝ) ^ (-(b : ℤ) - 1) < (2 : ℝ) ^ (-kappa * (i : ℝ) / (6 * (d : ℝ))))
    (hb₂ : (2 : ℝ) ^ (-kappa * (i : ℝ) / (6 * (d : ℝ))) ≤ (3 : ℝ) ^ (-(b : ℤ))) :
    a = b := by
  have ha := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp (ha₁.trans_le hb₂)
  have hb := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp (hb₁.trans_le ha₂)
  omega

private theorem existsUnique_smoothrate_mesh (d : ℕ) (kappa : ℝ) (hk : 0 ≤ kappa) (i : ℕ) :
    ∃! ell : ℕ,
      (3 : ℝ) ^ (-(ell : ℤ) - 1) < (2 : ℝ) ^ (-kappa * (i : ℝ) / (6 * (d : ℝ))) ∧
      (2 : ℝ) ^ (-kappa * (i : ℝ) / (6 * (d : ℝ))) ≤ (3 : ℝ) ^ (-(ell : ℤ)) := by
  obtain ⟨ell, hell⟩ := exists_operator_mesh d kappa hk i
  exact ⟨ell, hell, fun b hb => operator_mesh_unique d kappa i b ell hb.1 hb.2 hell.1 hell.2⟩

/-- The uniquely specified depth of the mesh on block `i`. -/
noncomputable def smoothrateMesh (d : ℕ) (kappa : ℝ) (hk : 0 ≤ kappa) (i : ℕ) : ℕ :=
  Classical.choose (existsUnique_smoothrate_mesh d kappa hk i)

theorem smoothrateMesh_spec (d : ℕ) (kappa : ℝ) (hk : 0 ≤ kappa) (i : ℕ) :
    (3 : ℝ) ^ (-(smoothrateMesh d kappa hk i : ℤ) - 1) <
      (2 : ℝ) ^ (-kappa * (i : ℝ) / (6 * (d : ℝ))) ∧
    (2 : ℝ) ^ (-kappa * (i : ℝ) / (6 * (d : ℝ))) ≤
      (3 : ℝ) ^ (-(smoothrateMesh d kappa hk i : ℤ)) :=
  (Classical.choose_spec (existsUnique_smoothrate_mesh d kappa hk i)).1

/-- The upper bound on the number of cells per axis from the upper mesh inequality. -/
theorem smoothrateMesh_pow_le (d : ℕ) (kappa : ℝ) (hk : 0 ≤ kappa) (i : ℕ) :
    (3 : ℝ) ^ (smoothrateMesh d kappa hk i) ≤ (2 : ℝ) ^ (kappa * (i : ℝ) / (6 * (d : ℝ))) := by
  let e := kappa * (i : ℝ) / (6 * (d : ℝ))
  have he : 0 < (2 : ℝ) ^ e := Real.rpow_pos_of_pos (by norm_num) _
  have h := (smoothrateMesh_spec d kappa hk i).2
  rw [show -kappa * (i : ℝ) / (6 * (d : ℝ)) = -e by dsimp only [e]; ring,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), zpow_neg, zpow_natCast] at h
  exact (inv_le_inv₀ he (pow_pos zero_lt_three _)).mp h

/-- The source's lower mesh inequality controls the relative cell side. -/
theorem smoothrateMesh_inv_pow_le (d : ℕ) (kappa : ℝ) (hk : 0 ≤ kappa) (i : ℕ) :
    ((3 : ℝ) ^ (smoothrateMesh d kappa hk i))⁻¹ ≤
      3 * (2 : ℝ) ^ (-kappa * (i : ℝ) / (6 * (d : ℝ))) := by
  have h := (smoothrateMesh_spec d kappa hk i).1
  rw [show -(smoothrateMesh d kappa hk i : ℤ) - 1 =
      -((smoothrateMesh d kappa hk i + 1 : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, pow_succ, mul_inv, show (3 : ℝ)⁻¹ = 1 / 3 by ring,
    ← div_eq_mul_one_div] at h
  exact ((div_lt_iff₀ zero_lt_three).mp h).le.trans_eq (mul_comm _ _)

end SpontaneousStochasticity.Smoothrate
