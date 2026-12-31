module

public import IntermittentField.Inviscid.Negative.Telescope
import AnomalousScaling.Model.Core.Facts

/-!
# The cell projection error of a smooth compactly supported function

`sections/07-inviscid.tex:234-235` (`‖ψ - P_kψ‖_{L²(D)} ≤ C 3^k ‖∇ψ‖` in the proof of Lemma 7.4). For a Lipschitz `φ`,
`|φ(x) - P_nφ(x)| ≤ L √d 3^n` on `D` (points of one cell are at distance `≤ √d 3^n`), hence
`‖φ - P_nφ‖_{L²(D)} ≤ L √d 3^n`, since `|D| = 1`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

local notation "D" => cube (0 : Vec d) 0

/-- Points of one cell of `𝒞_n` are at distance (sup norm of `Vec d`) at most `√d 3^n`. -/
theorem ivbal_dist_of_cellOf {n : ℤ} {x y : Vec d} (h : cellOf n y = cellOf n x) :
    dist x y ≤ Real.sqrt d * (3 : ℝ) ^ n := by
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  refine (dist_pi_le_iff (by positivity)).2 fun j ↦ ?_
  have := (PiLp.norm_apply_le (WithLp.toLp 2 y - WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) j).trans
    (ivneg_dist_le_of_cellOf h)
  rw [Real.dist_eq, abs_sub_comm]
  simpa using this

/-- **Cell Poincaré for Lipschitz functions** (07:234-235): `‖φ - P_nφ‖_{L²(D)} ≤ L √d 3^n` and the difference is in `L²(D)`. -/
theorem ivbal_proj_lipschitz {φ : Vec d → ℝ} {L : NNReal} (hL : LipschitzWith L φ) (hc : HasCompactSupport φ)
    {n : ℤ} (hn : n ≤ 0) :
    MemLp (fun x ↦ ((φ x : ℝ) : ℂ) - ivneg_avg n (fun y ↦ ((φ y : ℝ) : ℂ)) x) 2 (volume.restrict D) ∧
      Real.sqrt (ivneg_sq fun x ↦ ((φ x : ℝ) : ℂ) - ivneg_avg n (fun y ↦ ((φ y : ℝ) : ℂ)) x) ≤
        L * Real.sqrt d * (3 : ℝ) ^ n := by
  set ψ : Vec d → ℂ := fun y ↦ ((φ y : ℝ) : ℂ) with hψ
  set b : ℝ := L * Real.sqrt d * (3 : ℝ) ^ n with hb
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  have hb0 : 0 ≤ b := by positivity
  have hψi : Integrable ψ volume :=
    (Complex.continuous_ofReal.comp hL.continuous).integrable_of_hasCompactSupport
      (hc.comp_left Complex.ofReal_zero)
  have hpt : ∀ x ∈ D, ‖ψ x - ivneg_avg n ψ x‖ ≤ b := by
    intro x hx
    set A := ivneg_cell n x with hA
    have hvol : volume A = ENNReal.ofReal ((3 : ℝ) ^ n) ^ d := ivneg_volume_cell hn hx
    have hAfin : volume A < ⊤ := by rw [hvol]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
    have hvr : volume.real A = ((3 : ℝ) ^ n) ^ d := by
      rw [Measure.real, hvol, ENNReal.toReal_pow, ENNReal.toReal_ofReal h3.le]
    set c : ℝ := (((3 : ℝ) ^ n) ^ d)⁻¹ with hcdef
    have hc0 : 0 < c := by positivity
    have hcv : c * volume.real A = 1 := by rw [hvr, hcdef, inv_mul_cancel₀ (by positivity)]
    have : IsFiniteMeasure (volume.restrict A) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hint : Integrable ψ (volume.restrict A) := hψi.integrableOn
    have hdiff : ψ x - ivneg_avg n ψ x = c • ∫ y in A, (ψ x - ψ y) := by
      rw [integral_sub (integrable_const _) hint, setIntegral_const, smul_sub, ivneg_avg, ← hcdef, smul_smul,
        hcv, one_smul]
    have hle : ∀ y ∈ A, ‖ψ x - ψ y‖ ≤ b := fun y hy ↦ by
      have hd := ivbal_dist_of_cellOf hy.2
      simp only [hψ, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc |φ x - φ y| = dist (φ x) (φ y) := (Real.dist_eq _ _).symm
        _ ≤ L * dist x y := hL.dist_le_mul x y
        _ ≤ L * (Real.sqrt d * (3 : ℝ) ^ n) := by gcongr
        _ = b := by rw [hb]; ring
    rw [hdiff, norm_smul, Real.norm_of_nonneg hc0.le]
    calc c * ‖∫ y in A, (ψ x - ψ y)‖ ≤ c * (b * volume.real A) :=
          mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const hAfin hle) hc0.le
      _ = b := by rw [mul_left_comm, hcv, mul_one]
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ, ivneg_cube_volume]; exact ENNReal.pow_lt_top (by simp)⟩
  have hm : AEStronglyMeasurable (fun x ↦ ψ x - ivneg_avg n ψ x) (volume.restrict D) :=
    (hψi.aestronglyMeasurable.sub (ivneg_measurable_avg n ψ).aestronglyMeasurable).restrict
  refine ⟨MemLp.of_bound hm b ((ae_restrict_iff' (measurableSet_cube 0 0)).2 (.of_forall hpt)), ?_⟩
  have hsq : ivneg_sq (fun x ↦ ψ x - ivneg_avg n ψ x) ≤ b ^ 2 := by
    rw [ivneg_sq_eq hm]
    have h1 : ∫⁻ x in D, ‖ψ x - ivneg_avg n ψ x‖ₑ ^ 2 ≤ ENNReal.ofReal (b ^ 2) := by
      calc _ ≤ ∫⁻ x in D, ENNReal.ofReal (b ^ 2) := setLIntegral_mono' (measurableSet_cube 0 0) fun x hx ↦ by
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hpt x hx) 2)
        _ = _ := by simp [ivneg_cube_volume]
    simpa [ENNReal.toReal_ofReal (sq_nonneg b)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hb0)

end IntermittentField
