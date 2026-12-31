module

public import QuenchedIntermittency.Flat.Holder.Little
public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatS1_field

/-! # A datum `g ∈ X^d` as a field on `ℝ^d` (`07-flat.tex`, Proposition 9.2, Step 1)

`X = h^{0,1/2}(D̄)` lives on the closed cube `D̄ = [-1/2, 1/2]^d` (`qiholder_Dbar`). The Dirichlet
problems of Step 1 are posed for fields on `ℝ^d`; `qiflatS1_field g` extends `g` by the
nearest-point retraction onto the cube. It is continuous, agrees with `g` on `D̄`, and keeps the sup
and the `1/2`-Hölder bounds of the components. -/

public noncomputable section

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

theorem qiflatS1_continuous_clamp : Continuous (qiflatS1_clamp (d := d)) := by
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  exact continuous_const.max (continuous_const.min (continuous_apply i))

theorem qiflatS1_dist_clamp_le (x z : Fin d → ℝ) :
    dist (qiflatS1_clamp x) (qiflatS1_clamp z) ≤ dist x z := by
  rw [Subtype.dist_eq, dist_pi_le_iff dist_nonneg]
  intro i
  have h : |x i - z i| ≤ dist x z := dist_le_pi_dist x z i
  simp only [qiflatS1_clamp, Real.dist_eq]
  refine le_trans ?_ h
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

theorem qiflatS1_clamp_of_mem {x : Fin d → ℝ} (hx : x ∈ qiholder_Dbar d) :
    (qiflatS1_clamp x : Fin d → ℝ) = x := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)] at hx
  funext i
  have := abs_le.1 (by simpa only [Real.norm_eq_abs] using hx i)
  simp only [qiflatS1_clamp]
  rw [min_eq_right this.2, max_eq_right this.1]


theorem qiflatS1_continuous_field (g : Fin d → qiLittleHolder d) :
    Continuous (qiflatS1_field g) :=
  continuous_pi fun i ↦ (qiholder_toBCF (g i).1).continuous.comp qiflatS1_continuous_clamp

theorem qiflatS1_abs_field_le (g : Fin d → qiLittleHolder d) (x : Fin d → ℝ) (i : Fin d) :
    |qiflatS1_field g x i| ≤ ‖g‖ :=
  (qiholder_abs_le (g i).1 _).trans ((norm_le_pi_norm g i))

theorem qiflatS1_seminorm_le_norm (g : Fin d → qiLittleHolder d) (i : Fin d) :
    qiholder_seminorm (g i).1 ≤ ‖g‖ := by
  refine le_trans ?_ (norm_le_pi_norm g i)
  change _ ≤ ‖(g i).1‖
  rw [qiholder_norm_eq]
  exact le_add_of_nonneg_left (norm_nonneg _)

theorem qiflatS1_abs_field_sub_le (g : Fin d → qiLittleHolder d) (x z : Fin d → ℝ) (i : Fin d) :
    |qiflatS1_field g x i - qiflatS1_field g z i| ≤ ‖g‖ * dist x z ^ (1 / 2 : ℝ) := by
  have h1 := qiholder_abs_sub_le (g i).1 (qiflatS1_clamp x) (qiflatS1_clamp z)
  refine h1.trans (mul_le_mul (qiflatS1_seminorm_le_norm g i) ?_ (by positivity) (norm_nonneg g))
  exact Real.rpow_le_rpow dist_nonneg (qiflatS1_dist_clamp_le x z) (by norm_num)

end QuenchedIntermittency.Flat
