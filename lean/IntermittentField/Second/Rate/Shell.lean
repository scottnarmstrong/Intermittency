module

public import IntermittentField.Second.Rate.Bdd
public import IntermittentField.Second.Rate.Cover
public import IntermittentField.Second.Pathwise.Bound
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Fresh.Inner.Dilation
import IntermittentField.Second.Dirichlet.Shell
import IntermittentField.Second.Pathwise.Norms

/-!
# The size of the shells of `Θ` and its moments

`sections/10-second.tex:54`: `t_i ‖J_i‖_{C²(D)}` is controlled by `t_i 3^{2k_i} M_{m-k_i}(□_m)`
(`sorate_bdd_shell`), whose `L^p` norm is at most `C √p` (`sorate_shell_moment`).
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix Matrix.Norms.Elementwise ENNReal Pointwise

variable {d : ℕ}

/-- `‖M_{m-k}(□_m)‖_{L^p} ≤ C √p` for `k ≤ K`, with `C = C(d, K)`. -/
theorem sorate_shell_moment (d K : ℕ) : ∃ C : ℝ, ∀ (M : ABKModel d) (m : ℤ) (k : ℕ), k ≤ K →
    ∀ p : ℝ, 1 ≤ p → eLpNorm (fun ω : ℤ → ShellField d ↦
      (Root.shellSize M.gamma (m - k) (cube (0 : Vec d) m) (ω (m - k))).toReal)
      (ENNReal.ofReal p) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt p) := by
  obtain ⟨Cs, hCs, hs⟩ := Root.eLpNorm_shellSize_le
  obtain ⟨n, hn⟩ := sorate_cover d K
  refine ⟨Cs * (1 + Real.sqrt (Real.log (1 + n))), fun M m k hk p hp ↦ ?_⟩
  obtain ⟨z, hz⟩ := hn m k hk
  have hm : Measurable fun ω : ℤ → ShellField d ↦
      Root.shellSize M.gamma (m - k) (cube (0 : Vec d) m) (ω (m - k)) :=
    (Root.measurable_shellSize _ _ _).comp (measurable_pi_apply _)
  refine (eLpNorm_mono_enorm hm.ennreal_toReal.aestronglyMeasurable (fun ω ↦ ?_)).trans
    ((hs d M (m - k) _ n z hz p hp).trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  · have h1 : 1 ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt hp
    nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans hCs) (Real.sqrt_nonneg (Real.log (1 + n))))
      (sub_nonneg.2 h1)]

/-- `𝔰 = 3^{γ l} M`: the sizes of a shell for the exponents `0` and `γ`. -/
private theorem sorate_size_zero (γ : ℝ) (l : ℤ) (S : Set (Vec d)) (j : ShellField d) :
    (Root.shellSize 0 l S j).toReal = (3 : ℝ) ^ (γ * l) * (Root.shellSize γ l S j).toReal := by
  have h : Root.shellSize 0 l S j = ENNReal.ofReal ((3 : ℝ) ^ (γ * l)) * Root.shellSize γ l S j := by
    rw [Root.shellSize, Root.shellSize, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add (by norm_num), zero_mul, neg_zero, add_neg_cancel]
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- **`sopathBdd` for `t_k J_k` in terms of `M_{m-k}(□_m)`** (`10:54`): with `t_k = 3^{γ(m-k)}/σ`,
`Θ = d² 3^{2k} t_k M_{m-k}(□_m)` bounds `|t_kJ_ke|`, `|∇·(t_kJ_k)|` and their Lipschitz constants on `D`. -/
theorem sorate_bdd_shell [NeZero d] (γ σ : ℝ) (hσ : 0 < σ) (m : ℤ) (k : ℕ) (ω : ℤ → ShellField d)
    {e : Vec d} (he : e ⬝ᵥ e = 1) :
    sopathBdd (fun x ↦ ((3 : ℝ) ^ (γ * ((m : ℝ) - k)) / σ) • unitShell γ m k ω ((3 : ℝ) ^ k • x)) e
      ((d : ℝ) ^ 2 * 3 ^ (2 * k) * ((3 : ℝ) ^ (γ * ((m : ℝ) - k)) / σ) *
        (Root.shellSize γ (m - k) (cube (0 : Vec d) m) (ω (m - k))).toReal) := by
  set l : ℤ := m - k with hl
  set S : Set (Vec d) := cube (0 : Vec d) m with hS
  set M := (Root.shellSize γ l S (ω l)).toReal with hM
  have hbdd : Bornology.IsBounded S := (cube_isDomain 0 m).2.1
  have hl3 : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  have hγ : (3 : ℝ) ^ (γ * ((m : ℝ) - k)) = (3 : ℝ) ^ (γ * l) := by simp [hl]
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hsM := sorate_size_zero γ l S (ω l)
  set s : ℝ := (Root.shellSize 0 l S (ω l)).toReal with hs
  rw [← hM] at hsM
  have hw : ∀ y ∈ S, Root.shellWeight l (ω l) y ≤ s := fun y hy ↦
    TwoLevel.chain_shellWeight_le l (ω l) hbdd hy
  have hp0 := fun y ↦ matrixOperatorNorm_nonneg ((ω l) y)
  have hp1 := fun y ↦ mul_nonneg hl3.le
    (ShellField.matrixDerivativeNorm_nonneg (ShellField.deriv (ω l) y))
  have hp2 := fun y ↦ mul_nonneg (zpow_pos (by norm_num : (0 : ℝ) < 3) (2 * l)).le
    (ShellField.matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv (ω l) y))
  have hj0 : ∀ y ∈ S, matrixOperatorNorm ((ω l) y) ≤ s := fun y hy ↦ by
    have := hw y hy
    unfold Root.shellWeight at this
    linarith [hp1 y, hp2 y]
  have hdn : ∀ y ∈ S, ShellField.matrixDerivativeNorm (ShellField.deriv (ω l) y) ≤ s / (3 : ℝ) ^ l :=
    fun y hy ↦ by
      rw [le_div_iff₀ hl3, mul_comm]
      have := hw y hy
      unfold Root.shellWeight at this
      linarith [hp0 y, hp2 y]
  have hdn2 : ∀ y ∈ S, ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv (ω l) y) ≤
      s / (3 : ℝ) ^ (2 * l) := fun y hy ↦ by
    rw [le_div_iff₀ (zpow_pos three_pos _), mul_comm]
    have := hw y hy
    unfold Root.shellWeight at this
    linarith [hp0 y, hp1 y]
  have hs_nn : 0 ≤ s := ENNReal.toReal_nonneg
  have hfun : (fun x : Vec d ↦ ((3 : ℝ) ^ (γ * ((m : ℝ) - k)) / σ) •
      unitShell γ m k ω ((3 : ℝ) ^ k • x)) = fun x ↦ σ⁻¹ • ω l ((3 : ℝ) ^ m • x) :=
    funext fun x ↦ sopath_shell_eq m k ω x
  rw [hfun]
  have h3m : (3 : ℝ) ^ m = (3 : ℝ) ^ l * 3 ^ k := by
    rw [hl, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
  have h32 : (3 : ℝ) ^ (2 * k) = 3 ^ k * 3 ^ k := by rw [two_mul, pow_add]
  have hk1 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_neZero d))
  have hz2 : (3 : ℝ) ^ (2 * l) = (3 : ℝ) ^ l * 3 ^ l := by rw [two_mul, zpow_add₀ (by norm_num)]
  have ht0 : 0 ≤ (3 : ℝ) ^ (γ * l) := by positivity
  rw [hγ]
  set u : ℝ := (3 : ℝ) ^ (γ * l) / σ * M with hu
  have hu0 : 0 ≤ u := by positivity
  have hΘ : (d : ℝ) ^ 2 * 3 ^ (2 * k) * ((3 : ℝ) ^ (γ * l) / σ) * M = (d : ℝ) ^ 2 * 3 ^ (2 * k) * u := by
    rw [hu]; ring
  rw [hΘ]
  have hV : cube (0 : Vec d) m = (3 : ℝ) ^ m • cube (0 : Vec d) 0 := by
    simpa only [zero_add] using Fresh.zero_cube_dilation (d := d) 0 m
  refine sorate_bdd (ω l) (c := σ⁻¹) (lam := (3 : ℝ) ^ m) (inv_nonneg.2 hσ.le)
    (zpow_nonneg (by norm_num) _) (S := S) (isOpenBoundedConvexDomain_cube_zero m).2.2
    (fun x hx ↦ by
      show (3 : ℝ) ^ m • x ∈ cube (0 : Vec d) m
      rw [hV]; exact Set.smul_mem_smul_set hx) (div_nonneg hs_nn hl3.le)
    (div_nonneg hs_nn (zpow_pos three_pos _).le) hj0 hdn hdn2 ?_ ?_ ?_ he
  · have : σ⁻¹ * s = u := by rw [hsM, hu]; ring
    rw [this]
    exact le_mul_of_one_le_left hu0 (one_le_mul_of_one_le_of_one_le hd1 (one_le_pow₀ (by norm_num)))
  · have : σ⁻¹ * (3 : ℝ) ^ m * (d : ℝ) ^ 2 * (s / (3 : ℝ) ^ l) = (d : ℝ) ^ 2 * 3 ^ k * u := by
      rw [hsM, hu, h3m]; field_simp
    rw [this, h32]
    have h0 : 0 ≤ (d : ℝ) ^ 2 * 3 ^ k * u := by positivity
    nlinarith [mul_nonneg h0 (sub_nonneg.2 hk1)]
  · have : σ⁻¹ * ((3 : ℝ) ^ m) ^ 2 * (d : ℝ) ^ 2 * (s / (3 : ℝ) ^ (2 * l)) =
        (d : ℝ) ^ 2 * 3 ^ (2 * k) * u := by
      rw [hsM, hu, h3m, hz2, h32]; field_simp
    exact this.le

/-- `|J_k(x) v| ≤ M_{m-k}(□_m) |v|` on `D` (`J_k = J^{[k]}(3^k ·)`). -/
theorem sorate_unitShell_le (γ : ℝ) (m : ℤ) (k : ℕ) (ω : ℤ → ShellField d) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) (v : Vec d) :
    vecNorm (unitShell γ m k ω ((3 : ℝ) ^ k • x) *ᵥ v) ≤
      (Root.shellSize γ (m - k) (cube (0 : Vec d) m) (ω (m - k))).toReal * vecNorm v := by
  set l : ℤ := m - k with hl
  have hbdd : Bornology.IsBounded (cube (0 : Vec d) m) := (cube_isDomain 0 m).2.1
  have hy : (3 : ℝ) ^ m • x ∈ cube (0 : Vec d) m := by
    have hV : cube (0 : Vec d) m = (3 : ℝ) ^ m • cube (0 : Vec d) 0 := by
      simpa only [zero_add] using Fresh.zero_cube_dilation (d := d) 0 m
    rw [hV]; exact Set.smul_mem_smul_set hx
  have hw := TwoLevel.chain_shellWeight_le l (ω l) hbdd hy
  have hop : matrixOperatorNorm ((ω l) ((3 : ℝ) ^ m • x)) ≤
      (3 : ℝ) ^ (γ * l) * (Root.shellSize γ l (cube (0 : Vec d) m) (ω l)).toReal := by
    rw [← sorate_size_zero]
    refine le_trans ?_ hw
    unfold Root.shellWeight
    exact (le_add_of_nonneg_right (mul_nonneg (zpow_pos (by norm_num : (0 : ℝ) < 3) _).le
      (ShellField.matrixDerivativeNorm_nonneg _))).trans (le_add_of_nonneg_right
      (mul_nonneg (zpow_pos (by norm_num : (0 : ℝ) < 3) _).le
        (ShellField.matrixSecondDerivativeNorm_nonneg _)))
  have hγ : (3 : ℝ) ^ (-(γ * ((m : ℝ) - k))) = ((3 : ℝ) ^ (γ * l))⁻¹ := by
    rw [Real.rpow_neg (by norm_num)]; simp [hl]
  have hv := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm ((ω l) ((3 : ℝ) ^ m • x)) v
  rw [sopath_matVecMul_eq] at hv
  rw [sodir_unitShell_eq, hγ, ← hl, Matrix.smul_mulVec, sopath_vecNorm_smul,
    abs_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_assoc]
  exact hv.trans (mul_le_mul_of_nonneg_right hop (vecNorm_nonneg v))

end IntermittentField
