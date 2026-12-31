module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Properties of `τ`

Equation (e.st.tau) and Lemma `l.tau` of Section 3.  The ratio `ϱ` of (e.intro.sigma) and the
variable `τ` of Definition 3.5(a) enter as variables with their defining equations as
hypotheses, so that any definition of them can be substituted.
-/

public section

namespace AnomalousScaling.Tau

variable {ν cstar γ : ℝ} {ϱ : ℤ → ℝ} {τ : ℤ → ℕ → ℝ}

/-- `ϱ_l` is nonincreasing in `l`. -/
theorem varrho_antitone (hc : 0 < cstar) (hγ : 0 < γ)
    (hϱ : ∀ l : ℤ, ϱ l = ν ^ 2 * γ / (cstar * (3 : ℝ) ^ (2 * γ * (l : ℝ)))) :
    Antitone ϱ := by
  intro l l' hl
  rw [hϱ, hϱ]
  have hl' : (l : ℝ) ≤ l' := by exact_mod_cast hl
  gcongr
  norm_num

/-- (e.st.tau): `τ_l(g)` in terms of `ν² + c_* γ⁻¹ 3^{2γl}`. -/
theorem tau_eq_half_log_div (hc : 0 < cstar) (hγ : 0 < γ)
    (hϱ : ∀ l : ℤ, ϱ l = ν ^ 2 * γ / (cstar * (3 : ℝ) ^ (2 * γ * (l : ℝ))))
    (hτ : ∀ (l : ℤ) (g : ℕ),
      τ l g = 1 / 2 * Real.log ((ϱ l + (3 : ℝ) ^ (2 * γ * (g : ℝ))) / (1 + ϱ l)))
    (l : ℤ) (g : ℕ) :
    τ l g = 1 / 2 * Real.log
      ((ν ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * ((l : ℝ) + g))) /
        (ν ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l : ℝ)))) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (2 * γ * (l : ℝ)) := by positivity
  have hD : ν ^ 2 * γ + cstar * (3 : ℝ) ^ (2 * γ * (l : ℝ)) ≠ 0 := by positivity
  rw [hτ, hϱ, mul_add (2 * γ), Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  congr 2
  field_simp
  ring

/-- Additivity: `τ_l(g + g') = τ_l(g) + τ_{l+g}(g')`. -/
theorem tau_add (hc : 0 < cstar) (hγ : 0 < γ)
    (hϱ : ∀ l : ℤ, ϱ l = ν ^ 2 * γ / (cstar * (3 : ℝ) ^ (2 * γ * (l : ℝ))))
    (hτ : ∀ (l : ℤ) (g : ℕ),
      τ l g = 1 / 2 * Real.log ((ϱ l + (3 : ℝ) ^ (2 * γ * (g : ℝ))) / (1 + ϱ l)))
    (l : ℤ) (g g' : ℕ) :
    τ l (g + g') = τ l g + τ (l + g) g' := by
  have hs : ∀ x : ℝ, ν ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * x) ≠ 0 := fun x ↦ by positivity
  simp only [tau_eq_half_log_div hc hγ hϱ hτ, Nat.cast_add, Int.cast_add, Int.cast_natCast,
    ← add_assoc]
  rw [Real.log_div (hs _) (hs _), Real.log_div (hs _) (hs _), Real.log_div (hs _) (hs _)]
  ring

/-- `(log 3)γg / (1 + ϱ_l) ≤ τ_l(g) ≤ (log 3)γg`. -/
theorem tau_bounds (hc : 0 < cstar) (hγ : 0 < γ)
    (hϱ : ∀ l : ℤ, ϱ l = ν ^ 2 * γ / (cstar * (3 : ℝ) ^ (2 * γ * (l : ℝ))))
    (hτ : ∀ (l : ℤ) (g : ℕ),
      τ l g = 1 / 2 * Real.log ((ϱ l + (3 : ℝ) ^ (2 * γ * (g : ℝ))) / (1 + ϱ l)))
    (l : ℤ) (g : ℕ) :
    Real.log 3 * γ * g / (1 + ϱ l) ≤ τ l g ∧ τ l g ≤ Real.log 3 * γ * g := by
  have hr : 0 ≤ ϱ l := by rw [hϱ]; positivity
  have h1r : 0 < 1 + ϱ l := by linarith
  set a : ℝ := (3 : ℝ) ^ (2 * γ * (g : ℝ)) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow (by norm_num) (by positivity)
  have hloga : Real.log a = 2 * γ * g * Real.log 3 := Real.log_rpow (by norm_num) _
  rw [hτ, ← ha]
  constructor
  · -- concavity of the logarithm along the convex combination of `1` and `a`
    have hw : ϱ l / (1 + ϱ l) + 1 / (1 + ϱ l) = 1 := by rw [← add_div, add_comm, div_self h1r.ne']
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 one_pos)
      (Set.mem_Ioi.2 (one_pos.trans_le ha1)) (div_nonneg hr h1r.le)
      (one_div_nonneg.2 h1r.le) hw
    have hcomb : ϱ l / (1 + ϱ l) * 1 + 1 / (1 + ϱ l) * a = (ϱ l + a) / (1 + ϱ l) := by ring
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, hcomb, hloga] at hconc
    have hlhs : Real.log 3 * γ * g / (1 + ϱ l) =
        1 / 2 * (1 / (1 + ϱ l) * (2 * γ * g * Real.log 3)) := by ring
    linarith
  · have hq : (ϱ l + a) / (1 + ϱ l) ≤ a := by
      rw [div_le_iff₀ h1r]
      nlinarith [mul_le_mul_of_nonneg_right ha1 hr]
    have := Real.log_le_log (div_pos (by linarith) h1r) hq
    linarith

/-- `0 ≤ (log 3)γg - τ_l(g) ≤ min {ϱ_l (log 3)γg, ½ log (1 + ϱ_l)}`. -/
theorem tau_defect_bounds (hc : 0 < cstar) (hγ : 0 < γ)
    (hϱ : ∀ l : ℤ, ϱ l = ν ^ 2 * γ / (cstar * (3 : ℝ) ^ (2 * γ * (l : ℝ))))
    (hτ : ∀ (l : ℤ) (g : ℕ),
      τ l g = 1 / 2 * Real.log ((ϱ l + (3 : ℝ) ^ (2 * γ * (g : ℝ))) / (1 + ϱ l)))
    (l : ℤ) (g : ℕ) :
    0 ≤ Real.log 3 * γ * g - τ l g ∧
      Real.log 3 * γ * g - τ l g ≤
        min (ϱ l * (Real.log 3 * γ * g)) (1 / 2 * Real.log (1 + ϱ l)) := by
  have hr : 0 ≤ ϱ l := by rw [hϱ]; positivity
  have h1r : 0 < 1 + ϱ l := by linarith
  obtain ⟨hlo, hhi⟩ := tau_bounds hc hγ hϱ hτ l g
  refine ⟨sub_nonneg.2 hhi, le_min ?_ ?_⟩
  · have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hX : 0 ≤ Real.log 3 * γ * g := by positivity
    rw [div_le_iff₀ h1r] at hlo
    nlinarith [mul_le_mul_of_nonneg_left hhi hr]
  · have ha : (0 : ℝ) < (3 : ℝ) ^ (2 * γ * (g : ℝ)) := by positivity
    have hloga : Real.log ((3 : ℝ) ^ (2 * γ * (g : ℝ))) = 2 * γ * g * Real.log 3 :=
      Real.log_rpow (by norm_num) _
    have hmono := Real.log_le_log ha (le_add_of_nonneg_left hr)
    rw [hτ, Real.log_div (by positivity) h1r.ne']
    linarith

end AnomalousScaling.Tau
