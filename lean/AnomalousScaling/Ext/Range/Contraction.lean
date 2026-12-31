module

public import AnomalousScaling.Weighted.Weights.Bounds
import AnomalousScaling.Weighted.Tree.Contraction
import Mathlib.Tactic.Linarith

/-!
# The pressure contraction at orders at least one

The three shell-weight regimes of *The multifractal structure*, Lemma 6.1(iii).
-/

public section

namespace AnomalousScaling.Weighted

/-- The factor left by one recursion step fits under the parent weight. -/
theorem pressure_tree_coefficient_le {csg θ₀ θ₁ qh Csl Cχ Ch Γ₀ p x : ℝ}
    (hcsg : 0 ≤ csg) (hθ₁ : 0 < θ₁) (hq : 0 < qh) (hq₄ : qh ≤ 1 / 4)
    (hθ₀ : θ₀ = θ₁ / (2 * qh)) (hp : 1 ≤ p) (hsl : 0 ≤ Csl) (hχ : 0 ≤ Cχ)
    (hCh : 0 ≤ Ch) (hΓ₀ : Γ₀ ≤ 1 / 18)
    (hLarge : 4 * ((4 * (1 + Csl * Cχ + 5 * Ch))) ^ (3 * p) ≤
      Real.exp ((csg / 128) * θ₁ ^ 2 / 2)) :
    let CΦ := (4 * (1 + Csl * Cχ + 5 * Ch))
    let Γ := Γ₀ + (if θ₀ < x then 2 * Csl * Cχ else 0) + (if θ₁ < x then 2 * Ch else 0)
    1 / 8 + (Real.sqrt 8 * phiBarWeight csg θ₀ θ₁ CΦ p x) ^ (1 / p) * Γ ≤
      phiWeight csg θ₁ CΦ p x ^ (1 / p) := by
  refine tree_coefficient_le_of_budgets (K := 5) (B := 9) hcsg hθ₁ hq hq₄ hθ₀ hp hsl hχ hCh
    (by linarith only [hΓ₀]) (by norm_num) (by norm_num) ?_ (by linarith only [hΓ₀]) hLarge
  calc
    _ ≤ (9 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((div_le_iff₀ (zero_lt_one.trans_le hp)).2 (by simpa only [one_mul] using hp))
    _ = 9 := Real.rpow_one _

end AnomalousScaling.Weighted
