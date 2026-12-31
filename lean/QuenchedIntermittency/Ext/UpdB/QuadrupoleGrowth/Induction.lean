module

public import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Choice
import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Recursion

/-!
# Growth along the recursion

Steps D6.2 and D6.3 of *Quenched intermittency* (`sections/13-bshells.tex:275–280`), apart from the
partial differential equation: sequences which satisfy (e.bsD.exc), (e.bsD.slope) and (e.bsD.gain)
grow at the rate `c_g L √γ` in the number `N - N_L` of scales.
-/

public section

open Homogenization Homogenization.Book.Ch02
open QuenchedIntermittency.ShellQuadrupole

namespace QuenchedIntermittency.QuadrupoleGrowth

/-- The number of steps: `r_{q₀+S} = m - 2 - (q₀ + S) J` lies in `[n + 2, n + J + 2)`. -/
private theorem step_count {N q J : ℕ} (hJ : 0 < J) (hN : 4 + (q + 1) * J ≤ N) :
    ∃ S : ℕ, 4 + (q + S) * J ≤ N ∧ N < 4 + (q + S) * J + J ∧
      (N : ℝ) - (4 + (q + 1) * J : ℕ) ≤ J * S := by
  refine ⟨(N - 4 - q * J) / J, ?_⟩
  set S := (N - 4 - q * J) / J
  have h1 : S * J ≤ N - 4 - q * J := Nat.div_mul_le_self _ _
  have h2 : N - 4 - q * J < S * J + J := by
    have := Nat.lt_div_mul_add (a := N - 4 - q * J) hJ
    exact this
  have h3 : (q + S) * J = q * J + S * J := add_mul _ _ _
  have h4 : (q + 1) * J = q * J + J := by ring
  have h5 : N ≤ 4 + (q + 1) * J + J * S := by rw [mul_comm J S]; omega
  refine ⟨by omega, by omega, ?_⟩
  have h6 : (N : ℝ) ≤ (4 + (q + 1) * J : ℕ) + J * S := by exact_mod_cast h5
  linarith only [h6]

private theorem exponent_le {g β s μ : ℝ} {J L S : ℕ} {R : ℝ} (hg : 0 ≤ g) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (hμ : g / 4 * J * (β * L * s) ≤ μ) (hR : R ≤ J * S) :
    g * β / 16 * L * s * R ≤ μ * S / 2 := by
  have h1 := mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg (α := ℝ) S)
  have h2 := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ g * β / 16 * L * s)
  have h3 : 0 ≤ g * β * L * s * (J * S) := by positivity
  linarith only [h1, h2, h3]

/-- **Steps D6.2 and D6.3 for sequences.** The constants are chosen in the order `β`, `r₀`, `J`,
`L_min`, `c_w`. For `N ≥ N_L = 4 + (q₀(L) + 1) J` there are `Q` steps, with
`N - 4 - Q J ∈ [0, J)`. If `ξ q` are slopes and `E q` excesses which start with `a_0 ≥ 9/10`,
`|ξ_0 - a_0 e₁| ≤ a_0/10`, `d_0 ≤ Ctop L^{3/2} √γ`, and satisfy the three inequalities of Step D6.1
at each step, then `a_Q ≥ (4/5) exp (c_g L √γ (N - N_L))` with `c_g = g β / 16`. -/
theorem exists_abstract_growth (d : ℕ) [NeZero d] (hd : 2 ≤ d) {g G C : ℝ} (hg : 0 < g) (hC : 1 ≤ C)
    (Ctop K : ℝ) (R₁ J₁ L₁ : ℕ) (CJ : ℕ → ℝ) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 4 ∧ ∃ r₀ : ℕ, R₁ ≤ r₀ ∧ ∃ J : ℕ, J₁ ≤ J ∧ quadJ₀ d + 4 ≤ J ∧
    ∃ Lmin : ℕ, 1 ≤ Lmin ∧ L₁ ≤ Lmin ∧ r₀ + quadM d + J + 2 ≤ Lmin ∧
    ∃ cw : ℝ, 0 < cw ∧ cw ≤ 1 ∧ ∀ L : ℕ, Lmin ≤ L →
      let NL := 4 + (phaseLength (max Ctop (8 * C)) (8 * C) β L + 1) * J
      ∀ N : ℕ, NL ≤ N → ∃ Q : ℕ, 4 + Q * J ≤ N ∧ N < 4 + Q * J + J ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 → (L : ℝ) ≤ |Real.logb 3 γ| / 14 - cw⁻¹ →
      let x := growthScale β L γ
      K * ((L : ℝ) ^ 2 * (3 : ℝ) ^ (6 * L) * √γ) ≤ 1 ∧
      0 ≤ 8 * C * x ∧ 8 * C * x ≤ 1 ∧ CJ J * (8 * C * x) ^ (1 / 4 : ℝ) ≤ 1 / 2 ∧
      ∀ g' : ℝ, g ≤ g' → g' ≤ G →
        let μ := mainGain d g' β r₀ J L γ
        ∀ (ξ : ℕ → Vec d) (E : ℕ → ℝ), (∀ q, 0 ≤ E q) →
        9 / 10 ≤ ξ 0 0 → vecNorm (ξ 0 - ξ 0 0 • basisVec 0) ≤ ξ 0 0 / 10 →
        E 0 / ξ 0 0 ≤ Ctop * (L * √L * √γ) →
        (∀ q < Q, 0 < ξ q 0 → vecNorm (ξ q - ξ q 0 • basisVec 0) ≤ ξ q 0 / 4 → E q / ξ q 0 ≤ 1 →
          E (q + 1) ≤ excCoeff d C β J L γ (E q / ξ q 0) * ξ q 0 ∧
          vecNorm (ξ (q + 1) - ξ q) ≤ slopeCoeff d C β J L γ (E q / ξ q 0) * ξ q 0 ∧
          vecNorm (ξ (q + 1) - (ξ q + μ • matVecMul (quadStrain d) (ξ q))) ≤
            gainCoeff d C β r₀ J L γ μ (E q / ξ q 0) * ξ q 0) →
        4 / 5 * Real.exp (g * β / 16 * L * √γ * (N - (NL : ℕ))) ≤ ξ Q 0 ∧
          vecNorm (ξ Q - ξ Q 0 • basisVec 0) ≤ ξ Q 0 / 4 ∧ E Q / ξ Q 0 ≤ 8 * C * x := by
  obtain ⟨β, hβ, hβ4, r₀, hr₀, J, hJ₁, hJ, Lmin, hL1, hL₁, hLmin, cw, hcw, hcw1, hsmall⟩ :=
    exists_growth_constants d (G := G) hg hC Ctop K R₁ J₁ L₁ CJ
  refine ⟨β, hβ, hβ4, r₀, hr₀, J, hJ₁, hJ, Lmin, hL1, hL₁, hLmin, cw, hcw, hcw1, ?_⟩
  intro L hL NL N hN
  obtain ⟨S, s1, s2, s3⟩ := step_count (by omega : 0 < J) hN
  refine ⟨_, s1, s2, ?_⟩
  intro γ hγ hγ1 hLγ x
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hsmall L hL γ hγ hγ1 hLγ
  have hX : 0 ≤ 8 * C * x := mul_nonneg (by linarith only [hC]) k3
  refine ⟨k1, hX, k4.trans k5, k2, ?_⟩
  intro g' h1 h2 μ ξ E hE t1 t2 t3 hstep
  obtain ⟨g1, g2, g3⟩ := k9 g' h1 h2
  have hμ0 : 0 ≤ μ := le_trans (by positivity) g1
  obtain ⟨z1, z2, z3⟩ := slope_recursion hd hμ0 g2 hX k4 (Nat.le_add_left 1 _) S _ _ _ k7 k8 g3 k6 ξ E
    hE t1 t2 (t3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    fun q hq hpos hcone hle ↦ hstep q hq hpos hcone (hle.trans k5)
  refine ⟨le_trans ?_ z1, z2, z3⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (exponent_le hg.le hβ.le (Real.sqrt_nonneg γ) g1 s3)) (by norm_num)

end QuenchedIntermittency.QuadrupoleGrowth
