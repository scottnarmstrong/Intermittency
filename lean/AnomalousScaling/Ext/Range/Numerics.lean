module

public import AnomalousScaling.Weighted.Weights.Bounds
public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Frozen.Defs.blockLength
import AnomalousScaling.Weighted.Tree.Numerics

/-!
# Range conditions for the pressure contraction

The smallness conditions of *The multifractal structure*, Lemma 6.1(iii), after the pressure choices
of Appendix A and before the tree recursion.
-/

public section

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

/-- After fixing the profile parameters, the range gives the scalar bounds for
the shell weights and the one-step recursion. -/
theorem exists_pressure_tree_numerics (d : ℕ) {κ cstar cT csg Csl Cex Cbw Cδ C' b' : ℝ}
    (hκ : 2 / 3 < κ) (hcstar : 0 < cstar) (hcT : 0 < cT) (hcsg : 0 < csg)
    (hsl : 1 ≤ Csl) (hex : 1 ≤ Cex) (hbw : 1 ≤ Cbw) (hC' : 0 < C') (hb' : 0 < b')
    (hδex : 144 * Cex ≤ Cδ) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p c : ℝ}, 0 < γ → γ ≤ γ₀ → 1 ≤ p →
      0 ≤ c → c ≤ 1 → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
      ∀ {ς : ℝ}, 0 ≤ ς → ς ≤ C' * γ ^ b' →
        let θ := thetaOne cT cstar γ h
        let q := shellRatio γ h
        let CΦ := 4 * (1 + Csl * chiConstant d + 5 * badConstant d h)
        let ε := Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹)
        Cex ≤ (h : ℝ) ∧ 0 < h ∧ p ^ 2 * γ * h ≤ 1 ∧ 0 < θ ∧
        0 < q ∧ q ≤ 1 / 4 ∧ 1 ≤ CΦ ∧
        CΦ ^ p * 2 * Real.exp (-(csg * θ ^ 2 / 32)) ≤ 1 ∧
        4 * CΦ ^ (3 * p) ≤ Real.exp ((csg / 128) * θ ^ 2 / 2) ∧
        Cbw * p ≤ (3 / 2) * (csg / 128) * θ ^ 2 ∧
        ε ≤ 1 / 72 ∧ ς ≤ 1 ∧ Csl * chiConstant d * (ς + 2 * γ) + 2 * ε + 4 * γ ≤ 1 / 18 := by
  obtain ⟨γ₀, hγ₀, H⟩ := exists_tree_numerics_of_budgets (K := 5) (D := 144) d
    hκ hcstar hcT hcsg hsl hex hbw hC' hb' (by norm_num) le_rfl (by norm_num) hδex
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p c hγ hγle hp hc₀ hc₁ hr h hh ς hς₀ hς
  obtain ⟨hhex, hh₀, hp2, hθ, hq, hq₄, hΦ, hRare, hLarge, hBw, hε, hς₁, hΓ⟩ :=
    H hγ hγle hp hc₀ hc₁ hr hh hς₀ hς
  exact ⟨hhex, hh₀, hp2, hθ, hq, hq₄, hΦ, hRare, hLarge, hBw,
    hε.trans (by norm_num), hς₁, hΓ.trans (by norm_num)⟩

end AnomalousScaling.Weighted
