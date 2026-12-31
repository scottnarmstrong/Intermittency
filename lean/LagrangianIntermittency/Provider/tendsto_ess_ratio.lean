module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.structureFn
import LagrangianIntermittency.Similarity.ESS.Block
import LagrangianIntermittency.Similarity.ESS.Cells

/-! Proof of `LagrangianIntermittency.tendsto_ess_ratio` (Corollary 3.7, `e.E.ratio`,
`01-statements.tex:193–195`; `sections/04:11-12`): `ess_cells` with `κ = 3/4`, `R` replaced by `max R 0`,
divided by `δ_p H`. Along the sequence `h → ∞`, `γ h → 0` (`ESS.tendsto_blockLength`) and `√γ / H → 0`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

theorem tendsto_ess_ratio (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R p q : ℝ) (hp : 2 < p) (hq : 2 < q)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R)
    (hH : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N) / Real.sqrt (γ N)) atTop atTop)
    (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) :
    let X : ℝ → ℕ → ℝ := fun r N ↦ Real.log ((structureFn (M N) e' r (m N) (n N) (hn N)).toReal /
      (structureFn (M N) e' r (n N + 2) (n N) le_rfl).toReal)
    Tendsto (fun N ↦ (X p N - p / 2 * X 2 N) / (X q N - q / 2 * X 2 N)) atTop
      (𝓝 (p * (p - 2) / (q * (q - 2)))) := by
  intro X
  obtain ⟨c, γhat, C, Hflat, hc0, hc1, hγhat, -, hC, hHf, key⟩ :=
    LagrangianIntermittency.ESS.ess_cells d hd cstar hcstar (3 / 4) ⟨by norm_num, by norm_num⟩
  set R' := max R 0 with hR'
  have hR0 : 0 ≤ R' := le_max_right _ _
  set Hh : ℕ → ℝ := fun N ↦ height (M N).nu (γ N) cstar (m N) (n N) with hHh
  set h : ℕ → ℝ := fun N ↦ (blockLength (3 / 4) (γ N) : ℝ) with hh
  have hs : ∀ N, 0 < Real.sqrt (γ N) := fun N ↦ Real.sqrt_pos.2 (hγ N)
  obtain ⟨hbl1, hbl2⟩ := LagrangianIntermittency.ESS.tendsto_blockLength hγ hγ0
  have ev1 : ∀ᶠ N in atTop, γ N ≤ γhat := hγ0.eventually (eventually_le_nhds hγhat)
  have ev2 : ∀ᶠ N in atTop, Hflat * (1 + R') ≤ h N := hbl1.eventually_ge_atTop _
  have ev3 : ∀ᶠ N in atTop, 1 ≤ h N := hbl1.eventually_ge_atTop 1
  have evH : ∀ᶠ N in atTop, 0 < Hh N :=
    (hH.eventually_gt_atTop 0).mono fun N hN ↦ (div_pos_iff_of_pos_right (hs N)).1 hN
  have evr : ∀ r : ℝ, 2 ≤ r → ∀ᶠ N in atTop,
      r ≤ c * (γ N * blockLength (3 / 4) (γ N)) ^ (-(1 / 2 : ℝ)) := by
    intro r hr
    have h1 : Tendsto (fun N ↦ (r / c) ^ 2 * (γ N * h N)) atTop (𝓝 ((r / c) ^ 2 * 0)) :=
      hbl2.const_mul _
    rw [mul_zero] at h1
    filter_upwards [h1.eventually_lt_const zero_lt_one, ev3] with N h2 h3
    exact LagrangianIntermittency.ESS.le_mul_rpow_neg_half_of_sq_le hc0
      (mul_pos (hγ N) (by linarith)) h2.le
  have hsH : Tendsto (fun N ↦ Real.sqrt (γ N) / Hh N) atTop (𝓝 0) := by
    exact hH.inv_tendsto_atTop.congr fun N ↦ by simp [Hh, inv_div]
  have hih : Tendsto (fun N ↦ (h N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hbl1
  have main : ∀ r : ℝ, 2 < r →
      Tendsto (fun N ↦ (X r N - r / 2 * X 2 N) / Hh N) atTop (𝓝 (growthExponent d r - r / 2)) := by
    intro r hr
    have hb : ∀ᶠ N in atTop, ‖(X r N - r / 2 * X 2 N) / Hh N - (growthExponent d r - r / 2)‖ ≤
        C * r * (Real.sqrt (γ N) / Hh N) + C * (1 + R') * growthExponent d r * (h N)⁻¹ := by
      filter_upwards [ev1, ev2, evr r hr.le, evH] with N h1 h2 h3 h4
      have gess : |X r N - r / 2 * X 2 N - (growthExponent d r - r / 2) * Hh N| ≤
          C * r * Real.sqrt (γ N) + C * (1 + R') / h N * growthExponent d r * Hh N :=
        (key R' hR0 (γ N) (hγ N) h1 h2 (M N) (hM N) (hRot N) (n N)
          ((hϱ N).trans (le_max_left _ _)) r hr.le h3 e' he' (m N) (hn N)).2.2.2.1
      have e1 : (X r N - r / 2 * X 2 N) / Hh N - (growthExponent d r - r / 2) =
          (X r N - r / 2 * X 2 N - (growthExponent d r - r / 2) * Hh N) / Hh N := by
        field_simp
      rw [Real.norm_eq_abs, e1, abs_div, abs_of_pos h4, div_le_iff₀ h4]
      refine gess.trans (le_of_eq ?_)
      field_simp
    have hz : Tendsto (fun N ↦ C * r * (Real.sqrt (γ N) / Hh N) +
        C * (1 + R') * growthExponent d r * (h N)⁻¹) atTop (𝓝 0) := by
      simpa using (hsH.const_mul (C * r)).add (hih.const_mul (C * (1 + R') * growthExponent d r))
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun N ↦ norm_nonneg _) hb hz)
  have hδ : ∀ r : ℝ, growthExponent d r - r / 2 = r * (r - 2) / (2 * (d + 2)) := by
    intro r; unfold growthExponent; field_simp; ring
  have hq0 : growthExponent d q - q / 2 ≠ 0 := by
    rw [hδ]; have : 0 < q * (q - 2) := mul_pos (by linarith) (by linarith)
    positivity
  have hlim := (main p hp).div (main q hq) hq0
  have hval : (growthExponent d p - p / 2) / (growthExponent d q - q / 2) =
      p * (p - 2) / (q * (q - 2)) := by
    rw [hδ, hδ]
    have : (q - 2) ≠ 0 := by linarith
    have : q ≠ 0 := by linarith
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [evH] with N h4
  exact div_div_div_cancel_right₀ h4.ne' _ _

end

end LagrangianIntermittency.Provider
