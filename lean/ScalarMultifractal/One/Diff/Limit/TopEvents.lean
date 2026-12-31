module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import ScalarMultifractal.One.Diff.Moments.Constants

/-! # The events `G_top` hold for all large `M` (Section 14.2, Step 8)

Source: `sections/14b-one.tex:574`. The sums `H̃_top(r)` have finitely many values as `r` varies, and the threshold
`K_h` tends to infinity with `M`. -/

public section

open Filter Homogenization AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open ScalarMultifractal.One.Diff.Moments

namespace ScalarMultifractal.One.Diff.Limit

theorem eventually_forall_mem_topEvent {d : ℕ} (γ : ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂) (d₁ : ℕ) {C₀ : ℕ} (hC₀ : 0 < C₀)
    (ω : ℤ → ShellField d) : ∀ᶠ m : ℕ in atTop, ∀ r, ω ∈ topEvent γ c₂ d₁ C₀ r m := by
  let f (i : ℤ) : ℝ := exprojShellPsi γ (cube 0 0) (i - d₁) 0 ω
  obtain ⟨K, hK⟩ := ((Finset.Icc (-3 - (C₀ : ℤ)) (-3)).image f).bddAbove
  have h1 : Tendsto (fun m : ℕ ↦ shellThreshold c₂ m) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))
  filter_upwards [h1.eventually_ge_atTop K] with m hm r
  have h2 := (eq_topScale_iff (d₁ := d₁) (r := r) hC₀ _).1 rfl
  exact (hK (Finset.mem_coe.2 (Finset.mem_image_of_mem f (Finset.mem_Icc.2 ⟨h2.1.le, h2.2.1⟩)))).trans hm

end ScalarMultifractal.One.Diff.Limit
