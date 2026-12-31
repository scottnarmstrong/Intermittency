module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import ScalarMultifractal.Frozen.Defs.traceMeasure
import AnomalousScaling.Root.Defs.Sigma
import IntermittentField.Exponents.Conventions.Real
import ScalarMultifractal.Frozen.dim_lower

/-! # Two facts for small `γ` (Section 14.1, Step 2)

Source: `sections/14b-one.tex:113-119,132-135`. The diffusivities at two scales of a block are comparable, and
the lower local dimension of the energy measure is close to `d` by Theorem 3.1. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField MatrixChaos

namespace ScalarMultifractal.One.Pair

/-- `σ̄_{r+2} ≤ K_σ σ̄_{r-s₀}` for the windows of a block, at every viscosity. -/
theorem exists_sigmaBar_window_le (d : ℕ) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ → ∀ (s₀ : ℕ) (r : ℤ),
      sigmaBar M (r + 2) ≤ 2 * 3 ^ (s₀ + 2) * sigmaBar M (r - s₀) := by
  obtain ⟨_, γ₀, -, hγ₀, h⟩ := AnomalousScaling.Root.sigmaBar_root_bounds d hc
  refine ⟨min γ₀ 1, lt_min hγ₀ one_pos, fun γ M hM hle s₀ r ↦ ?_⟩
  obtain ⟨rfl, hc', -⟩ := hM
  have h1 := (h M hc' (hle.trans (min_le_left _ _)) (r - s₀) (r + 2) (by omega)).2.2.1
  have h2 : (3 : ℝ) ^ (M.gamma * (((r + 2 : ℤ) : ℝ) - ((r - s₀ : ℤ) : ℝ))) ≤ 3 ^ (s₀ + 2) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    have := mul_le_mul_of_nonneg_right (hle.trans (min_le_right _ _)) (by positivity : (0 : ℝ) ≤ s₀ + 2)
    linarith
  have h3 : 0 < sigmaBar M (r - s₀) := (Annealed.sigmaBar M (r - s₀)).2
  have h4 := mul_le_mul_of_nonneg_right h2 h3.le
  change 2 * sigmaBar M (r + 2) ≤ 4 * _ * sigmaBar M (r - s₀) at h1
  linarith

/-- For small `γ` the lower local dimension of the energy measure is at least `d - θ` almost everywhere. -/
theorem exists_lt_lowerLocalDim (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
      IsEnergyMeasure M 0 μ → ∀ hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef,
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᵐ x ∂traceMeasure (μ ω) (hμ ω),
        (((d : ℝ) - θ : ℝ) : EReal) < lowerLocalDim (traceMeasure (μ ω) (hμ ω)) x := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γB, crg, C, hγB, -, hC, H⟩ := dim_lower d hd cstar hcstar (3 / 4) (by norm_num)
  obtain ⟨γ₁, hγ₁, -, hh⟩ := exconv_blockLength_threshold (κ := 3 / 4) (by norm_num) 1 one_pos
  refine ⟨min (min γB γ₁) (θ / (2 * (1 + 2 * C))), by positivity, fun γ hγ hle M hM hrot μ hμE hμ ↦ ?_⟩
  obtain ⟨-, H⟩ := H γ hγ (hle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨_, -, -, -, -, -, m, -, -, -, hm, H⟩ := H M hM hrot
  have h1 := (hh γ hγ (hle.trans ((min_le_left _ _).trans (min_le_right _ _)))).1
  have h2 : (blockLength (3 / 4) γ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have h3 : 2 * γ / (d + 2) ≤ γ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have h4 : 2 * C * γ * (blockLength (3 / 4) γ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * C * γ :=
    mul_le_of_le_one_right (by positivity) h2
  have h5 := (le_div_iff₀ (by positivity)).1 (hle.trans (min_le_right _ _))
  have h6 : m < θ := by linarith
  filter_upwards [H μ hμE] with ω ⟨_, h, _⟩
  filter_upwards [h.1] with x hx
  exact (EReal.coe_lt_coe_iff.2 (by linarith)).trans_le hx

end ScalarMultifractal.One.Pair
