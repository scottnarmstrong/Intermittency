module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidIncrement
public import IntermittentField.Frozen.Defs.radialDisplacement
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
import ScalarMultifractal.Increments.Every.Main

/-! # The increments of one realization in every direction (Theorem 3.18)

Source: `sections/11-increments.tex`, proof of Theorem 3.18. The proof is in `Increments/Every/`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- Theorem 3.18 (one realization, every direction, `02-results.tex:235–240`). `γ_dir` (at most `γ_q`) and
`c_♭` are existential constants of the data. For `γ ≤ γ_dir` and every law, with `ξ_p` on `[2, p_♭]` (value
and uniqueness): almost surely, for all real `p ∈ [2, p_♭]`, all `ξ ∈ 𝕊^{d−1}` with `ξ·M_γ(A_*)ξ > 0` and all
`v ∈ 𝕊^{d−1}`, `log ⨍_{A_*} |u_ξ(x + rv) − u_ξ(x)|^p dx / log r → p − ξ_p` as `r ↓ 0`. -/
theorem increments_every_direction (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
    let R : Set ℝ := Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))
    let rZero : Filter R := comap Subtype.val (𝓝[>] (0 : ℝ))
    ∃ γdir cflat : ℝ, 0 < γdir ∧ 0 < cflat ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γdir →
      let pflat : ℝ := cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc 2 pflat, IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (p : ℝ) (hp : p ∈ Set.Icc 2 pflat) (ξ v : Sph),
        0 < vecDot (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))
          (matVecMul (μ ω (cube 0 (-2))) (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) →
        Tendsto (fun r : R ↦
            ENNReal.log (ENNReal.ofReal (inviscidIncrement hd p (zero_lt_two.trans_le hp.1) ξ
              (radialDisplacement r.1 r.2 v) ω)) * (((Real.log r.1)⁻¹ : ℝ) : EReal))
          rZero (𝓝 ((p - ξe p : ℝ) : EReal)) := by
  exact Increments.exists_increment_limit d hd cstar hcstar κ hκ

end

end ScalarMultifractal.Provider
