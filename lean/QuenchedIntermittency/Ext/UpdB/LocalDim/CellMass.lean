module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Exponents.Quenched.Step4.ProbY
import IntermittentField.Exponents.Quenched.Upper
import IntermittentField.Inviscid.Limit.Solution

/-! # Upper bounds on cell mass from solution oscillation

The first estimate in (e.l.cells), `sections/11-large.tex:34–39`. The conversion from *The
intermittent field*'s energy density uses the exact cell volume and the normalization of the
oscillation on the enlarged cell.
-/

public section

open MeasureTheory Filter Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

/-- Almost surely all slope solutions are square-integrable on the unit cube. At large depths
the mass of each interior cell is bounded by the squared oscillation on its enlargement. -/
theorem qidim_cell_mass_le_oscillation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB C : ℝ, 0 < γB ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure,
        (∀ ξ : Vec d, MemLp (inviscidSolution 0 ξ ω) 2 (volume.restrict (cube 0 0))) ∧
        ∀ᶠ j : ℕ in atTop, ∀ y ∈ cellIndex d (-(j : ℤ)) 0,
          cube (latticePt (-(j : ℤ)) y) (2 - (j : ℤ)) ⊆ cube 0 0 →
          ∀ ξ : Vec d,
          let U := cube (latticePt (-(j : ℤ)) y) (2 - (j : ℤ))
          let u := inviscidSolution 0 ξ ω
          vecDot ξ (matVecMul (μ ω (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))) ξ) ≤
            C * ((j : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-((d : ℝ) + γ - 2) * j) *
              normalizedL2On U (fun x ↦ u x - volumeAverage U u) ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, γY, hC, hγY, HY⟩ := quenched_as_Y d hd cstar hcstar
  obtain ⟨γA, hγA, HA⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  refine ⟨min γY γA, C / 81, lt_min hγY hγA, by positivity, ?_⟩
  intro γ hγ hsmall M hM hrot μ hμ
  obtain ⟨_, _, H⟩ := HA γ hγ (hsmall.trans (min_le_right _ _))
  filter_upwards [HY γ hγ (hsmall.trans (min_le_left _ _)) M hM hrot μ hμ,
    (H M hM hrot).1] with ω hY hsol
  refine ⟨fun ξ ↦ exosc_memLp_of_continuous (measurableSet_cube _ _)
    (cube_isDomain _ _).2.1 (hsol 0 ξ).1.1, ?_⟩
  filter_upwards [hY] with j hj y hy hU ξ
  have h := hj y hy (by rwa [show -(j : ℤ) + 2 = 2 - (j : ℤ) by omega]) ξ
  rw [show -(j : ℤ) + 2 = 2 - (j : ℤ) by omega,
    quenched_vecDot_smul, TwoLevel.chain_volume_cube] at h
  have hV : 0 < ((3 : ℝ) ^ (-(j : ℤ))) ^ d := by positivity
  have hmass := (inv_mul_le_iff₀ hV).mp h
  have hvolume : ((3 : ℝ) ^ (-(j : ℤ))) ^ d = (3 : ℝ) ^ (-((d : ℝ) * j)) := by
    rw [← zpow_natCast, ← zpow_mul, ← Real.rpow_intCast]
    push_cast
    congr 1
    ring
  have hscale : ((3 : ℝ) ^ (-(2 - (j : ℤ)))) ^ (2 : ℕ) = (3 : ℝ) ^ (2 * (j : ℝ) - 4) := by
    rw [← zpow_natCast, ← zpow_mul, ← Real.rpow_intCast]
    push_cast
    congr 1
    ring
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hpower : (3 : ℝ) ^ (-((d : ℝ) * j)) * 3 ^ (-(γ * j)) * 3 ^ (2 * (j : ℝ) - 4) =
      3 ^ (-((d : ℝ) + γ - 2) * j) / 81 := by
    rw [← Real.rpow_add h3, ← Real.rpow_add h3,
      show -((d : ℝ) * j) + -(γ * j) + (2 * j - 4) =
        -((d : ℝ) + γ - 2) * j + (-4 : ℝ) by ring, Real.rpow_add h3]
    norm_num [Real.rpow_neg, Real.rpow_natCast, div_eq_mul_inv]
  rw [hvolume, cubeOscillation, mul_pow, hscale] at hmass
  dsimp only
  refine hmass.trans_eq ?_
  rw [show ∀ (v a b e o : ℝ), v * (C * a * b * (e * o)) = C * a * (v * b * e) * o by
    intro v a b e o
    ring, hpower]
  ring

end QuenchedIntermittency
