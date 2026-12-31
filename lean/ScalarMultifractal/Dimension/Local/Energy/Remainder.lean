module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import ScalarMultifractal.Dimension.Local.Setting.Objects
public import IntermittentField.Frozen.Defs.cubeError
import AnomalousScaling.Prelim.Defs.Paths
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.RegAB.Size
import IntermittentField.Frozen.pathError_eq_cubeError
import ScalarMultifractal.Forced.Comparison.Remainder

/-! # The energy of the remainder (Lemma 5.3, Step 3)

Source: `sections/05-dimension.tex:149-168`: `v = w - F` solves `-∇·a_{l+2}∇v = ∇·g` on
`W = x + □_{l+2}` with `g = (w - (w)_W) ∇·q_I` (AZ (9.2)); the Caccioppoli inequality and the bound
of the forcing give its energy on `x + □_l`. This is the case without a load of
`Forced.loadedCube_remainder_energy`, where the forcing is measured in `𝔥_{1/4}` as in the source. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.Dimension.Local

variable {d : ℕ}

/-- If `-∇·a_0∇w = 0` and `-∇·a_{l+2}∇F = 0` on `W = x + □_{l+2}` with `l + 2 ≤ 0`, `e(W; 0) ≤ 1` and
`e(W; l+2) ≤ 1`, then
`⨍_{x+□_l} ν|∇(w-F)|² ≤ C (σ̄_{l+2} M(W; w-F)² + (σ̄_{l+2}⁻¹ 3^{γ(l+2)} Z⁺_I)² ⨍_W ν|∇w|²)`, with `C`
depending on `d` only. -/
theorem exists_remainder_energy_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (γ : ℝ) (x : Vec d) (l : ℤ),
      l + 2 ≤ 0 → cubeError M 0 x (l + 2) (1 / 32) ω ≤ 1 →
      cubeError M (l + 2) x (l + 2) (1 / 32) ω ≤ 1 →
      ∀ w F : H1Function (cube x (l + 2)),
        IsDivFormWeakSolutionOn (coeffField M.nu 0 ω).toFun (cube x (l + 2)) w 0 →
        IsDivFormWeakSolutionOn (coeffField M.nu (l + 2) ω).toFun (cube x (l + 2)) F 0 →
      volumeAverage (cube x l) (fun y ↦ M.nu * vecNormSq (w.grad y - F.grad y)) ≤
        C * (sigmaBar M (l + 2) * cubeOscillation (cube x (l + 2)) (l + 2)
            (fun y ↦ w.toFun y - F.toFun y) ^ 2 +
          ((sigmaBar M (l + 2))⁻¹ * (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) * upperShellSize γ x l ω) ^ 2 *
            volumeAverage (cube x (l + 2)) fun y ↦ M.nu * vecNormSq (w.grad y)) := by
  obtain ⟨C, hC, H⟩ := Forced.loadedCube_remainder_energy d
  refine ⟨C, zero_lt_one.trans_le hC, fun M ω γ x l hl he₀ he w F hw hF ↦ ?_⟩
  have hp {m : ℤ} (hm : l + 2 ≤ m) : pathError M.nu (sigmaBar M) ∅ 1 ω x (l + 2) m =
      cubeError M m x (l + 2) (1 / 32) ω :=
    (pathError_eq_cubeError M ∅ ω x hm).trans (by rw [pathCentre_empty])
  have hδ : sizeDelta (sigmaBar M) (l + 2) (cube x (l + 2)) 0 ≤ ENNReal.ofReal 0 := by
    have h := AnomalousScaling.Prelim.sizeDelta_smul (sigmaBar M) (l + 2) (cube x (l + 2)) 0 0
    rw [zero_smul, abs_zero, ENNReal.ofReal_zero, zero_mul] at h
    exact h.le.trans zero_le
  have h := H M ω γ x hl ((hp hl).trans_le he₀) ((hp le_rfl).trans_le he) w F 0 MemLp.zero 0 le_rfl hδ hw hF
  have hZ : Forced.shellFieldSize γ x l (TwoLevel.shellBand ω (l + 2) 0) = upperShellSize γ x l ω := rfl
  simp only [hZ, zero_pow two_ne_zero, mul_zero, add_zero] at h
  exact h

end ScalarMultifractal.Dimension.Local
