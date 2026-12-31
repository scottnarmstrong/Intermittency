module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
import IntermittentField.Exponents.Joining.Main.Limit
import IntermittentField.Frozen.height_zero
import IntermittentField.Inviscid.Limit.Dict
import ScalarMultifractal.OrderOne.Validity.Main

/-!
# From a small viscosity to `ν = 0` at a fixed depth

At fixed scales the height `H_m(l)` tends to `γ (m - l - 2) log 3` as `ν ↓ 0`. Hence a two-sided bound for
`log 𝒮_p(0; -N)` by the height, with constants independent of the viscosity, passes to `log 𝒮⁰_p(N)`: Step 4 of the
proof of Theorem 3.5 of *The multifractal structure* (`sections/06-pressure.tex:57`).
-/

public section

open Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.OrderOne.Inviscid

/-- `H_m(l) → γ (m - l - 2) log 3` as `ν ↓ 0`, at fixed scales `l ≤ m - 2`. -/
theorem tendsto_height_nu (γ cstar : ℝ) {m l : ℤ} (hl : l ≤ m - 2) :
    Tendsto (fun ν : {v : ℝ // 0 < v} ↦ height ν.1 γ cstar m l) (comap Subtype.val (𝓝[>] 0))
      (𝓝 (γ * (m - l - 2) * Real.log 3)) := by
  rw [← height_zero (cstar := cstar) hl]
  have hr : ContinuousAt (fun v : ℝ ↦ molecularRatio v γ cstar (l + 2)) 0 := by
    unfold molecularRatio
    fun_prop
  have h0 : molecularRatio 0 γ cstar (l + 2) = 0 := by simp [molecularRatio]
  have h : ContinuousAt (fun v : ℝ ↦ height v γ cstar m l) 0 := by
    unfold height tau
    refine (((hr.add continuousAt_const).div (continuousAt_const.add hr) ?_).log ?_).const_mul _
    · simp [h0]
    · simp only [Pi.div_apply, Pi.add_apply, h0, zero_add, add_zero, div_one]
      positivity
  exact h.tendsto.comp (tendsto_comap.mono_right nhdsWithin_le_nhds)

/-- **Transfer to `ν = 0`.** If `|log 𝒮_p(0; -N) - A H| ≤ B + D H`, `H = H_0(-N)`, for all viscosities with
`ϱ_{-N+2} ≤ r`, where `r > 0` and `A`, `B`, `D` do not depend on the viscosity, then `log 𝒮⁰_p(N)` satisfies the same
bound with `H = γ (N - 2) log 3`. The threshold for `γ` depends only on the data, and `p > 0` is arbitrary. -/
theorem exists_abs_log_inviscidStructureFn_sub_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 0 < p → ∀ (N : ℤ) (hN : 2 ≤ N) (A B D r : ℝ), 0 < r →
        (∀ (ν : ℝ) (hν : 0 < ν), molecularRatio ν γ cstar (-N + 2) ≤ r →
          |Real.log (structureFn { M with nu := ν, nu_pos := hν } e' p 0 (-N) (by omega)).toReal -
              A * height ν γ cstar 0 (-N)| ≤ B + D * height ν γ cstar 0 (-N)) →
        |Real.log (inviscidStructureFn M e' p N hN).toReal - A * (γ * (N - 2) * Real.log 3)| ≤
          B + D * (γ * (N - 2) * Real.log 3) := by
  obtain ⟨γA, hγA, H⟩ := Validity.exists_tendsto_log_structureFn d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot e' he p hp N hN A B D r hr hb ↦ ?_⟩
  have := ivlim_neBot
  have hS := H γ hγ hle M hM hrot e' he p hp 0 (-N) (by omega)
  simp only [zero_sub, neg_neg] at hS
  have hH := tendsto_height_nu γ cstar (m := 0) (l := -N) (by omega)
  simp only [Int.cast_zero, Int.cast_neg, zero_sub, neg_neg] at hH
  exact le_of_tendsto_of_tendsto (hS.sub (hH.const_mul A)).abs ((hH.const_mul D).const_add B)
    ((exjmain_eventually_molecular γ cstar (-N + 2) hr).mono fun ν hν ↦ hb ν.1 ν.2 hν)

end ScalarMultifractal.OrderOne.Inviscid
