module

public import QuenchedIntermittency.Separation.Background.Errors.Defs
import AnomalousScaling.Prelim.Count.AnnularColumns
import AnomalousScaling.Prelim.Count.ShellColumns

/-!
# Measurability of the variables of Lemma 10.1 (`l.sep.background`)

`Z_i`, the shell sizes `M_k(V)` and `Y_i` are Borel measurable functions of the shell sequence, for every
law `M`.  This is the measurability input of the moment bound and of the Lovász local lemma step
(`sections/08-separation.tex:20-24`).
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- `100 ≤ C_d` (for `d ≥ 1`). -/
theorem qibCd_ge_hundred [NeZero d] : 100 ≤ qibCd d := by
  have h1 := qibCd_ge d
  have h2 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  linarith only [h1, h2]

/-- `ω ↦ M_k(V)` is measurable on the shell sequences, for every set `V`. -/
theorem qibShellSup_measurable (γ : ℝ) (k : ℤ) (V : Set (Vec d)) :
    Measurable (fun ω : ℤ → ShellField d ↦ countShellSup γ k V (ω k)) :=
  (measurable_countShell_iSup γ k V).comp (measurable_pi_apply k)

/-- `Y_i` is a measurable function of the shell sequence. -/
theorem qibY_measurable [NeZero d] (M : ABKModel d) (i : ℤ) :
    Measurable (fun ω : ℤ → ShellField d ↦ qibY M ω i) := by
  refine (((measurable_countZ_s M (by norm_num [qibS]) qibCd_ge_hundred ∅ 0 i).div_const _).add
    ((qibShellSup_measurable _ _ _).pow_const 2)).add (Measurable.tsum fun n ↦ ?_)
  exact measurable_const.mul ((qibShellSup_measurable _ _ _).pow_const 2)

end QuenchedIntermittency.Separation
