module

public import IntermittentField.Inviscid.Balance.Flux.Defs
import IntermittentField.Inviscid.Balance.Flux.Admiss
import IntermittentField.Inviscid.Balance.Flux.Norm
import IntermittentField.Inviscid.Negative.Reg.Limit

/-!
# `u_ξ` is locally in `H^{s₀}`

`sections/07-inviscid.tex:196-199`. On `Ω₂`, `u_ξ = u⁰_0[ξ]` agrees on `D` with a function of
`H^{1-s₀}(ℝ^d) ⊆ H^{s₀}(ℝ^d)`, `s₀ = 3γ/4` (`ivreg_pathwise` along a subsequence with `√K R` bounded; the argument of
`ivbal_I_admissible`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- On `Ω₂`, `u_ξ` agrees a.e. on `D` with a function of `H^{s₀}(ℝ^d)`. -/
theorem sgdr_potential (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) {ξ : Vec d} (hu : ∃! u, IsInviscidLimit 0 ξ ω u) :
    ∃ (f : Vec d → ℝ) (C : ℝ), HasSobolevNormLE (3 * M.gamma / 4) f C ∧
      f =ᵐ[volume.restrict (cube (0 : Vec d) 0)] inviscidSolution 0 ξ ω := by
  obtain ⟨c, φ, hφ, hc'⟩ := ivbal_subseq M σ₀ hω
  obtain ⟨f, C, hf, hfu⟩ := ivreg_pathwise (s := 3 * M.gamma / 4) (a := ivbalExp M) (by linarith [hγ.1])
    (by linarith [hγ.2]) (by rw [ivbalExp]; linarith [hγ.1]) M ω ξ (ivbal_inviscidSolution_spec hu)
    (fun k ↦ ivbalNu σ₀ (φ k))
    ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).comp hφ.tendsto_atTop) c
    (fun k ↦ hω.2.1 _) hc'
  exact ⟨f, C, ivflux_hasSobolevNormLE_mono (by linarith [hγ.2]) hf, hfu⟩

end IntermittentField
