module

public import IntermittentField.Inviscid.Balance.Flux.PairDiff
public import IntermittentField.Inviscid.Balance.Flux.Mol
import IntermittentField.Inviscid.Balance.Lp.Pair

/-!
# The first limit of the local energy balance, pathwise (Lemma 7.3, (e.inv.balance))

`sections/07-inviscid.tex:200-215`. On `Ω₂`, for `χ ∈ C^∞_c(D)`,
`∫_D χ ν_n |∇u^{ν_n}_0[ξ]|² → 𝓘_ξ(χ) = -⟨j_ξ, u_ξ ∇χ⟩` (`ivbal_limit_path`): by `ivbal_energy_eq` the left side is
`-ν_n ∫ ∇u·(u∇χ) - ⟨𝟙_D J^{ν_n}ξ, 𝐤_0ᵗ(u^{ν_n}∇χ)⟩`; the first term tends to `0` (`ivbal_molecular`), the second
differs from `ivbalPair n (u_ξ∇χ)` by `ivbal_pair_diff` and converges to `j_ξ(u_ξ∇χ)` (`ivbal_flux`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ} [NeZero d]

local notation "D" => cube (0 : Vec d) 0

/-- The chosen flux is the flux (`ivbal_flux`). -/
theorem ivbalFlux_spec (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (ξ : Vec d) :
    IsBalanceFlux M.gamma σ₀ ω ξ (ivbalFlux M.gamma σ₀ ω ξ) := by
  have h := ivbal_flux M hγ σ₀ hω ξ
  unfold ivbalFlux
  simp only [h, dite_true]
  exact (Classical.choose_spec h).1

/-- **The first limit of (e.inv.balance) along `ν_n`** (07:200-215): on `Ω₂`, if the inviscid limit exists and is
unique, `∫_D χ ν_n |∇u^{ν_n}_0[ξ]|² → 𝓘_ξ(χ)` for every `χ ∈ C^∞_c(D)`. -/
theorem ivbal_limit_path (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀)
    (hσ : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1)) {ξ : Vec d} (hu : ∃! u, IsInviscidLimit 0 ξ ω u)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ D) :
    Tendsto (fun n ↦ ∫ x in D, χ x * (ivbalNu σ₀ n).1 * vecNormSq (ivbalGrad (ivbalNu σ₀ n) ω ξ x)) atTop
      (𝓝 (ivbalI M.gamma σ₀ ω ξ χ)) := by
  obtain ⟨Bχ, -, hBχ⟩ := ivbal_gradSq_bound hχ hc
  have hmol := ivbal_molecular M σ₀ hω hσ ξ (fun x i ↦ fderiv ℝ χ x (basisVec i)) hBχ
  have hlim := (ivbalFlux_spec M hγ σ₀ hω ξ _).1 (ivbal_I_admissible M hγ σ₀ hω hu hχ hc hs)
  have hP := (ivbal_pair_diff M hγ σ₀ hω hu hχ hc hs).add hlim
  simp only [sub_add_cancel, zero_add] at hP
  refine ((hmol.neg.sub hP).congr fun n ↦ (ivbal_energy_eq (ivbalNu σ₀ n) ω ξ hχ hc hs).symm).trans_eq ?_
  simp [ivbalI]

end IntermittentField
