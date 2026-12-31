module

public import IntermittentField.Inviscid.Balance.Rigid.Main
public import IntermittentField.Inviscid.Balance.Flux.Path
public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev

/-!
# The critical exponent at `m = 0`, from the vanishing of the energy flux

`sections/07-inviscid.tex:244-246`. On `Ω₂`, if `u_ξ ∈ H^{1-γ/2}_loc(V)` for a connected open `V ⊆ □_0` and
`𝓘_ξ(χ) = 0` for every `χ ∈ C_c^∞(V)` (`ivsob_energy_zero`), then `u_ξ` is constant on `V` by the rigidity
lemma (`ivbal_rigidity`).
-/

public section

open MeasureTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- **Constancy from the vanishing energy flux** (07:238-242, 07:246): on `Ω₂`, if `𝓘_ξ(χ) = 0` for all
`χ ∈ C_c^∞(V)`, then `u_ξ` is constant on a connected open `V ⊆ □_0`. -/
theorem ivsob_const_of_energy_zero (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    (σ₀ : {v : ℝ // 0 < v}) (hσ : Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1))
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) {ξ : Vec d} (hu : ∃! u, IsInviscidLimit 0 ξ ω u)
    {V : Set (Vec d)} (hV : IsOpen V) (hVD : V ⊆ cube 0 0) (hVc : IsConnected V)
    (h0 : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ V →
      (∀ x, 0 ≤ χ x) → ivbalI M.gamma σ₀ ω ξ χ = 0) :
    ∃ a : ℝ, ∀ x ∈ V, inviscidSolution 0 ξ ω x = a := by
  have hν : Tendsto (fun n ↦ (ivbalNu σ₀ n)) atTop (comap Subtype.val (𝓝[>] 0)) := by
    rw [tendsto_comap_iff]
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ (ivbalNu σ₀ n).2⟩
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨x₀, hx₀⟩ := hVc.nonempty
  have hrig := ivbal_rigidity M σ₀ (by linarith [hγ.2]) (hσ.comp hν) hω ξ (ivbal_inviscidSolution_spec hu) hV hVD
    (ivbalI M.gamma σ₀ ω ξ)
    (fun χ hχ hc hs ↦ (ivbal_limit_path M hγ σ₀ hω hσ hu hχ hc (hs.trans hVD)).congr fun n ↦
      setIntegral_congr_fun (cube_isDomain (0 : Vec d) 0).1.measurableSet fun x _ ↦ mul_assoc _ _ _) h0
  refine ⟨inviscidSolution 0 ξ ω x₀, fun x hx ↦ ?_⟩
  have := hrig x₀ hx₀ x (by rw [hVc.isPreconnected.connectedComponentIn hx₀]; exact hx)
  exact this

end IntermittentField
