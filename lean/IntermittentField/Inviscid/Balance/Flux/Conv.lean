module

public import IntermittentField.Inviscid.Balance.Flux.Cauchy
import IntermittentField.Inviscid.Balance.Flux.Norm
import IntermittentField.Inviscid.Negative.Reg.Converge
import IntermittentField.Inviscid.Negative.Reg.Carrier
import IntermittentField.Inviscid.Negative.Path.Solution
import SpontaneousStochasticity.CurrentOperatorLimit.ZeroExtendL2

/-!
# `u^{ν_n} → u⁰` in `H^{1-s₀}` on `Ω₂` (Lemma 7.3, (e.inv.potential))

`sections/07-inviscid.tex:206-217`. On `Ω₂` the consecutive differences of `𝟙_D u^{ν_n}[ξ]` are bounded in
`H^{1-s₀}(ℝ^d)` by a summable sequence `τ_n` (`ivbal_increments`), and `u^{ν_n} → u⁰` in `L²(D)` (`ivreg_tendsto_L2`);
lower semicontinuity of the Bessel norm (`hasSobolevNormLE_zeroExtend_of_tendsto`) gives
`‖𝟙_D (u^{ν_n} - u⁰)‖_{H^{1-s₀}} ≤ Σ_{k ≥ n} τ_k → 0` (`ivbal_conv`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology SpontaneousStochasticity
open SpontaneousStochasticity.CurrentOperatorLimit Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ} [NeZero d]

local notation "D" => cube (0 : Vec d) 0

/-- **`𝟙_D u^{ν_n}[ξ] → 𝟙_D u⁰[ξ]` in `H^{1-s₀}(ℝ^d)`**, with the rate of the tails of a summable series. -/
theorem ivbal_conv (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (ξ : Vec d) {u : Vec d → ℝ}
    (hu : IsInviscidLimit 0 ξ ω u) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, HasSobolevNormLE (1 - 3 * M.gamma / 4)
      (Set.indicator D fun x ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x - u x) (ε n) := by
  have hDm := (cube_isDomain (0 : Vec d) 0).1.measurableSet
  obtain ⟨-, τ, -, hτ, -, hlt⟩ := ivbal_increments M hγ.1 (by linarith [hγ.2]) σ₀ hω ξ
  have hτ0 n : 0 ≤ τ n := ivflux_bound_nonneg (hlt n)
  choose U W hsol hfn hgrad hfU hgae using fun n ↦ ivneg_affine_solution (ivbalNu σ₀ n) ω ξ
  have hν : Tendsto (fun k ↦ (ivbalNu σ₀ k).1) atTop (𝓝 0) := by
    simp only [ivbalNu]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨Uc, hUc, hlim⟩ := ivreg_tendsto_L2 hu (ivbalNu σ₀) hν (fun k ↦ (W k).toH1Function) fun k ↦ by
    filter_upwards [hfU k] with x hx
    rw [← hx, hfn k x]; ring
  -- the `L²(D)` representatives
  have hWae n : (W n).toH1Function.toScalarL2 =ᵐ[volume.restrict D]
      fun x ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x - vecDot ξ x := by
    filter_upwards [H1Function.coeFn_toScalarL2 (W n).toH1Function, hfU n] with x h1 h2
    have h2' : ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x = (U n).toFun x := h2.symm
    rw [h1, h2', hfn n x]; ring
  -- partial sums
  have hpart n m : HasSobolevNormLE (1 - 3 * M.gamma / 4) (Set.indicator D fun x ↦
      ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x - ivlim_sol 0 ξ ω (ivbalNu σ₀ (n + m)) x)
      (∑ k ∈ Finset.range m, τ (n + k)) := by
    induction m with
    | zero =>
      simpa using (ivflux_hasSobolevNormLE_sum (s := 1 - 3 * M.gamma / 4) (∅ : Finset ℕ)
        (f := fun _ _ ↦ (0 : ℝ)) (C := fun _ ↦ (0 : ℝ)) (d := d) (by simp))
    | succ m ih =>
      have := ivreg_hasSobolevNormLE_lin 1 1 ih (hlt (n + m))
      rw [Finset.sum_range_succ]
      refine ivflux_hasSobolevNormLE_congr (ivreg_hasSobolevNormLE_le (by simpa using this) le_rfl) ?_
      refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ D <;> simp [Set.indicator_of_mem, hx, ← add_assoc]
  refine ⟨fun n ↦ ∑' k, τ (k + n), tendsto_sum_nat_add τ, fun n ↦ ?_⟩
  have hs : Summable fun k ↦ τ (k + n) := (summable_nat_add_iff n).2 hτ
  have hv : Tendsto (fun m ↦ (W n).toH1Function.toScalarL2 - (W (n + m)).toH1Function.toScalarL2) atTop
      (𝓝 ((W n).toH1Function.toScalarL2 - Uc)) :=
    tendsto_const_nhds.sub (hlim.comp (tendsto_atTop_mono (fun m ↦ Nat.le_add_left m n) tendsto_id))
  have hlow := hasSobolevNormLE_zeroExtend_of_tendsto hDm (1 - 3 * M.gamma / 4) _ _ hv (∑' k, τ (k + n))
    fun m ↦ by
      refine ivflux_hasSobolevNormLE_congr (ivreg_hasSobolevNormLE_le (hpart n m) ?_) ?_
      · simpa [add_comm] using hs.sum_le_tsum (Finset.range m) fun k _ ↦ hτ0 (k + n)
      · refine (ae_eq_restrict_iff_indicator_ae_eq hDm).1 ?_
        filter_upwards [Lp.coeFn_sub (W n).toH1Function.toScalarL2 (W (n + m)).toH1Function.toScalarL2,
          hWae n, hWae (n + m)] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]; ring
  refine ivflux_hasSobolevNormLE_congr hlow ?_
  refine (ae_eq_restrict_iff_indicator_ae_eq hDm).1 ?_
  filter_upwards [Lp.coeFn_sub (W n).toH1Function.toScalarL2 Uc, hWae n, hUc] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]; ring

end IntermittentField
