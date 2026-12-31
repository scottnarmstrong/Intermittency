module

public import IntermittentField.Inviscid.Balance.Lp.Pair
import IntermittentField.Inviscid.Negative.Bridge
import IntermittentField.Inviscid.Balance.Lp.Diff
import IntermittentField.Inviscid.PreA.Affine
import IntermittentField.Inviscid.Negative.Reg.Carrier
import IntermittentField.Inviscid.Negative.Reg.Cutoff
import IntermittentField.Inviscid.Negative.Path.Negative
import IntermittentField.Inviscid.Negative.Path.Solution

/-!
# `u^ν` extends to an `H^{s₀}(ℝ^d)` function with norm controlled by `ρ_ν` (Lemma 7.3, (e.inv.error))

`sections/07-inviscid.tex:206-209`: the factor `‖ζ u^ν‖_{H^{1-s₀}}` of (e.inv.error). On `D`, `u^ν = ℓ_ξ + w^ν` with
`w^ν ∈ H¹₀(D)`; its zero extension has `‖·‖_{H^{1-s₀}} ≤ ‖w^ν‖_{L²} + √d C₀ ρ_ν |ξ|` (`ivneg_lift`, (e.inv.negative)),
and `ℓ_ξ` equals a function of `H^{1-s₀}` on `D`. The indicator `𝟙_D u^ν` itself is not used: `ivbal_dual_smul` and
`ivbal_energy_diff` ask only for a bound on some extension, which is all that `∂_jχ` supported in `D` needs.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- **Extension of `u^ν` to `H^{s₀}(ℝ^d)`**: if `K_{a,ν} < ∞`, some `f ∈ H^{s₀}(ℝ^d)` with norm at most
`c₀ ρ_ν + c₁` equals `u^ν_0[ξ]` a.e. on `D`; `c₀, c₁` do not depend on `ν, ω`. -/
theorem ivbal_extension (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (ξ : Vec d) :
    ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ ∀ (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d),
      ivcoarse_K M (ivbalExp M) ν ω ≠ ⊤ → ∃ f : Vec d → ℝ,
        HasSobolevNormLE (3 * M.gamma / 4) f (c₀ * ivbalRoot M (ivbalExp M) ν ω + c₁) ∧
        ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0), f x = ivlim_sol 0 ξ ω ν x := by
  have hDm := (cube_isDomain (0 : Vec d) 0).1.measurableSet
  have hDb := (cube_isDomain (0 : Vec d) 0).2.1
  set γ := M.gamma
  have hs0 : 0 < 3 * γ / 4 := by linarith [hγ.1]
  have hs1 : 3 * γ / 4 < 1 := by linarith [hγ.2]
  obtain ⟨C0, hC0, h0⟩ := ivneg_negative_zero (d := d) (s := 3 * γ / 4) (a := ivbalExp M) hs0 hs1
    (by rw [ivbalExp]; linarith [hγ.1])
  obtain ⟨g, Cg, hg, hgD⟩ := ivreg_hasSobolevNormLE_affine ξ (1 - 3 * γ / 4) hDb
  -- a bound for `|x|` on `D` and the `L²` norm of `w`
  obtain ⟨Rx, hRx⟩ := hDb.isCompact_closure.exists_bound_of_continuousOn
    (f := vecNorm (d := d)) ((PiLp.continuous_toLp 2 _).norm.continuousOn)
  have hvn : 0 ≤ vecNorm ξ := by unfold vecNorm; positivity
  set B2 := 1 / 2 * Real.sqrt d * vecNorm ξ + vecNorm ξ * Rx with hB2
  have hB2n : 0 ≤ B2 := by
    obtain ⟨x0, hx0⟩ := (cube_isDomain (0 : Vec d) 0).2.2
    have := (norm_nonneg _).trans (hRx x0 (subset_closure hx0))
    rw [hB2]; positivity
  refine ⟨Real.sqrt d * C0 * vecNorm ξ, B2 + Cg, by positivity, add_nonneg hB2n (ivflux_bound_nonneg hg),
    fun ν ω hK ↦ ?_⟩
  obtain ⟨U, W, hsol, hfn, hgrad, hfU, hgae⟩ := ivneg_affine_solution ν ω ξ
  have hRν := ivbalRoot_nonneg M (ivbalExp M) ν ω
  have hWae : W.toH1Function.toFun =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun x ↦ ivlim_sol 0 ξ ω ν x - vecDot ξ x := by
    filter_upwards [hfU] with x h2
    have h2' : ivlim_sol 0 ξ ω ν x = U.toFun x := h2.symm
    rw [h2', hfn x]; ring
  have hL2 : ‖W.toH1Function.toScalarL2‖ ≤ B2 := by
    obtain ⟨hMp, hS⟩ := ivpre_maxPrinciple ν ω ξ
    have hb : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0), ‖ivlim_sol 0 ξ ω ν x - vecDot ξ x‖ ≤ B2 := by
      filter_upwards [ae_le_lpNorm_exponent_top hMp, ae_restrict_mem hDm] with x hx hxD
      refine (norm_sub_le _ _).trans (add_le_add (hx.trans hS) ?_)
      rw [Real.norm_eq_abs]
      exact (abs_vecDot_le_vecNorm_mul_vecNorm ξ x).trans (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hRx x (subset_closure hxD))) hvn)
    have hms : AEStronglyMeasurable (fun x ↦ ivlim_sol 0 ξ ω ν x - vecDot ξ x) (volume.restrict (cube (0 : Vec d) 0)) :=
      (show AEStronglyMeasurable (ivlim_sol 0 ξ ω ν) _ from hMp.aestronglyMeasurable).sub
        (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)).aestronglyMeasurable
    have hfin : eLpNorm (fun x ↦ ivlim_sol 0 ξ ω ν x - vecDot ξ x) ⊤ (volume.restrict (cube (0 : Vec d) 0)) ≠ ⊤ :=
      by rw [eLpNorm_exponent_top hms]; exact ((eLpNormEssSup_le_of_ae_bound hb).trans_lt ENNReal.ofReal_lt_top).ne
    refine (ivbal_L2_le _ _ hWae hfin).trans (ENNReal.toReal_le_of_le_ofReal hB2n ?_)
    rw [eLpNorm_exponent_top hms]; exact eLpNormEssSup_le_of_ae_bound hb
  have hlift := ivneg_lift hDm hDb hs0.le W (fun _ ↦ C0 * (ivbalRoot M (ivbalExp M) ν ω * vecNorm ξ))
    fun i ↦ h0 M ν ω ξ hK U W hsol hgrad hgae i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (by have := mul_nonneg hC0 (mul_nonneg hRν hvn); linarith)] at hlift
  have hz := ivreg_hasSobolevNormLE_lin 1 1 hlift hg
  refine ⟨_, ivreg_hasSobolevNormLE_le (ivflux_hasSobolevNormLE_mono (s := 3 * γ / 4) (t := 1 - 3 * γ / 4)
    (by linarith [hγ.2]) hz) (B := √↑d * C0 * vecNorm ξ * ivbalRoot M (ivbalExp M) ν ω + (B2 + Cg)) ?_, ?_⟩
  · simp only [abs_one, one_mul]
    have : √↑d * (C0 * (ivbalRoot M (ivbalExp M) ν ω * vecNorm ξ)) = √↑d * C0 * vecNorm ξ * ivbalRoot M (ivbalExp M) ν ω := by ring
    linarith [hL2]
  · filter_upwards [hfU, ae_restrict_mem hDm] with x h1 hxD
    have h1' : ivlim_sol 0 ξ ω ν x = U.toFun x := h1.symm
    rw [h1', hfn x, Set.indicator_of_mem hxD, hgD x hxD]
    ring

end IntermittentField
