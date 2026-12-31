module

public import IntermittentField.Inviscid.Negative.Reg.Converge
public import IntermittentField.Inviscid.Negative.Reg.Carrier
public import IntermittentField.Inviscid.Negative.Path.Negative
import IntermittentField.Inviscid.Negative.Reg.Cutoff
import IntermittentField.Inviscid.Negative.Bridge
import SpontaneousStochasticity.CurrentOperatorLimit.ZeroExtendL2

/-!
# Step 3 of the proof of Theorem 3.1(c), pathwise: the limit lies in `H^{1-s}`

`sections/07-inviscid.tex:173-182`. Fix `ω` and a sequence `ν_k ↓ 0` along which
`K_{a,ν_k}^{1/2} R_{ν_k}` is bounded. By `(e.inv.negative)` and `(e.inv.lift)`
(`ivneg_negative_zero`, `ivneg_lift`) the zero-trace parts `w^{ν_k}` are bounded in `H^{1-s}(ℝ^d)`;
they converge in `L²(D)` to `u⁰_0[ξ] - ℓ_ξ`, whose zero extension is therefore in `H^{1-s}(ℝ^d)` by
lower semicontinuity (SS). Adding a cutoff times `ℓ_ξ` gives an `H^{1-s}(ℝ^d)` function equal to
`u⁰` on `D`. Internal bound, not the formalization of (e.A.signed).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay
open SpontaneousStochasticity SpontaneousStochasticity.CurrentOperatorLimit

namespace IntermittentField

variable {d : ℕ}

local notation "D" => cube (0 : Vec d) 0

/-- A bound on the zero extension of a function equal a.e. on `Q` to one with a Bessel bound. -/
private theorem ivreg_zeroExtend_scalarL2 {Q : Set (Vec d)} (hQ : MeasurableSet Q) {f : ScalarL2 Q}
    {h : Vec d → ℝ} (hf : f =ᵐ[volume.restrict Q] h) {s C : ℝ}
    (H : HasSobolevNormLE s (Q.indicator h) C) : HasSobolevNormLE s (zeroExtend Q f) C := by
  obtain ⟨u, v, hu, hv, hn⟩ := H
  have := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp
    ((ae_eq_restrict_iff_indicator_ae_eq hQ).1 hf)
  refine ⟨u, v, ?_, hv, hn⟩
  filter_upwards [hu, this] with x hx hxe
  exact hx.trans (congrArg Complex.ofReal hxe).symm

/-- **Step 3, pathwise** (07:173-182): if `u` is the inviscid limit at `ξ` and `ν_k ↓ 0` is such that
`K_{a,ν_k} < ∞` and `K_{a,ν_k}^{1/2} R_{ν_k} ≤ c`, then `u` agrees on `D` with a function of
`H^{1-s}(ℝ^d)`, for `0 < s < 1` and `a < 2s`. -/
theorem ivreg_pathwise [NeZero d] {s a : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : a < 2 * s)
    (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) {u : Vec d → ℝ}
    (hu : IsInviscidLimit 0 ξ ω u) (ν : ℕ → {v : ℝ // 0 < v})
    (hν : Tendsto (fun k ↦ (ν k).1) atTop (𝓝 0)) (c : ℝ)
    (hK : ∀ k, ivcoarse_K M a (ν k) ω ≠ ⊤)
    (hc : ∀ k, Real.sqrt (ivcoarse_K M a (ν k) ω).toReal * ivpre_R M (ν k) ω ≤ c) :
    ∃ (f : Vec d → ℝ) (C : ℝ), HasSobolevNormLE (1 - s) f C ∧ f =ᵐ[volume.restrict D] u := by
  obtain ⟨C0, hC0, h0⟩ := ivneg_negative_zero (d := d) hs hs1 ha
  choose U W hsol hfun hgrad hfae hgae using fun k ↦ ivneg_affine_solution (ν k) ω ξ
  have hDm := (cube_isDomain (0 : Vec d) 0).1.measurableSet
  have hDb := (cube_isDomain (0 : Vec d) 0).2.1
  obtain ⟨Uc, hUc, hlim⟩ := ivreg_tendsto_L2 hu ν hν (fun k ↦ (W k).toH1Function) fun k ↦ by
    filter_upwards [hfae k] with x hx
    rw [← hx, hfun k x]; ring
  obtain ⟨N, hN⟩ := hlim.norm.bddAbove_range
  have hvn : 0 ≤ vecNorm ξ := by unfold vecNorm; positivity
  have hk k : HasSobolevNormLE (1 - s) (zeroExtend D (W k).toH1Function.toScalarL2)
      (N + Real.sqrt (∑ _i : Fin d, (C0 * (c * vecNorm ξ)) ^ 2)) := by
    refine ivreg_zeroExtend_scalarL2 hDm (H1Function.coeFn_toScalarL2 (W k).toH1Function)
      (ivreg_hasSobolevNormLE_le (ivneg_lift hDm hDb hs.le (W k) (fun _ ↦ C0 * (c * vecNorm ξ))
        fun i ↦ ivreg_hasSobolevNormLE_le (h0 M (ν k) ω ξ (hK k) (U k) (W k) (hsol k) (hgrad k)
          (hgae k) i) ?_) ?_)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc k) hvn) hC0
    · exact add_le_add_left (hN ⟨k, rfl⟩) _
  have hlow := hasSobolevNormLE_zeroExtend_of_tendsto hDm (1 - s) _ Uc hlim _ hk
  obtain ⟨g, Cg, hg, hgD⟩ := ivreg_hasSobolevNormLE_affine ξ (1 - s) hDb
  refine ⟨_, _, ivreg_hasSobolevNormLE_lin 1 1 hlow hg, ?_⟩
  filter_upwards [hUc, self_mem_ae_restrict hDm] with x hx hxD
  rw [zeroExtend, Set.indicator_of_mem hxD, hx, hgD x hxD]
  ring

end IntermittentField
