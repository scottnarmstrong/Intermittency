module

public import IntermittentField.Signed.DR.Potential
public import IntermittentField.Signed.Mollify.Norm
import SpontaneousStochasticity.Endpoint.FrozenMultiplier
import IntermittentField.Inviscid.Balance.Flux.Pairing
import IntermittentField.Inviscid.Negative.Reg.Carrier

/-!
# `S_ε u_ξ ∇χ → u_ξ ∇χ` in `H^{s₀}`

`sections/07-inviscid.tex:225`. For `χ ∈ C_c^∞(D)`, on `Ω₂`: `u_ξ` agrees a.e. on `D` with `f ∈ H^{s₀}(ℝ^d)`
(`sgdr_potential`), so for small `ε`, `(S_ε u_ξ - u_ξ) ∂_lχ = (S_ε f - f) ∂_lχ` a.e., where `S_ε f → f` strongly in
`H^{s₀}` (`sgmol_tendsto`) and multiplication by the Lipschitz function `∂_lχ` is bounded on `H^{s₀}`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology SpontaneousStochasticity Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
/-- `S_ε` only sees a function on the ball: if `f = u` a.e. on `O` and `B(x, ε) ⊆ O`, then `S_ε f (x) = S_ε u (x)`. -/
theorem sgdr_sgmolS_congr {ρ : E → ℝ} (hsupp : tsupport ρ ⊆ ball 0 1) {ε : ℝ} (hε : 0 < ε) {O : Set E}
    {f u : E → ℝ} (hfu : ∀ᵐ z, z ∈ O → f z = u z) {x : E} (hx : ball x ε ⊆ O) :
    sgmolS ρ ε f x = sgmolS ρ ε u x := by
  refine integral_congr_ae ?_
  filter_upwards [hfu] with z hz
  by_cases hzb : z ∈ ball x ε
  · rw [hz (hx hzb)]
  · have : sgmolRho ρ ε (x - z) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h ↦ hzb ?_
      have := tsupport_sgmolRho_subset hsupp hε h
      rw [mem_ball_zero_iff] at this
      rw [mem_ball, dist_comm, dist_eq_norm]
      exact this
    rw [this, zero_mul, zero_mul]

/-- **`S_ε u_ξ ∂_lχ → u_ξ ∂_lχ` in `H^{s₀}`** (07:225), for every mollifier `ρ`. -/
theorem sgdr_conv (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) {ξ : Vec d} (hu : ∃! u, IsInviscidLimit 0 ξ ω u)
    {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hnn : ∀ x, 0 ≤ ρ x) (hint : ∫ x, ρ x = 1)
    (hsupp : tsupport ρ ⊆ ball 0 1) {χ : E → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχD : tsupport χ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0) (l : Fin d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasSobolevNormLE (3 * M.gamma / 4)
      (fun y : Vec d ↦ sgmolS ρ ε (fun x ↦ inviscidSolution 0 ξ ω (WithLp.ofLp x)) (WithLp.toLp 2 y) *
          fderiv ℝ χ (WithLp.toLp 2 y) (EuclideanSpace.single l 1) -
        inviscidSolution 0 ξ ω y * fderiv ℝ χ (WithLp.toLp 2 y) (EuclideanSpace.single l 1)) δ := by
  have hs0 : 0 < 3 * M.gamma / 4 := by linarith [hγ.1]
  have hs1 : 3 * M.gamma / 4 < 1 := by linarith [hγ.2]
  obtain ⟨f, C, hf, hfu⟩ := sgdr_potential M hγ σ₀ hω hu
  set dχ : E → ℝ := fun x ↦ fderiv ℝ χ x (EuclideanSpace.single l 1) with hdχ
  have hζ : ContDiff ℝ 1 dχ := (hχ.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have hζc : HasCompactSupport dχ := hχc.fderiv_apply ℝ _
  obtain ⟨Cm, hCm, hmul⟩ := Endpoint.exists_hasSobolevNormLE_multiplier (d := d) (θ := 3 * M.gamma / 4) (β := 1)
    hs0 hs1 le_rfl
  obtain ⟨L, hL⟩ := hζ.lipschitzWith_of_hasCompactSupport hζc one_ne_zero
  obtain ⟨B, hB⟩ := hζc.exists_bound_of_continuous hζ.continuous
  set Mb := max B (L : ℝ) with hMb
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans ((hB 0).trans (le_max_left _ _))
  have hCM : 0 ≤ Cm * Mb := mul_nonneg hCm hMb0
  have hδ' : 0 < δ / (Cm * Mb + 1) := by positivity
  have hDo : IsOpen (WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 : Set E) :=
    (cube_isDomain (0 : Vec d) 0).1.preimage (PiLp.continuous_ofLp 2 _)
  obtain ⟨r, hr, hrO⟩ := hχc.isCompact.exists_thickening_subset_open hDo hχD
  have e1 := sgmol_tendsto hρ hnn hint hsupp (3 * M.gamma / 4) (f := fun x : E ↦ f (WithLp.ofLp x)) hf hδ'
  filter_upwards [e1, Ioo_mem_nhdsGT hr] with ε h1 h2
  have hε : 0 < ε := h2.1
  have hbd := (hmul (fun y ↦ dχ (WithLp.toLp 2 y)) Mb hMb0 (hζ.continuous.comp (PiLp.continuous_toLp 2 _))
    (fun y ↦ (hB _).trans (le_max_left _ _)) (fun x y ↦ ?_) _ _).1 h1
  · refine ivflux_hasSobolevNormLE_congr (ivreg_hasSobolevNormLE_le hbd ?_) ?_
    · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    · have hD := (cube_isDomain (0 : Vec d) 0).1.measurableSet
      have h3 := (ae_restrict_iff' hD).1 hfu
      have h4 : ∀ᵐ z : E, WithLp.ofLp z ∈ cube (0 : Vec d) 0 →
          f (WithLp.ofLp z) = inviscidSolution 0 ξ ω (WithLp.ofLp z) :=
        (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae h3
      filter_upwards [h3] with y hy
      by_cases hb : dχ (WithLp.toLp 2 y) = 0
      · simp [hdχ] at hb ⊢
        simp [hb]
      · have hmem : WithLp.toLp 2 y ∈ tsupport χ :=
          tsupport_fderiv_apply_subset ℝ _ (subset_tsupport _ (Function.mem_support.2 hb))
        have hball : ball (WithLp.toLp 2 y) ε ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 := fun z hz ↦ by
          refine hrO ?_
          rw [mem_thickening_iff]
          exact ⟨_, hmem, by simpa [dist_comm] using lt_trans (mem_ball.1 hz) h2.2⟩
        have := sgdr_sgmolS_congr hsupp hε h4 hball
        simp only [this, hy (hχD hmem)]
        ring
  · calc ‖dχ y - dχ x‖ ≤ L * ‖y - x‖ := hL.norm_sub_le y x
      _ ≤ Mb * ‖y - x‖ ^ (1 : ℝ) := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end IntermittentField
