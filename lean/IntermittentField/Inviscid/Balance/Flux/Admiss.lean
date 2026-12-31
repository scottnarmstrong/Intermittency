module

public import IntermittentField.Inviscid.Balance.Flux.Defs
import IntermittentField.Inviscid.Balance.Flux.Norm
import IntermittentField.Inviscid.Negative.Reg.Limit
import SpontaneousStochasticity.Endpoint.FrozenMultiplier

/-!
# `u_ξ ∇χ` is an admissible test field (Lemma 7.3, (e.inv.I))

`sections/07-inviscid.tex:196-199`. On `Ω₂`, `u_ξ = u⁰_0[ξ]` agrees on `D` with a function of `H^{1-s₀}(ℝ^d)`
(`ivreg_pathwise` along a subsequence of `ν_n` on which `√K R` is bounded, from the `liminf` of `Ω₂`), and
`H^{1-s₀} ⊆ H^{s₀}`; multiplying by `∂_iχ ∈ C^∞_c(D)` gives `ivbal_I_admissible`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

local notation "D" => cube (0 : Vec d) 0

/-- The chosen inviscid solution is an inviscid limit when one exists uniquely. -/
theorem ivbal_inviscidSolution_spec {ξ : Vec d} {ω : ℤ → ShellField d} (hu : ∃! u, IsInviscidLimit 0 ξ ω u) :
    IsInviscidLimit 0 ξ ω (inviscidSolution 0 ξ ω) := by
  unfold inviscidSolution
  simp only [hu, dite_true]
  exact (Classical.choose_spec hu).1

/-- On `Ω₂`, `√K_{a,ν_{φ k}} R_{ν_{φ k}}` is bounded along a subsequence (the `liminf` of 07:206). -/
theorem ivbal_subseq (M : ABKModel d) (σ₀ : {v : ℝ // 0 < v}) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbalEvent M σ₀) : ∃ (c : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k,
      Real.sqrt (ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ (φ k)) ω).toReal * ivpre_R M (ivbalNu σ₀ (φ k)) ω ≤ c := by
  obtain ⟨-, hK, hl, -⟩ := hω
  set f := fun n ↦ ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ n) ω + ENNReal.ofReal (ivpre_R M (ivbalNu σ₀ n) ω) ^ 2
  have hb : liminf f atTop < liminf f atTop + 1 := ENNReal.lt_add_right hl one_ne_zero
  obtain ⟨φ, hφ, hP⟩ := Filter.extraction_of_frequently_atTop
    (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hb)
  refine ⟨(liminf f atTop + 1).toReal, φ, hφ, fun k ↦ ?_⟩
  have hlt : f (φ k) ≤ liminf f atTop + 1 := (hP k).le
  have hR := ivpre_one_le_R M (ivbalNu σ₀ (φ k)) ω
  have hfin : f (φ k) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hK _, ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hl, ENNReal.one_ne_top⟩) hlt
  rw [ENNReal.toReal_add (hK _) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by linarith)] at h1
  refine le_trans ?_ h1
  set K := (ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ (φ k)) ω).toReal
  nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a := ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ (φ k)) ω)),
    Real.sqrt_nonneg K, sq_nonneg (Real.sqrt K - ivpre_R M (ivbalNu σ₀ (φ k)) ω),
    ENNReal.toReal_nonneg (a := ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ (φ k)) ω)]

/-- **`u_ξ ∇χ` is admissible** (07:197-199): on `Ω₂`, for `χ ∈ C^∞_c(D)`, the components `u_ξ ∂_iχ` are in
`H^{s₀}(ℝ^d)` and the field has compact support in `D`. -/
theorem ivbal_I_admissible (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) {ξ : Vec d} (hu : ∃! u, IsInviscidLimit 0 ξ ω u)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ D) :
    ivbalAdmissible M.gamma fun x i ↦ inviscidSolution 0 ξ ω x * fderiv ℝ χ x (basisVec i) := by
  have hDm := (cube_isDomain (0 : Vec d) 0).1.measurableSet
  obtain ⟨c, φ, hφ, hc'⟩ := ivbal_subseq M σ₀ hω
  obtain ⟨f, C, hf, hfu⟩ := ivreg_pathwise (s := 3 * M.gamma / 4) (a := ivbalExp M) (by linarith [hγ.1])
    (by linarith [hγ.2]) (by rw [ivbalExp]; linarith [hγ.1]) M ω ξ (ivbal_inviscidSolution_spec hu)
    (fun k ↦ ivbalNu σ₀ (φ k))
    ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).comp hφ.tendsto_atTop) c
    (fun k ↦ hω.2.1 _) hc'
  have hf' : HasSobolevNormLE (3 * M.gamma / 4) f C :=
    ivflux_hasSobolevNormLE_mono (by linarith [hγ.2]) hf
  have hζ i : ContDiff ℝ 1 fun x ↦ fderiv ℝ χ x (basisVec i) :=
    (hχ.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have hζc i : HasCompactSupport fun x ↦ fderiv ℝ χ x (basisVec i) := hc.fderiv_apply ℝ _
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · obtain ⟨Cm, -, hmul⟩ := Endpoint.exists_hasSobolevNormLE_multiplier (d := d) (θ := 3 * M.gamma / 4) (β := 1)
      (by linarith [hγ.1]) (by linarith [hγ.2]) le_rfl
    obtain ⟨L, hL⟩ := (hζ i).lipschitzWith_of_hasCompactSupport (hζc i) one_ne_zero
    obtain ⟨B, hB⟩ := (hζc i).exists_bound_of_continuous (hζ i).continuous
    have hB0 : 0 ≤ max B (L : ℝ) := (norm_nonneg _).trans ((hB 0).trans (le_max_left _ _))
    refine ⟨_, ivflux_hasSobolevNormLE_congr ((hmul _ (max B L) hB0 (hζ i).continuous
      (fun x ↦ (hB x).trans (le_max_left _ _)) (fun x y ↦ ?_) f C).1 hf') ?_⟩
    · rw [Real.rpow_one]
      refine (hL.norm_sub_le _ _).trans (mul_le_mul (le_max_right _ _) ?_ (norm_nonneg _) hB0)
      change ‖WithLp.ofLp y - WithLp.ofLp x‖ ≤ ‖y - x‖
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ PiLp.norm_apply_le (y - x) j
    · have h1 := (ae_restrict_iff' hDm).1 hfu
      filter_upwards [h1] with x hx
      by_cases hxD : x ∈ D
      · simp [hx hxD, mul_comm]
      · have : fderiv ℝ χ x (basisVec i) = 0 := by
          have := image_eq_zero_of_notMem_tsupport (f := fun x ↦ fderiv ℝ χ x (basisVec i))
            (fun hx' ↦ hxD (hs (tsupport_fderiv_apply_subset ℝ _ hx')))
          simpa using this
        simp [this]
  · refine HasCompactSupport.intro hc fun x hx ↦ ?_
    have : fderiv ℝ χ x = 0 := Function.notMem_support.1 fun h ↦ hx (support_fderiv_subset ℝ h)
    ext i
    simp [this]
  · refine (closure_minimal (fun x hx ↦ support_fderiv_subset ℝ ?_) (isClosed_tsupport χ)).trans hs
    intro h
    exact hx (by ext i; simp [h])

end IntermittentField
