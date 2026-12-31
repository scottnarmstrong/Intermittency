module

public import MatrixChaos.Composition.BackInv.Step.Cond
public import MatrixChaos.Frozen.Defs.compSigma

/-! # One-step error of the Euler schemes at a random point of the future

`IsCompNoise.condExp_norm_backInvStep_rpow_le` and `IsCompNoise.norm_condExp_backInvStep_le`: for
`Z` measurable for a σ-algebra `𝒢 ≤ 𝓕_{t_{j+1}, t}` (the noise on `[t_{j+1}, t]`, independent of the
increment on `[t_j, t_{j+1}]`), `E[‖e_j(Z)‖^p | 𝒢] ≤ C δ^p` and `‖E[e_j(Z) | 𝒢]‖ ≤ C δ^{3/2}` a.s., with
`δ = (t - s)/N`, uniformly in `N ≥ 1`, `j < N`, `Z` and `𝒢`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

namespace MatrixChaos

variable {d : ℕ} {Ω : Type u} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **Random point, conditional `p`-th moment.** -/
theorem IsCompNoise.condExp_norm_backInvStep_rpow_le [IsProbabilityMeasure P]
    (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ}
    (hg : Continuous g) {s t : ℝ≥0} (hst : s ≤ t) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N j : ℕ), 0 < N → j < N →
      𝒢 ≤ compSigma P W (s + (j + 1) * (t - s) / N) t →
      ∀ {Z : Ω → EuclideanSpace ℝ (Fin d)}, Measurable[𝒢] Z →
      Integrable (fun ω => ‖backInvStep W g s t N j ω (Z ω)‖ ^ p) P ∧
      P[fun ω => ‖backInvStep W g s t N j ω (Z ω)‖ ^ p | 𝒢] ≤ᵐ[P]
        fun _ => C * (((t - s : ℝ≥0) : ℝ) / N) ^ p := by
  obtain ⟨B, hB⟩ := backInv_exists_sqrt_bound hg s t
  have hdr := hW.isFlowDriver_rev hd hQ t
  obtain ⟨C, hC0, hC⟩ := hdr.exists_lintegral_stepErr_pow_le B hp
  refine ⟨C, hC0, fun N j hN hj h𝒢 Z hZ => ?_⟩
  obtain ⟨hab, hbt, hba⟩ := euler_step_times hst hN hj
  have hat : s + j * (t - s) / N ≤ t := hab.trans hbt
  have hδ : ((((t - (s + j * (t - s) / N)) - (t - (s + (j + 1) * (t - s) / N)) : ℝ≥0)) : ℝ) =
      ((t - s : ℝ≥0) : ℝ) / N := by
    rw [tsub_tsub_tsub_cancel_left hbt, hba, NNReal.coe_div, NNReal.coe_natCast]
  have h𝒢' : 𝒢 ≤ compSigma P W (t - (t - (s + (j + 1) * (t - s) / N))) t := by
    rwa [tsub_tsub_cancel_of_le hbt]
  have key := hdr.condExp_norm_stepErr_pow_le (u := t - (s + (j + 1) * (t - s) / N))
    (u' := t - (s + j * (t - s) / N)) zero_le (tsub_le_tsub_left hab t) tsub_le_self
    (β := Real.sqrt (g (s + j * (t - s) / N))) (p := p) (K := C * (((t - s : ℝ≥0) : ℝ) / N) ^ p)
    (by positivity)
    (fun y => by
      have := hC (t - (s + (j + 1) * (t - s) / N)) (t - (s + j * (t - s) / N)) zero_le
        (tsub_le_tsub_left hab t) tsub_le_self _ (hB _ ⟨le_self_add, hat⟩) y
      rwa [hδ] at this)
    h𝒢' hZ
  simp only [revNoise_increment hat hbt] at key
  simpa only [backInvStep_eq_stepErr] using key

/-- **Random point, conditional mean.** The first-order terms cancel by divergence-freeness. -/
theorem IsCompNoise.norm_condExp_backInvStep_le [IsProbabilityMeasure P]
    (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ}
    (hg : Continuous g) {s t : ℝ≥0} (hst : s ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N j : ℕ), 0 < N → j < N →
      𝒢 ≤ compSigma P W (s + (j + 1) * (t - s) / N) t →
      ∀ {Z : Ω → EuclideanSpace ℝ (Fin d)}, Measurable[𝒢] Z →
      Integrable (fun ω => backInvStep W g s t N j ω (Z ω)) P ∧
      ∀ᵐ ω ∂P, ‖(P[fun ω => backInvStep W g s t N j ω (Z ω) | 𝒢]) ω‖ ≤
        C * (((t - s : ℝ≥0) : ℝ) / N) ^ ((3 : ℝ) / 2) := by
  obtain ⟨B, hB⟩ := backInv_exists_sqrt_bound hg s t
  have hdr := hW.isFlowDriver_rev hd hQ t
  obtain ⟨C₁, hC₁0, hC₁⟩ := hdr.exists_lintegral_stepErr_pow_le B (p := 1) le_rfl
  obtain ⟨C₃, hC₃0, hC₃⟩ := hdr.exists_norm_integral_stepErr_le B
  refine ⟨d * C₃, by positivity, fun N j hN hj h𝒢 Z hZ => ?_⟩
  obtain ⟨hab, hbt, hba⟩ := euler_step_times hst hN hj
  have hat : s + j * (t - s) / N ≤ t := hab.trans hbt
  have hδ : ((((t - (s + j * (t - s) / N)) - (t - (s + (j + 1) * (t - s) / N)) : ℝ≥0)) : ℝ) =
      ((t - s : ℝ≥0) : ℝ) / N := by
    rw [tsub_tsub_tsub_cancel_left hbt, hba, NNReal.coe_div, NNReal.coe_natCast]
  have h𝒢' : 𝒢 ≤ compSigma P W (t - (t - (s + (j + 1) * (t - s) / N))) t := by
    rwa [tsub_tsub_cancel_of_le hbt]
  have key := hdr.norm_condExp_stepErr_le (u := t - (s + (j + 1) * (t - s) / N))
    (u' := t - (s + j * (t - s) / N)) zero_le (tsub_le_tsub_left hab t) tsub_le_self
    (β := Real.sqrt (g (s + j * (t - s) / N)))
    (K := C₃ * (((t - s : ℝ≥0) : ℝ) / N) ^ ((3 : ℝ) / 2))
    (K₁ := C₁ * (((t - s : ℝ≥0) : ℝ) / N) ^ 1) (by positivity)
    (fun y => by
      have := hC₁ (t - (s + (j + 1) * (t - s) / N)) (t - (s + j * (t - s) / N)) zero_le
        (tsub_le_tsub_left hab t) tsub_le_self _ (hB _ ⟨le_self_add, hat⟩) y
      rwa [hδ] at this)
    (fun y => by
      have := (hC₃ (t - (s + (j + 1) * (t - s) / N)) (t - (s + j * (t - s) / N)) zero_le
        (tsub_le_tsub_left hab t) tsub_le_self _ (hB _ ⟨le_self_add, hat⟩) y).2
      rwa [hδ] at this)
    h𝒢' hZ
  simp only [revNoise_increment hat hbt] at key
  simp only [backInvStep_eq_stepErr]
  refine ⟨key.1, key.2.mono fun ω hω => hω.trans (le_of_eq ?_)⟩
  ring

end MatrixChaos
