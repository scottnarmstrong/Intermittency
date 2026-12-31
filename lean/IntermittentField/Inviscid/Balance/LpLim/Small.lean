module

public import IntermittentField.Inviscid.Balance.Lp.Pair
public import IntermittentField.Inviscid.Balance.LpLim.Ext
public import IntermittentField.Inviscid.Balance.LpLim.Mult
import IntermittentField.Inviscid.Balance.Event.Prob
import IntermittentField.Inviscid.Balance.Flux.Mol
import IntermittentField.Inviscid.Limit.Sup
import IntermittentField.Inviscid.Negative.Path.Finite
import IntermittentField.Inviscid.Selection.Linf

/-!
# The local energy at two viscosities is small on a good event (Lemma 7.3, (e.inv.error))

`sections/07-inviscid.tex:206-211`. `ivbal_diff_small`: given `ε > 0`, bounds `A, S, L`, there are `δ, ν₁ > 0` such
that `|E_ν - E_μ| ≤ ε` whenever `ν, μ ≤ ν₁`, `σ̄_0 ≤ S`, `K_{a,·} + R_·² ≤ A` at both, the multiplier event
`ivbalGood M χ L` holds and `‖u^ν - u^μ‖_{L^∞(D)} ≤ δ`. It combines `ivbal_energy_diff`, `ivbal_extension` (the factor
`‖ζ u^μ‖`), the molecular bound `ivbal_mol_bound` and the continuity at `0` of `Δ ↦ (2πΔ)^θ`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `K_{a,ν} + R_ν²`, the random variable of (e.inv.liminf). -/
@[expose] noncomputable def ivbalY (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ivcoarse_K M (ivbalExp M) ν ω + ENNReal.ofReal (ivpre_R M ν ω) ^ 2

theorem ivbal_measurable_Y (M : ABKModel d) (ν : {v : ℝ // 0 < v}) : Measurable (ivbalY M ν) :=
  (ivneg_measurable_K M _ ν).add ((ENNReal.measurable_ofReal.comp (ivpre_measurable_R M ν)).pow_const 2)

/-- `ω ↦ ‖u^ν - u^μ‖_{L^∞(D)}` is measurable, for every slope. -/
theorem ivbal_measurable_diff (ν μ : {v : ℝ // 0 < v}) (ξ : Vec d) : Measurable fun ω ↦ ivbalDiff ν μ ω ξ := by
  have e : (fun ω ↦ ivbalDiff ν μ ω ξ) = fun ω ↦ ivselA_linf (ivderiv_w ξ ω ν.1 - ivderiv_w ξ ω μ.1) :=
    funext fun ω ↦ ivselA_eLpNorm_diff _ ω _ _
  rw [e]
  exact ivlim_measurable_diff _ _ _

/-- On `{Y ≤ A}`: `K < ∞`, `R ≤ A` and `ρ ≤ A`. -/
theorem ivbalY_le (M : ABKModel d) {ν : {v : ℝ // 0 < v}} {ω : ℤ → ShellField d} {A : ℝ} (hA : 1 ≤ A)
    (h : ivbalY M ν ω ≤ ENNReal.ofReal A) :
    ivcoarse_K M (ivbalExp M) ν ω ≠ ⊤ ∧ ivpre_R M ν ω ≤ A ∧ ivbalRoot M (ivbalExp M) ν ω ≤ A := by
  have hR := ivpre_one_le_R M ν ω
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_self_add).trans h), ?_, ?_⟩
  · have h2 : ENNReal.ofReal (ivpre_R M ν ω ^ 2) ≤ ENNReal.ofReal A := by
      rw [ENNReal.ofReal_pow (by linarith)]; exact (le_add_self).trans h
    have := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h2
    nlinarith
  · exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 ((ivbal_sqrt_mul_le _ hR).trans h)

/-- **The pathwise bound**: for `ν, μ`, with `K + R² ≤ A` at both and the multiplier event `ivbalGood M χ L`,
`|E_ν - E_μ| ≤ (√ν + √μ) W + b τ(Δ) + a (Δ + √d τ(Δ))`, `τ(Δ) = k (2πΔ)^θ`, `Δ = ‖u^ν - u^μ‖_{L^∞(D)}`;
the constants `W, k, b, a ≥ 0` do not depend on `ω, ν, μ`. -/
theorem ivbal_path_bound (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (ξ : Vec d) {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ (cube (0 : Vec d) 0)) (L A S : ℝ) (hS0 : 0 ≤ S)
    (hA : 1 ≤ A) :
    ∃ W k b a : ℝ, 0 ≤ W ∧ ∀ ω : ℤ → ShellField d, ivbalGood M χ L ω → ∀ ν μ : {v : ℝ // 0 < v},
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 ≤ S → sigmaBar { M with nu := μ.1, nu_pos := μ.2 } 0 ≤ S →
      ivbalY M ν ω ≤ ENNReal.ofReal A → ivbalY M μ ω ≤ ENNReal.ofReal A →
      |(∫ x in (cube (0 : Vec d) 0), χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)) -
        ∫ x in (cube (0 : Vec d) 0), χ x * μ.1 * vecNormSq (ivbalGrad μ ω ξ x)| ≤ (Real.sqrt ν.1 + Real.sqrt μ.1) * W +
          (b * (k * (2 * Real.pi * (ivbalDiff ν μ ω ξ).toReal) ^ ivbalTheta M.gamma) +
            a * ((ivbalDiff ν μ ω ξ).toReal + Real.sqrt d *
              (k * (2 * Real.pi * (ivbalDiff ν μ ω ξ).toReal) ^ ivbalTheta M.gamma))) := by
  obtain ⟨C0, C1, C2, hC0, hC1, hC2, hE⟩ := ivbal_energy_diff M hγ
  obtain ⟨c₀, c₁, hc₀, hc₁, hext⟩ := ivbal_extension M hγ ξ
  obtain ⟨Cm, hCm, hmult⟩ := ivbalGood_multOK M hγ
  have hθ0 : 0 < ivbalTheta M.gamma := div_pos (by linarith [hγ.1]) (by linarith [hγ.2])
  have hθ1 : ivbalTheta M.gamma < 1 := (div_lt_one (by linarith [hγ.2])).2 (by linarith [hγ.1])
  obtain ⟨Bχ, hBχ0, hBχ⟩ := ivbal_gradSq_bound hχ hc
  have hξq : 0 ≤ vecNormSq ξ := by unfold vecNormSq vecDot; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hvn : 0 ≤ vecNorm ξ := by unfold vecNorm; positivity
  refine ⟨A / 2 * (S * vecNormSq ξ + (1 / 2 * Real.sqrt d * vecNorm ξ) ^ 2 * Bχ),
    (C1 * (2 * A * vecNorm ξ)) ^ (1 - ivbalTheta M.gamma), d * d * (Cm * L) * (c₀ * A + c₁),
    d * (C0 * (A * vecNorm ξ) + vecNorm ξ * C2) * d * (Cm * L), by positivity, fun ω hg ν μ hSν hSμ hYν hYμ ↦ ?_⟩
  obtain ⟨hKν, hRν, hρν⟩ := ivbalY_le M hA hYν
  obtain ⟨hKμ, hRμ, hρμ⟩ := ivbalY_le M hA hYμ
  have hmOK : ivbalMultOK M χ (Cm * L) ω := hmult hχ hg
  have hm0 : 0 ≤ Cm * L := hmOK.1
  obtain ⟨f, hf, hfu⟩ := hext μ ω hKμ
  have h := hE ω ξ hχ hc hs hmOK ν μ hKν hKμ f hf hfu
  have hmol {κ : {v : ℝ // 0 < v}} (hS : sigmaBar { M with nu := κ.1, nu_pos := κ.2 } 0 ≤ S)
      (hR : ivpre_R M κ ω ≤ A) :
      |κ.1 * ∫ x in (cube (0 : Vec d) 0), vecDot (ivbalGrad κ ω ξ x)
        (fun i ↦ ivlim_sol 0 ξ ω κ x * fderiv ℝ χ x (basisVec i))| ≤ Real.sqrt κ.1 *
          (A / 2 * (S * vecNormSq ξ + (1 / 2 * Real.sqrt d * vecNorm ξ) ^ 2 * Bχ)) := by
    have h := ivbal_mol_bound M κ ω ξ (fun x i ↦ fderiv ℝ χ x (basisVec i)) hBχ
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    have h1 := ivpre_one_le_R M κ ω
    have h2 : 0 ≤ (1 / 2 * Real.sqrt d * vecNorm ξ) ^ 2 * Bχ := by positivity
    have h3 : 0 ≤ sigmaBar { M with nu := κ.1, nu_pos := κ.2 } 0 := (Annealed.sigmaBar _ _).2.le
    have := Real.sqrt_nonneg κ.1
    calc Real.sqrt κ.1 * ivpre_R M κ ω / 2 * (sigmaBar { M with nu := κ.1, nu_pos := κ.2 } 0 * vecNormSq ξ +
          (1 / 2 * Real.sqrt d * vecNorm ξ) ^ 2 * Bχ)
        ≤ (Real.sqrt κ.1 * A / 2) * (S * vecNormSq ξ + (1 / 2 * Real.sqrt d * vecNorm ξ) ^ 2 * Bχ) :=
          mul_le_mul (by gcongr) (by gcongr) (by positivity) (by positivity)
      _ = _ := by ring
  have ht : ivbalT M C1 ν μ ω ξ ≤ (C1 * (2 * A * vecNorm ξ)) ^ (1 - ivbalTheta M.gamma) *
      (2 * Real.pi * (ivbalDiff ν μ ω ξ).toReal) ^ ivbalTheta M.gamma := by
    have hb0 : 0 ≤ C1 * ((ivbalRoot M (ivbalExp M) ν ω + ivbalRoot M (ivbalExp M) μ ω) * vecNorm ξ) :=
      mul_nonneg hC1 (mul_nonneg (add_nonneg (ivbalRoot_nonneg M (ivbalExp M) ν ω) (ivbalRoot_nonneg M (ivbalExp M) μ ω)) hvn)
    unfold ivbalT
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb0 ?_ (by linarith)) (by positivity)
    calc C1 * ((ivbalRoot M (ivbalExp M) ν ω + ivbalRoot M (ivbalExp M) μ ω) * vecNorm ξ) ≤ C1 * ((A + A) * vecNorm ξ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add hρν hρμ) hvn) hC1
      _ = C1 * (2 * A * vecNorm ξ) := by ring
  have ht0 := ivbalT_nonneg M hC1 ν μ ω ξ
  have hΔ0 : 0 ≤ (ivbalDiff ν μ ω ξ).toReal := ENNReal.toReal_nonneg
  have hcF : c₀ * ivbalRoot M (ivbalExp M) μ ω + c₁ ≤ c₀ * A + c₁ := by linarith [mul_le_mul_of_nonneg_left hρμ hc₀]
  have ha : C0 * (ivbalRoot M (ivbalExp M) ν ω * vecNorm ξ) + vecNorm ξ * C2 ≤ C0 * (A * vecNorm ξ) + vecNorm ξ * C2 := by
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρν hvn) hC0]
  have ha0 : 0 ≤ C0 * (ivbalRoot M (ivbalExp M) ν ω * vecNorm ξ) + vecNorm ξ * C2 := by
    have := ivbalRoot_nonneg M (ivbalExp M) ν ω; positivity
  have hcFn := ivflux_bound_nonneg hf
  have hbd : (d : ℝ) * (ivbalT M C1 ν μ ω ξ * (d * (Cm * L * (c₀ * ivbalRoot M (ivbalExp M) μ ω + c₁))) +
      (C0 * (ivbalRoot M (ivbalExp M) ν ω * vecNorm ξ) + vecNorm ξ * C2) *
        (d * (Cm * L * ((ivbalDiff ν μ ω ξ).toReal + Real.sqrt d * ivbalT M C1 ν μ ω ξ)))) ≤
      d * d * (Cm * L) * (c₀ * A + c₁) * ((C1 * (2 * A * vecNorm ξ)) ^ (1 - ivbalTheta M.gamma) *
        (2 * Real.pi * (ivbalDiff ν μ ω ξ).toReal) ^ ivbalTheta M.gamma) +
      d * (C0 * (A * vecNorm ξ) + vecNorm ξ * C2) * d * (Cm * L) * ((ivbalDiff ν μ ω ξ).toReal + Real.sqrt d *
        ((C1 * (2 * A * vecNorm ξ)) ^ (1 - ivbalTheta M.gamma) *
          (2 * Real.pi * (ivbalDiff ν μ ω ξ).toReal) ^ ivbalTheta M.gamma)) := by
    have e : (d : ℝ) * (ivbalT M C1 ν μ ω ξ * (d * (Cm * L * (c₀ * ivbalRoot M (ivbalExp M) μ ω + c₁))) +
        (C0 * (ivbalRoot M (ivbalExp M) ν ω * vecNorm ξ) + vecNorm ξ * C2) *
          (d * (Cm * L * ((ivbalDiff ν μ ω ξ).toReal + Real.sqrt d * ivbalT M C1 ν μ ω ξ)))) =
        d * d * (Cm * L) * (c₀ * ivbalRoot M (ivbalExp M) μ ω + c₁) * ivbalT M C1 ν μ ω ξ +
        d * (C0 * (ivbalRoot M (ivbalExp M) ν ω * vecNorm ξ) + vecNorm ξ * C2) * d * (Cm * L) *
          ((ivbalDiff ν μ ω ξ).toReal + Real.sqrt d * ivbalT M C1 ν μ ω ξ) := by ring
    rw [e]
    gcongr
  have hm1 := hmol hSν hRν
  have hm2 := hmol hSμ hRμ
  linarith [h, hm1, hm2, hbd]

omit [NeZero d] in
/-- `Δ ↦ b τ + a (Δ + e τ)`, `τ = k (2πΔ)^θ`, is small near `0`. -/
theorem ivbal_small_choose {θ k b a e ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ δ →
      b * (k * (2 * Real.pi * Δ) ^ θ) + a * (Δ + e * (k * (2 * Real.pi * Δ) ^ θ)) < ε := by
  have hτ : ContinuousAt (fun Δ : ℝ ↦ k * (2 * Real.pi * Δ) ^ θ) 0 :=
    continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inr hθ.le))
  have hF : ContinuousAt (fun Δ : ℝ ↦ b * (k * (2 * Real.pi * Δ) ^ θ) +
      a * (Δ + e * (k * (2 * Real.pi * Δ) ^ θ))) 0 := by fun_prop
  obtain ⟨r, hr, hrF⟩ := Metric.eventually_nhds_iff.1
    (hF.eventually_lt continuousAt_const (show _ < ε by simp [Real.zero_rpow hθ.ne', hε]))
  exact ⟨r / 2, by positivity, fun Δ h0 h1 ↦ hrF (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; linarith)⟩

/-- **The local energy at two viscosities is small on a good event** (07:206-211). -/
theorem ivbal_diff_small (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (ξ : Vec d) {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ (cube (0 : Vec d) 0)) (L A S : ℝ) (hS0 : 0 ≤ S)
    (hA : 1 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ν₁ : ℝ, 0 < δ ∧ 0 < ν₁ ∧ ∀ ω : ℤ → ShellField d, ivbalGood M χ L ω → ∀ ν μ : {v : ℝ // 0 < v},
      ν.1 ≤ ν₁ → μ.1 ≤ ν₁ → sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 ≤ S →
      sigmaBar { M with nu := μ.1, nu_pos := μ.2 } 0 ≤ S → ivbalY M ν ω ≤ ENNReal.ofReal A →
      ivbalY M μ ω ≤ ENNReal.ofReal A → ivbalDiff ν μ ω ξ ≤ ENNReal.ofReal δ →
      |(∫ x in (cube (0 : Vec d) 0), χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)) -
        ∫ x in (cube (0 : Vec d) 0), χ x * μ.1 * vecNormSq (ivbalGrad μ ω ξ x)| ≤ ε := by
  obtain ⟨W, k, b, a, hW0, hb⟩ := ivbal_path_bound M hγ ξ hχ hc hs L A S hS0 hA
  have hθ0 : 0 < ivbalTheta M.gamma := div_pos (by linarith [hγ.1]) (by linarith [hγ.2])
  obtain ⟨δ, hδ, hch⟩ := ivbal_small_choose (k := k) (b := b) (a := a) (e := Real.sqrt d) hθ0 (show 0 < ε / 3 by positivity)
  have hν₁ : 0 < (ε / (3 * (W + 1))) ^ 2 := by positivity
  have hsq : Real.sqrt ((ε / (3 * (W + 1))) ^ 2) * W ≤ ε / 3 := by
    rw [Real.sqrt_sq (by positivity), div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hε.le hW0]
  refine ⟨δ, (ε / (3 * (W + 1))) ^ 2, hδ, hν₁, fun ω hg ν μ hν hμ hSν hSμ hYν hYμ hD ↦ ?_⟩
  have h := hb ω hg ν μ hSν hSμ hYν hYμ
  have hΔ := hch _ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hδ.le hD)
  have h1 : Real.sqrt ν.1 * W ≤ Real.sqrt ((ε / (3 * (W + 1))) ^ 2) * W := by gcongr
  have h2 : Real.sqrt μ.1 * W ≤ Real.sqrt ((ε / (3 * (W + 1))) ^ 2) * W := by gcongr
  nlinarith [h, hΔ, hsq, h1, h2]

end IntermittentField
