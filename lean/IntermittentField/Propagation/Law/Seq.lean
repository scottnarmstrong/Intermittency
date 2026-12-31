module

public import IntermittentField.Propagation.Semigroup.Norm
public import IntermittentField.Frozen.Defs.profile
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
import IntermittentField.Propagation.Law.Bcf
import IntermittentField.Propagation.Law.Blocks
import IntermittentField.Propagation.Law.BlockLen
import IntermittentField.Propagation.Law.Time
import IntermittentField.Ceiling.Basic.Molecular

/-! # The sequence of block sums (`04:171`–`04:185`)

Along a sequence `γ_N → 0` with `m_N = m₀_N + K_N h_N`, the one-step estimates give `|∫ f dμ_{m_N} −
∫ 𝒫_{τ_N} f dμ_{m₀_N}| ≤ ε_N ‖f‖*` with `ε_N → 0` (`pglaw_blocks`); `τ_N → t` and the Hölder
continuity of `u ↦ 𝒫_u f` (`pglaw_semi_time`) and the convergence of the initial laws give
`∫ f dμ_{m_N} → ∫ 𝒫_t f dπ`. -/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open scoped NNReal ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

/-- **Convergence of the block sums.** -/
theorem pglaw_seq (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ} (hc : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hκ : 2 / 3 < κ) {n r : ℕ} (hn : n ≤ 2) {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Mat d}
    (hG : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    {γ ν : ℕ → ℝ} (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 ≤ ν N)
    {R : ℝ} {m m₀ : ℕ → ℤ} {K : ℕ → ℕ}
    (hK : ∀ N, m N = m₀ N + (K N : ℤ) * blockLength κ (γ N))
    (hR : ∀ N, molecularRatio (ν N) (γ N) cstar (m₀ N) ≤ R)
    (μ : ℕ → ℤ → Measure (Fin n → Fin r → Mat d)) [∀ N s, IsProbabilityMeasure (μ N s)]
    {e : ℝ} (he : 0 ≤ e)
    (hstep : ∀ᶠ N in atTop, ∀ k < K N, ∀ g : (Fin n → Fin r → Mat d) → ℝ, ContDiff ℝ 4 g →
      pgsemiNorm g ≠ ∞ →
        |∫ x, g x ∂μ N (m₀ N + ((k + 1 : ℕ) : ℤ) * blockLength κ (γ N)) -
          ∫ x, g x ∂μ N (m₀ N + (k : ℤ) * blockLength κ (γ N)) -
          (Real.log (profile (ν N) (γ N) cstar ((m₀ N + ((k + 1 : ℕ) : ℤ) * blockLength κ (γ N) : ℤ) : ℝ)) -
            Real.log (profile (ν N) (γ N) cstar ((m₀ N + (k : ℤ) * blockLength κ (γ N) : ℤ) : ℝ))) *
            ∫ x, pgsemiL g x ∂μ N (m₀ N + (k : ℤ) * blockLength κ (γ N))| ≤
          e * γ N * (pgsemiNorm g).toReal)
    {t : ℝ} (hτ : Tendsto (fun N ↦ Real.log (profile (ν N) (γ N) cstar (m N : ℝ) /
      profile (ν N) (γ N) cstar (m₀ N : ℝ))) atTop (𝓝 t))
    {π' : Measure (Fin n → Fin r → Mat d)}
    (hπ : ∀ g : (Fin n → Fin r → Mat d) →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ x, g x ∂μ N (m₀ N)) atTop (𝓝 (∫ x, g x ∂π')))
    {f : (Fin n → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) (hfn : pgsemiNorm f ≠ ∞) :
    Tendsto (fun N ↦ ∫ x, f x ∂μ N (m N)) atTop (𝓝 (∫ x, pgsemiP hG t.toNNReal f x ∂π')) := by
  have hR0 : 0 ≤ R := (molecularRatio_nonneg (ν 0) (hγ 0) hc.1 (m₀ 0)).trans (hR 0)
  have hh := pglaw_blockLength_atTop (by linarith : (0 : ℝ) < κ) hγ hγ0
  have hγh := pglaw_blockLength_mul hκ hγ hγ0
  let T : ℝ≥0 := (t + 1).toNNReal
  obtain ⟨Cb, hCb, Hb⟩ := pglaw_blocks.{0} d hd T
  obtain ⟨Cs, hCs, Hs⟩ := pglaw_semi_time.{0} d hd T
  let τ : ℕ → ℝ≥0 := fun N ↦ (Real.log (profile (ν N) (γ N) cstar (m N : ℝ) /
    profile (ν N) (γ N) cstar (m₀ N : ℝ))).toNNReal
  have hτ' : Tendsto τ atTop (𝓝 t.toNNReal) := (continuous_real_toNNReal.tendsto t).comp hτ
  have hτT : ∀ᶠ N in atTop, Real.log (profile (ν N) (γ N) cstar (m N : ℝ) /
      profile (ν N) (γ N) cstar (m₀ N : ℝ)) ≤ T := by
    filter_upwards [hτ.eventually (gt_mem_nhds (by linarith : t < t + 1))] with N hN
    exact hN.le.trans (by simp [T])
  have c1 : Tendsto (fun N ↦ ∫ x, f x ∂μ N (m N) - ∫ x, pgsemiP hG (τ N) f x ∂μ N (m₀ N))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ e / (blockLength κ (γ N) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hh
    have h2 : Tendsto (fun N ↦ Real.sqrt (γ N * blockLength κ (γ N) * Real.log 3)) atTop (𝓝 0) := by
      have h0 := hγh.mul_const (Real.log 3)
      rw [zero_mul] at h0
      have := (Real.continuous_sqrt.tendsto 0).comp h0
      rw [Real.sqrt_zero] at this
      exact this
    have hε := (h1.add h2).const_mul (Cb * (1 + R) * T * (pgsemiNorm f).toReal)
    rw [add_zero, mul_zero] at hε
    refine squeeze_zero_norm' ?_ hε
    filter_upwards [hstep, hτT, hγ0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hh.eventually_gt_atTop 0] with N hs hT hγ4 hh0
    have hh0' : 0 < blockLength κ (γ N) := by exact_mod_cast hh0
    have := Hb hn hG hc ⟨hγ N, hγ4⟩ (hν N) hh0' (K N) (μ N) (hR N) (by rw [← hK N]; exact hT) e he
      hs hf hfn
    rw [← hK N] at this
    exact this
  have c2 : Tendsto (fun N ↦ ∫ x, pgsemiP hG (τ N) f x ∂μ N (m₀ N) -
      ∫ x, pgsemiP hG t.toNNReal f x ∂μ N (m₀ N)) atTop (𝓝 0) := by
    choose B hB using fun u : ℝ≥0 ↦ pglaw_semi_bcf hd hn hG u hf hfn
    have hint (u : ℝ≥0) (ρ : Measure (Fin n → Fin r → Mat d)) [IsProbabilityMeasure ρ] :
        Integrable (pgsemiP hG u f) ρ := by
      have : pgsemiP hG u f = ⇑(B u) := funext fun V ↦ (hB u V).symm
      rw [this]
      exact Integrable.of_bound (pglaw_measurable (B u).continuous).aestronglyMeasurable ‖B u‖
        (ae_of_all _ fun V ↦ (B u).norm_coe_le_norm V)
    have hδ : Tendsto (fun N ↦ |((τ N : ℝ≥0) : ℝ) - (t.toNNReal : ℝ)|) atTop (𝓝 0) := by
      have := ((NNReal.continuous_coe.tendsto _).comp hτ').sub_const ((t.toNNReal : ℝ≥0) : ℝ)
      rw [sub_self] at this
      simpa using this.abs
    have hb : Tendsto (fun N ↦ Cs * (pgsemiNorm f).toReal * (|((τ N : ℝ≥0) : ℝ) - (t.toNNReal : ℝ)| +
        |((τ N : ℝ≥0) : ℝ) - (t.toNNReal : ℝ)| ^ ((3 : ℝ) / 2))) atTop (𝓝 0) := by
      have := (hδ.add (hδ.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2)))).const_mul
        (Cs * (pgsemiNorm f).toReal)
      rwa [Real.zero_rpow (by norm_num), add_zero, mul_zero] at this
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hτT] with N hT
    have hTN : τ N ≤ T := Real.toNNReal_le_iff_le_coe.2 hT
    have ht : t.toNNReal ≤ T := Real.toNNReal_le_toNNReal (by linarith)
    have hsem (V : Fin n → Fin r → Mat d) : ‖pgsemiP hG (τ N) f V - pgsemiP hG t.toNNReal f V‖ ≤
        Cs * (pgsemiNorm f).toReal * (|((τ N : ℝ≥0) : ℝ) - (t.toNNReal : ℝ)| +
          |((τ N : ℝ≥0) : ℝ) - (t.toNNReal : ℝ)| ^ ((3 : ℝ) / 2)) := by
      rw [Real.norm_eq_abs]
      rcases le_total (τ N) t.toNNReal with h | h
      · have := Hs hn hG (τ N) t.toNNReal h ht hf hfn V
        rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 h)), neg_sub]
        exact this
      · have := Hs hn hG t.toNNReal (τ N) h hTN hf hfn V
        rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]
        exact this
    rw [← integral_sub (hint _ _) (hint _ _)]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ hsem)).trans ?_
    simp
  obtain ⟨g, hg⟩ := pglaw_semi_bcf hd hn hG t.toNNReal hf hfn
  have c3 : Tendsto (fun N ↦ ∫ x, pgsemiP hG t.toNNReal f x ∂μ N (m₀ N)) atTop
      (𝓝 (∫ x, pgsemiP hG t.toNNReal f x ∂π')) := by
    simpa only [hg] using hπ g
  simpa using (c1.add c2).add c3

end IntermittentField
