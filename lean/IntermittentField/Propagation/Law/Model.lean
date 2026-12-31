module

public import IntermittentField.Propagation.Semigroup.Norm
public import IntermittentField.Frozen.Defs.profile
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
import IntermittentField.Propagation.Law.Seq
import IntermittentField.Propagation.Law.Align
import IntermittentField.Propagation.Law.Scales

/-! # From the one-step estimate at all scales to the block sums

The scale `m₀` is `m` minus a whole number of blocks (`pglaw_align`); the one-step estimate at the scales
`s = m₀ + (k + 1) h` (`s ≤ m`, `a_* + 2 + j₁ h ≤ s`) is the hypothesis of `pglaw_seq`. -/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open scoped NNReal ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

/-- **Convergence of the laws along the sequence**, `∫ f dμ_{m_N} → ∫ 𝒫_t f dπ`. -/
theorem pglaw_model (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ} (hc : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hκ : 2 / 3 < κ) {n r : ℕ} (hn : n ≤ 2) {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Mat d}
    (hG : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    {γ ν : ℕ → ℝ} (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 ≤ ν N)
    {R : ℝ} {j₁ : ℕ} {nflat a m m₀ : ℕ → ℤ} (hna : ∀ N, nflat N ≤ a N)
    (hR : ∀ N, molecularRatio (ν N) (γ N) cstar (nflat N + 2) ≤ R)
    (hm₀ : ∀ N, m₀ N = if a N + 2 + ((j₁ : ℤ) - 1) * blockLength κ (γ N) ≤ m N then
        m N - blockLength κ (γ N) * ((m N - (a N + 2 + ((j₁ : ℤ) - 1) * blockLength κ (γ N))) /
          blockLength κ (γ N)) else m N)
    (hma : ∀ N, a N + 2 ≤ m₀ N)
    (μ : ℕ → ℤ → Measure (Fin n → Fin r → Mat d)) [∀ N s, IsProbabilityMeasure (μ N s)]
    {e : ℝ} (he : 0 ≤ e)
    (hone : ∀ᶠ N in atTop, ∀ s : ℤ, s ≤ m N → a N + 2 + j₁ * blockLength κ (γ N) ≤ s →
      ∀ g : (Fin n → Fin r → Mat d) → ℝ, ContDiff ℝ 4 g → pgsemiNorm g ≠ ∞ →
        |∫ x, g x ∂μ N s - ∫ x, g x ∂μ N (s - blockLength κ (γ N)) -
          (Real.log (profile (ν N) (γ N) cstar (s : ℝ)) -
            Real.log (profile (ν N) (γ N) cstar ((s - blockLength κ (γ N) : ℤ) : ℝ))) *
            ∫ x, pgsemiL g x ∂μ N (s - blockLength κ (γ N))| ≤ e * γ N * (pgsemiNorm g).toReal)
    {t : ℝ} (hτ : Tendsto (fun N ↦ Real.log (profile (ν N) (γ N) cstar (m N : ℝ) /
      profile (ν N) (γ N) cstar (m₀ N : ℝ))) atTop (𝓝 t))
    {π' : Measure (Fin n → Fin r → Mat d)}
    (hπ : ∀ g : (Fin n → Fin r → Mat d) →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ x, g x ∂μ N (m₀ N)) atTop (𝓝 (∫ x, g x ∂π')))
    {f : (Fin n → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) (hfn : pgsemiNorm f ≠ ∞) :
    Tendsto (fun N ↦ ∫ x, f x ∂μ N (m N)) atTop (𝓝 (∫ x, pgsemiP hG t.toNNReal f x ∂π')) := by
  have hh0 : ∀ N, 0 ≤ blockLength κ (γ N) := fun N ↦
    Int.ceil_nonneg (mul_nonneg (by linarith) (abs_nonneg _))
  choose K hK hK' using fun N ↦ pglaw_align (a N + 2 + ((j₁ : ℤ) - 1) * blockLength κ (γ N))
    (blockLength κ (γ N)) (m N) (hh0 N)
  have hKm : ∀ N, m N = m₀ N + (K N : ℤ) * blockLength κ (γ N) := fun N ↦ by
    rw [hm₀ N]; exact hK N
  refine pglaw_seq d hd hc hκ hn hG hγ hγ0 hν (R := R) hKm (fun N ↦ ?_) μ he ?_ hτ hπ hf hfn
  · exact (pglaw_molecular_anti (ν N) (hγ N) hc.1 (by have := hma N; have := hna N; omega)).trans
      (hR N) 
  · filter_upwards [hone] with N hN k hk g hg hgn
    have h0 := hh0 N
    have hk1 : ((k + 1 : ℕ) : ℤ) ≤ K N := by exact_mod_cast hk
    have ha : a N + 2 + ((j₁ : ℤ) - 1) * blockLength κ (γ N) ≤ m₀ N := by
      rw [hm₀ N]; exact hK' N (by omega)
    have h1 : m₀ N + ((k + 1 : ℕ) : ℤ) * blockLength κ (γ N) ≤ m N := by
      rw [hKm N]; nlinarith
    have h2 : a N + 2 + j₁ * blockLength κ (γ N) ≤ m₀ N + ((k + 1 : ℕ) : ℤ) * blockLength κ (γ N) := by
      push_cast; nlinarith
    have := hN _ h1 h2 g hg hgn
    rwa [show m₀ N + ((k + 1 : ℕ) : ℤ) * blockLength κ (γ N) - blockLength κ (γ N) =
      m₀ N + (k : ℤ) * blockLength κ (γ N) by push_cast; ring] at this

end IntermittentField
