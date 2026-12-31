module

public import IntermittentField.Genealogy.Split.Propagate
public import IntermittentField.Genealogy.Split.Main.Pair
import IntermittentField.Genealogy.Split.Main.Pi0

/-! # Step 5 of Lemma 9.2 when `m₀ < m`: the `L²` limit at `U^♯` (`06:92`)

`gnsplit_propagate` carries the limits at the starting scale `m₀` (one copy `π₀`, two copies
`π₀ ⊗ π₀`) to the limits `π` and `π ⊗ π` at `m` (the trunk identity `(π₀ ⊗ P₀) ∘ (A · 𝐅_t) = π`), and Step 1 turns them
into the `L²` statement at `U^♯`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d : ℕ}

/-- **Step 5, `L²` at `U^♯`.** The hypotheses are those of `gnsplit_propagate`, with the
laws `π₀`, `π₀ ⊗ π₀` at `m₀` and the trunk identity `(π₀ ⊗ P₀) ∘ (A · 𝐅_t) = π`. -/
theorem gnsplit_far_l2 [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∀ (k : ℕ) [NeZero k] (R B : ℝ), 0 ≤ R → ∀ γ : ℕ → ℝ, (∀ N, 0 < γ N) → Tendsto γ atTop (𝓝 0) →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) (γ N) cstar) → (∀ N, IsRotationInvariant (M N)) →
    ∀ (n : ℕ → Fin k → ℤ) (r : ℕ → Fin k → Vec d) (lp h : ℕ → ℤ), (∀ N, h N = blockLength κ (γ N)) →
    (∀ N i, n N i ≤ lp N) → (∀ N i, ‖r N i‖ ≤ (3 : ℝ) ^ lp N) → (∀ N, 1 ≤ h N) →
    (∀ N, ((3 : ℝ) ^ (lp N + h N)) ^ d ≤ 2 * (2 * gnsplitCore (lp N) (h N)) ^ d) →
    (∀ N i, molecularRatio (M N).nu (γ N) cstar (n N i + 2) ≤ R) →
    ∀ m : ℕ → ℤ,
    (∀ N, lp N + h N + 2 + ((j₁ : ℤ) - 1) * h N ≤ m N) →
    (∀ N i, height (M N).nu (γ N) cstar (m N) (n N i) ≤ B) → ∀ t : ℝ, 0 ≤ t →
    Tendsto (fun N ↦ Real.log (profile (M N).nu (γ N) cstar (m N) /
      profile (M N).nu (γ N) cstar (gnsplitM0 (lp N + h N) (m N) j₁ (h N)))) atTop (𝓝 t) →
    ∀ π₀ : Measure (Fin k → Mat d), IsProbabilityMeasure π₀ →
    (∀ g : (Fin k → Mat d) →ᵇ ℝ, Tendsto (fun N ↦ ∫ u, ∫ ω, g (gnsplitB (M N)
      (gnsplitM0 (lp N + h N) (m N) j₁ (h N)) (n N) (r N) u ω) ∂(M N).P.toMeasure ∂gnsplitU d (lp N) (h N)
      (gnsplitM0 (lp N + h N) (m N) j₁ (h N))) atTop (𝓝 (∫ x, g x ∂π₀))) →
    (∀ g : ((Fin k → Mat d) × (Fin k → Mat d)) →ᵇ ℝ, Tendsto (fun N ↦ ∫ u, ∫ ω, ∫ ω',
      g (gnsplitB (M N) (gnsplitM0 (lp N + h N) (m N) j₁ (h N)) (n N) (r N) u ω,
        gnsplitB (M N) (gnsplitM0 (lp N + h N) (m N) j₁ (h N)) (n N) (r N) u ω')
      ∂(M N).P.toMeasure ∂(M N).P.toMeasure ∂gnsplitU d (lp N) (h N)
      (gnsplitM0 (lp N + h N) (m N) j₁ (h N))) atTop (𝓝 (∫ x, g x ∂π₀.prod π₀))) →
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (π : Measure (Fin k → Mat d)) [IsProbabilityMeasure π],
      (π₀.prod P₀).map (fun p i ↦ p.1 i * MatrixChaos.brownianSL hG₀ t.toNNReal p.2) = π →
    ∀ f : (Fin k → Mat d) →ᵇ ℝ, Tendsto (fun N ↦ ∫ u, (∫ ω, f (gnsplitB (M N) (m N) (n N) (r N) u ω)
      ∂(M N).P.toMeasure - ∫ x, f x ∂π) ^ 2 ∂gnsplitU d (lp N) (h N) (m N)) atTop (𝓝 0) := by
  obtain ⟨J₁, ha⟩ := gnsplit_propagate hd cstar hcstar κ hκ
  refine ⟨J₁, fun J j₀ j₁ hJ hJ1 hj₀ hj₁ k _ R B hR γ hγ hγ0 M hM hRot n r lp h hhdef hn hr hh hε hmol m hm
    hB t ht hlog π₀ _ h1 h2 Ω₀ _ P₀ _ G₀ hG₀ π _ hπ f ↦ ?_⟩
  obtain ⟨H1, H2⟩ := ha J j₀ j₁ hJ hJ1 hj₀ hj₁ k R B hR γ hγ hγ0 M hM hRot n r lp h hhdef hn hr hh
    hε hmol m hm hB t ht hlog Ω₀ P₀ G₀ hG₀
  have p1 := H1 π₀ inferInstance h1
  have p2 := H2 (π₀.prod π₀) inferInstance h2
  have hX : AEMeasurable (MatrixChaos.brownianSL hG₀ t.toNNReal) P₀ := (AEEqFun.aemeasurable _)
  have hj1 : (1 : ℤ) ≤ j₁ := by omega
  have hs : ∀ N, lp N + h N ≤ m N - 2 := fun N ↦ by
    have := hh N
    have := hm N
    nlinarith [mul_nonneg (sub_nonneg.2 hj1) (by linarith : (0 : ℤ) ≤ h N)]
  have hpr : ∀ N, IsProbabilityMeasure (gnsplitU d (lp N) (h N) (m N)) := fun N ↦
    gnsplitU_isProbabilityMeasure (hh N) (hs N)
  exact gnsplit_l2_of_laws M m n r (fun N ↦ gnsplitU d (lp N) (h N) (m N))
    (fun N i ↦ by linarith [hn N i, hs N, hh N]) (fun N i ↦ gnsplitU_ae_mem (hr N) (hs N) i) π
    (fun g ↦ (gnsplit_integral_law hX hπ g) ▸ p1 g) (fun g ↦ (gnsplit_integral_pair_law hX hπ g) ▸ p2 g) f

end IntermittentField
