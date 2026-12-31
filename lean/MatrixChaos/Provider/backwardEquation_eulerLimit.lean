module

public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
public import Mathlib.Probability.BrownianMotion.Basic
import MatrixChaos.Common.Euler.Moments.Martingale
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Common.Ito.Sum.Algebra
import MatrixChaos.Common.Ito.Unique.Two
import MatrixChaos.Tree.Backward.Adapted
import MatrixChaos.Tree.Backward.Reverse
import MatrixChaos.Tree.Backward.Solve
import MatrixChaos.Tree.Backward.Sums

/-! Proof of `MatrixChaos.backwardEquation_eulerLimit` (`sections/06-pf-brownian.tex:64,71`).

The reversed driver `B̌(s) = B(Λ) - B(Λ - s)` is a Step-1 driver (`Tree/Backward/Reverse`), and the
backward sum of `N` against `B` is the forward right Itô sum of `Ň = N(Λ - ·)` against `B̌`
(`Tree/Backward/Sums`). Existence is the right Euler limit `Y` of `B̌` (`Tree/Backward/Solve`, by `Common/Ito/Exist`),
`N = Y(Λ - ·)`; uniqueness is the right-form pathwise uniqueness (`Common/Ito/Unique/Two`) in the augmented filtration
of `B̌`, which is `𝓑` (`Tree/Backward/Adapted`); `Y(Λ)` is the limit of the products `(1 + ΔB_{n-1}) ⋯ (1 + ΔB_0)`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos.Provider

variable {d : ℕ}

/-- Lemma 6.1(ii), 06:64: the Euler limit `H` of a Step-1 driver `B` on `[0, Λ]` is `N(0)` for the solution `N` of the
backward equation `N(τ) = Id + ∫_τ^Λ N(ρ) B(d̂ρ)`, unique among continuous solutions adapted to the backward
filtration. -/
theorem backwardEquation_eulerLimit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Λ : ℝ≥0) (C₀ : ℝ) (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ)
    (hBm : ∀ τ, Measurable (B τ)) (hBc : ∀ ω, ContinuousOn (fun τ => B τ ω) (Set.Iic Λ))
    (hB0 : ∀ᵐ ω ∂P, B 0 ω = 0) (hBg : IsGaussianProcess (fun τ : Set.Iic Λ => B τ) P)
    (hBi : HasIndepIncrements (fun τ : Set.Iic Λ => B τ) P) (hBe : ∀ τ ≤ Λ, ∀ k l, ∫ ω, B τ ω k l ∂P = 0)
    (hSigm : ∀ k l k' l', Measurable fun ρ => Sig ρ k l k' l')
    (hSigb : ∀ ρ ∈ Set.Icc (0 : ℝ) Λ, ∀ k l k' l', |Sig ρ k l k' l'| ≤ C₀)
    (hBcov : ∀ τ ≤ Λ, ∀ k l k' l', ∫ ω, B τ ω k l * B τ ω k' l' ∂P = ∫ ρ in (0 : ℝ)..τ, Sig ρ k l k' l')
    (H : Ω → Matrix (Fin d) (Fin d) ℝ) (hH : TendstoInL2 P (fun n : ℕ => eulerProduct B 1 Λ (2 ^ n)) atTop H) :
    let 𝓑 : ℝ≥0 → MeasurableSpace Ω := fun τ =>
      (⨆ ρ ∈ Set.Icc τ Λ, MeasurableSpace.comap (fun ω => B ρ ω - B τ ω) inferInstance) ⊔
        MeasurableSpace.generateFrom {A | MeasurableSet A ∧ P A = 0}
    let IsSol : (ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) → Prop := fun N =>
      (∀ ω, ContinuousOn (fun τ => N τ ω) (Set.Iic Λ)) ∧ (∀ τ ≤ Λ, StronglyMeasurable[𝓑 τ] (N τ)) ∧
      ∀ τ ≤ Λ, ∀ i j, TendstoInMeasure P (fun n ω => stochSum 1 B N (fun _ _ => 1) τ Λ (2 ^ n) ω i j) atTop
        (fun ω => (N τ ω - 1) i j)
    (∃ N, IsSol N) ∧ ∀ N, IsSol N → N 0 =ᵐ[P] H :=
  by
    intro 𝓑 IsSol
    have h : IsEulerDriver P Λ C₀ B Sig := ⟨hBm, hBc, hB0, hBg, hBi, hBe, hSigm, hSigb, hBcov⟩
    obtain ⟨Y, hYm, hYc, hYk, hYL, hYa, hYs⟩ := h.exists_backward_version
    have hr := h.reverse
    have hcomp : (fun s => Y (Λ - (Λ - s))) = Y := by
      funext s
      rw [hYk s, hYk (Λ - (Λ - s))]
      rcases le_total s Λ with hs | hs
      · rw [tsub_tsub_cancel_of_le hs]
      · rw [tsub_eq_zero_of_le hs, tsub_zero, min_eq_right hs, min_self]
    -- the limit `Y Λ` is `H`
    have hYH : H =ᵐ[P] Y Λ := by
      have e : (fun n : ℕ => eulerProductRight (backRev B Λ) Λ (2 ^ n)) =
          fun n => eulerProduct B 1 Λ (2 ^ n) :=
        funext fun n => funext fun ω => eulerProductRight_backRev B Λ (by positivity) ω
      have := hYL Λ le_rfl
      rw [e] at this
      exact hH.ae_eq this
    have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
    have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
    let 𝓕 := augmentedFiltration P (backRev B Λ) (measurable_backRev hBm)
    have hAug : ∀ τ ≤ Λ, 𝓑 τ = 𝓕 (Λ - τ) := fun τ hτ => backSigma_eq hBm hτ
    have hsum : ∀ (N : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ), ∀ τ ≤ Λ, ∀ (n : ℕ) (ω : Ω),
        stochSum 1 B N (fun _ _ => 1) τ Λ (2 ^ n) ω = stochSum 0 (backRev B Λ)
          (fun s => N (Λ - s)) (fun _ _ => 1) 0 (Λ - τ) (2 ^ n) ω :=
      fun N τ hτ n ω => stochSum_backRev B N hτ (by positivity) ω
    refine ⟨⟨fun τ => Y (Λ - τ), fun ω =>
      ((hYc ω).comp (by fun_prop : Continuous fun τ : ℝ≥0 => Λ - τ)).continuousOn,
      fun τ hτ => ?_, fun τ hτ i j => ?_⟩, ?_⟩
    · rw [hAug τ hτ]
      exact (hYa (Λ - τ) tsub_le_self).stronglyMeasurable
    · have e (n : ℕ) (ω : Ω) : stochSum 1 B (fun τ => Y (Λ - τ)) (fun _ _ => 1) τ Λ (2 ^ n) ω =
          stochSum 0 (backRev B Λ) Y (fun _ _ => 1) 0 (Λ - τ) (2 ^ n) ω := by
        rw [hsum _ τ hτ n ω]
        simp only [hcomp]
      simpa only [e] using hYs (Λ - τ) tsub_le_self i j
    · rintro N' ⟨hN'c, hN'm, hN'i⟩
      have hN'a : ∀ t ≤ Λ, Measurable[𝓕 t] (fun ω => N' (Λ - t) ω) := by
        intro t ht
        have := hN'm (Λ - t) tsub_le_self
        rw [hAug _ tsub_le_self, tsub_tsub_cancel_of_le ht] at this
        exact this.measurable
      have key := itoUnique_ae_eq_right (𝓕 := 𝓕) (Y := Y) (Z := fun s => N' (Λ - s)) hr
        (fun t _ => hr.measurable_augmentedFiltration t)
        (fun s t hst ht => indep_of_indep_of_le_left
          (hr.indep_augmentedFiltration (hst.trans ht))
          ((measurable_pi_apply (⟨t, hst, ht⟩ : Set.Icc s Λ)).comp (comap_measurable
            fun ω (v : Set.Icc s Λ) => backRev B Λ v ω - backRev B Λ s ω)).comap_le)
        1 hYa hN'a (fun ω => (hYc ω).continuousOn)
        (fun ω => (hN'c ω).comp (by fun_prop : Continuous fun τ : ℝ≥0 => Λ - τ).continuousOn
          fun s _ => Set.mem_Iic.2 tsub_le_self)
        (fun t ht i j => hYs t ht i j)
        (fun t ht i j => by
          have e (n : ℕ) (ω : Ω) : stochSum 0 (backRev B Λ) (fun s => N' (Λ - s)) (fun _ _ => 1) 0 t
              (2 ^ n) ω = stochSum 1 B N' (fun _ _ => 1) (Λ - t) Λ (2 ^ n) ω := by
            rw [hsum N' (Λ - t) tsub_le_self n ω, tsub_tsub_cancel_of_le ht]
          simpa only [e] using hN'i (Λ - t) tsub_le_self i j)
      filter_upwards [hYH, key] with ω h1 h2
      have := h2 Λ le_rfl
      simp only [tsub_self] at this
      rw [this]
      exact h1.symm

end MatrixChaos.Provider
