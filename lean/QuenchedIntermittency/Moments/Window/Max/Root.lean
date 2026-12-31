module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Weighted.Defs.Decomposition
public import AnomalousScaling.Weighted.Sizes.Lemma

/-!
# Lemma 5.3: conditional size at the root

`sections/03-moments.tex:53-67` (Lemma 5.3, `e.mom.root`): for a σ-algebra `𝒢 ⊆ 𝒰_V` of which `ℒ_V` is
independent, `E[Ξ_V(ι)² | 𝒢] ≤ 8` almost surely. The proof is the one of AZ Lemma 8.16 with `𝒢` in place of
the outside σ-algebra of the parent; it is the independence form
`AnomalousScaling.Weighted.exists_weighted_conditional_sizes_of_indep` of that lemma, written as a conditional
expectation.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace QuenchedIntermittency

/-- **Lemma 5.3** (`e.mom.root`): the conditional size estimate at orders at least one; for every `𝒢 ≤ 𝒰_V`
independent of `ℒ_V`, `E[Ξ_V(ι)² | 𝒢] ≤ 8` almost surely. -/
theorem qiwinA_conditional_size_root_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {cstar κ s₀ : ℝ} (hcstar : 0 < cstar) (hκ : 2 / 3 < κ) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    {ε₀ δcnt CX : ℝ} (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 2)) (hδ : δcnt ∈ Set.Ioc 0 1)
    (hCX : 0 ≤ CX) (D aStar : ℕ) :
    ∃ Cfr γ₀ : ℝ, 1 ≤ Cfr ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ {c γ p : ℝ}, c ≤ 1 → (γ, p) ∈ pressureRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {cT Ct : ℝ}, 0 < cT → Cfr ≤ Ct →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      ∀ (T : Finset ℤ) (v : Window d) (cv : ℤ), v.scale ≤ cv →
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
      ∀ (ς : ℝ≥0∞) (Qbar : Fin 3 → ℝ≥0∞) {J : Type*} (S : Finset J) (z : J → Fin d → ℤ)
        {Y' : J → Fin 3 → (ℤ → ShellField d) → ℝ≥0∞},
        let σ := sigmaBar M
        let rs := rStar cT cstar γ h
        let ρ := radiusProfile Ct p γ rs
        let P := i.profile CX ρ
        let Y := i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T v cv)
          (rootError M.nu M.gamma σ v cv s₀ rs)
        let q := ENNReal.ofReal (4 * p)
        ∀ E : ∀ u a, RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T v cv (z u) s₀ rs D aStar
          (Y' u a),
        (∀ u ∈ S, ∀ a, eLpNorm (E u a).free q (completedLaw M) ≤ Qbar a * P) →
        (∀ u ∈ S, ∀ a,
          ∑ b, eLpNorm (fun ω ↦ (E u a).mult b ω * (E u a).selectedProfile CX ρ b ω) q
            (completedLaw M) ≤ ς * Qbar a * P) →
        let Ξ := windowSize (completedLaw M) (outsideSigma M v) p P Y S fun u ↦
          childSize (completedLaw M) (outsideSigma M v) p CX ρ ς P Qbar (E u)
        ∀ G ≤ outsideSigma M v,
          @Indep _ (localSigma M v cv) G (completedSigma M) (completedLaw M) →
          ∀ᵐ ω ∂completedLaw M,
            condLExp G (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8 := by
  obtain ⟨Cfr, γ₀, hCfr, hγ₀, H⟩ :=
    exists_weighted_conditional_sizes_of_indep_of_one_le d hd hcstar hκ hs₀ hε₀ hδ hCX D aStar
  refine ⟨Cfr, γ₀, hCfr, hγ₀, ?_⟩
  intro c γ p hc hr M hM hrot cT Ct hcT hCt h hh T v cv hcv i hi ha ς Qbar J S z Y' σ rs ρ P Y q E
    hfree hmult Ξ G hG hind
  obtain ⟨-, key⟩ := H hc hr M hM hrot hcT hCt h hh T v cv hcv i hi ha ς Qbar S z E hfree hmult
  have hGm : G ≤ completedSigma M := hG.trans (outsideSigma_le_completedSigma M v)
  refine ae_le_of_ae_le_trim (hm := hGm)
    (ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_condLExp _ _ _) fun A hA _ ↦ ?_)
  rw [setLIntegral_condLExp_trim hGm _ _ hA, setLIntegral_trim hGm measurable_const hA,
    setLIntegral_const]
  exact key G hG hind A hA

/-- **Lemma 5.3** (`e.mom.root`): the data, hypotheses and constants of `exists_weighted_conditional_sizes`;
for every `𝒢 ≤ 𝒰_V` independent of `ℒ_V`, `E[Ξ_V(ι)² | 𝒢] ≤ 8` almost surely. -/
theorem qiwinA_conditional_size_root (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {cstar κ s₀ : ℝ} (hcstar : 0 < cstar) (hκ : 2 / 3 < κ) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    {ε₀ δcnt CX : ℝ} (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 2)) (hδ : δcnt ∈ Set.Ioc 0 1)
    (hCX : 0 ≤ CX) (D aStar : ℕ) :
    ∃ Cfr γ₀ : ℝ, 1 ≤ Cfr ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ {c γ p : ℝ}, c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {cT Ct : ℝ}, 0 < cT → Cfr ≤ Ct →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      ∀ (T : Finset ℤ) (v : Window d) (cv : ℤ), v.scale ≤ cv →
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
      ∀ (ς : ℝ≥0∞) (Qbar : Fin 3 → ℝ≥0∞) {J : Type*} (S : Finset J) (z : J → Fin d → ℤ)
        {Y' : J → Fin 3 → (ℤ → ShellField d) → ℝ≥0∞},
        let σ := sigmaBar M
        let rs := rStar cT cstar γ h
        let ρ := radiusProfile Ct p γ rs
        let P := i.profile CX ρ
        let Y := i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T v cv)
          (rootError M.nu M.gamma σ v cv s₀ rs)
        let q := ENNReal.ofReal (4 * p)
        ∀ E : ∀ u a, RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T v cv (z u) s₀ rs D aStar
          (Y' u a),
        (∀ u ∈ S, ∀ a, eLpNorm (E u a).free q (completedLaw M) ≤ Qbar a * P) →
        (∀ u ∈ S, ∀ a,
          ∑ b, eLpNorm (fun ω ↦ (E u a).mult b ω * (E u a).selectedProfile CX ρ b ω) q
            (completedLaw M) ≤ ς * Qbar a * P) →
        let Ξ := windowSize (completedLaw M) (outsideSigma M v) p P Y S fun u ↦
          childSize (completedLaw M) (outsideSigma M v) p CX ρ ς P Qbar (E u)
        ∀ G ≤ outsideSigma M v,
          @Indep _ (localSigma M v cv) G (completedSigma M) (completedLaw M) →
          ∀ᵐ ω ∂completedLaw M,
            condLExp G (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8 := by
  obtain ⟨Cfr, γ₀, hCfr, hγ₀, H⟩ :=
    qiwinA_conditional_size_root_of_one_le d hd hcstar hκ hs₀ hε₀ hδ hCX D aStar
  exact ⟨Cfr, γ₀, hCfr, hγ₀, fun hc hr ↦ H hc (admissibleRange_subset_pressureRange _ _ _ hr)⟩

end QuenchedIntermittency
