module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.Decomposition
import AnomalousScaling.Weighted.Sigma.Independence
import AnomalousScaling.Weighted.Sizes.Core
import AnomalousScaling.Weighted.Sizes.HeightRange
import AnomalousScaling.Ext.HighOrder.Tree.PureFactor
import AnomalousScaling.Ext.HighOrder.Tree.Budgets
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus

/-!
# Conditional sizes

AZ Lemma `l.wt.sizes` (`sections/08-weighted.tex:516-528`). The sizes `Ξ_{w,v}` and `Ξ_w` are
`childSize` and `windowSize`, formed with any decompositions which satisfy the bounds of Lemma
`l.wt.split` (`08:488`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- **Lemma `l.wt.sizes`, independence form.** Same data and hypotheses as
`exists_weighted_conditional_sizes`: `E Ξ_v(ι)² ≤ 8`, and `∫_A Ξ_v(ι)² ≤ 8 P(A)` on every set `A`
of every σ-algebra `G ⊆ 𝒰_v` of which the local σ-algebra `ℒ_v` is independent.
The orders are those with `√(pγ) ≤ γ ^ β`. -/
theorem exists_weighted_conditional_sizes_of_indep_of_rarePower (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {cstar κ s₀ β : ℝ} (hcstar : 0 < cstar) (hκ : 2 / 3 < κ) (hβ : 0 < β) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    {ε₀ δcnt CX : ℝ} (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 2)) (hδ : δcnt ∈ Set.Ioc 0 1)
    (hCX : 0 ≤ CX) (D aStar : ℕ) :
    ∃ Cfr γ₀ : ℝ, 1 ≤ Cfr ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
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
        ∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂completedLaw M ≤ 8 ∧
          ∀ G ≤ outsideSigma M v,
            @Indep _ (localSigma M v cv) G (completedSigma M) (completedLaw M) →
            ∀ A, MeasurableSet[G] A →
              ∫⁻ ω in A, Ξ ω ^ (2 : ℝ) ∂completedLaw M ≤ 8 * completedLaw M A := by
  obtain ⟨Cfr, γm, hCfr, hγm, hmom⟩ :=
    exists_eLpNorm_pureFactor_le_profile_of_rarePower d hd hcstar hκ hβ hs₀ hε₀ hδ hCX D aStar
  refine ⟨Cfr, γm, hCfr, hγm, ?_⟩
  intro γ p hγ hp hpow M hM hrot cT Ct hcT hCt h hh T v cv hcv i hi ha ς Qbar J S z Y'
    σ rs ρ P Y q E hfree hmult Ξ
  have hYt : eLpNorm Y q (completedLaw M) ≤ P :=
    hmom hγ hp hpow M hM hrot hcT hCt h hh T v hcv i hi ha
  have hY : Measurable[localSigma M v cv] Y :=
    measurable_pureFactor M M.nu_pos M.gamma (σbar := σ)
      (fun l ↦ Provider.Orlicz.sigmaBar_pos M l) CX δcnt ε₀ h T v hcv s₀ rs i
  have hL : localSigma M v cv ≤ completedSigma M := sigmaLE_le_completedSigma M _ _
  have hG' := outsideSigma_le_completedSigma M v
  have key : ∀ G ≤ outsideSigma M v,
      @Indep _ (localSigma M v cv) G (completedSigma M) (completedLaw M) →
      ∀ A, MeasurableSet[G] A →
        ∫⁻ ω in A, Ξ ω ^ (2 : ℝ) ∂completedLaw M ≤ 8 * completedLaw M A :=
    fun G hG hind A hA ↦
      setLIntegral_windowSize_sq_le (m := completedSigma M) (μ := completedLaw M) hG hG' hL hind
        hA hp hY hYt S E (fun _ _ ↦ inf_le_left) (fun _ _ ↦ inf_le_right)
        (fun _ _ ↦ inf_le_right) hfree hmult
  refine ⟨?_, key⟩
  have h := key ⊥ bot_le (indep_bot_right _) Set.univ MeasurableSet.univ
  rwa [Measure.restrict_univ, measure_univ, mul_one] at h

/-- `exists_weighted_conditional_sizes_of_indep_of_rarePower` in the pressure range (`β = 1 / 4`). -/
theorem exists_weighted_conditional_sizes_of_indep_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d)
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
        ∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂completedLaw M ≤ 8 ∧
          ∀ G ≤ outsideSigma M v,
            @Indep _ (localSigma M v cv) G (completedSigma M) (completedLaw M) →
            ∀ A, MeasurableSet[G] A →
              ∫⁻ ω in A, Ξ ω ^ (2 : ℝ) ∂completedLaw M ≤ 8 * completedLaw M A := by
  obtain ⟨Cfr, γ₀, hCfr, hγ₀, H⟩ := exists_weighted_conditional_sizes_of_indep_of_rarePower d hd
    (β := 1 / 4) hcstar hκ (by norm_num) hs₀ hε₀ hδ hCX D aStar
  exact ⟨Cfr, γ₀, hCfr, hγ₀, fun hc hr ↦
    have ⟨hγ, hp, hpow⟩ := rarePower_of_pressureRange hκ hc hγ₀.2 hr
    H hγ hp hpow⟩

/-- The order-two specialization of the conditional size bound. -/
theorem exists_weighted_conditional_sizes_of_indep (d : ℕ) [NeZero d] (hd : 2 ≤ d)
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
        ∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂completedLaw M ≤ 8 ∧
          ∀ G ≤ outsideSigma M v,
            @Indep _ (localSigma M v cv) G (completedSigma M) (completedLaw M) →
            ∀ A, MeasurableSet[G] A →
              ∫⁻ ω in A, Ξ ω ^ (2 : ℝ) ∂completedLaw M ≤ 8 * completedLaw M A := by
  obtain ⟨Cfr, γ₀, hCfr, hγ₀, H⟩ :=
    exists_weighted_conditional_sizes_of_indep_of_one_le d hd hcstar hκ hs₀ hε₀ hδ hCX D aStar
  exact ⟨Cfr, γ₀, hCfr, hγ₀, fun hc hr ↦ H hc (admissibleRange_subset_pressureRange _ _ _ hr)⟩

/-- **Lemma `l.wt.sizes`** (conditional sizes, `08:516-518`). Let `v` be a window with a cutoff
`c_v ≥ l_v`, `ι = i` an index of `v`, and `Ξ_v(ι)` formed over the children `z u`, `u ∈ S`, of
`v`, with decompositions `E u a` obeying the bounds of Lemma `l.wt.split` (at a bottom window
`S = ∅`). Then `E Ξ_v(ι)² ≤ 8`; and if `v` is a child of `w`, with the cutoff `c_v = l_w`, then
`E[Ξ_v(ι)² | 𝒰_w] ≤ 8` almost surely.
The orders are those with `√(pγ) ≤ γ ^ β`. -/
theorem exists_weighted_conditional_sizes_of_rarePower (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ β : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ) (hβ : 0 < β) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    {ε₀ δcnt CX : ℝ} (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 2)) (hδ : δcnt ∈ Set.Ioc 0 1)
    (hCX : 0 ≤ CX) (D aStar : ℕ) :
    ∃ Cfr γ₀ : ℝ, 1 ≤ Cfr ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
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
        ∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂completedLaw M ≤ 8 ∧
          ∀ (w : Window d), ∀ y ∈ cellIndex d 0 h, v = childWindow h w y → cv = w.scale →
            ∀ᵐ ω ∂completedLaw M,
              condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8 := by
  obtain ⟨Cfr, γm, hCfr, hγm, hnew⟩ :=
    exists_weighted_conditional_sizes_of_indep_of_rarePower d hd hcstar hκ hβ hs₀ hε₀ hδ hCX D aStar
  obtain ⟨γh, hγh, -, hheight⟩ := exists_rhoC_add_three_le_three_pow d hκ
  refine ⟨Cfr, min γm γh, hCfr,
    ⟨lt_min hγm.1 hγh, (min_le_left _ _).trans hγm.2⟩, ?_⟩
  intro γ p hγ hp hpow M hM hrot cT Ct hcT hCt h hh T v cv hcv i hi ha ς Qbar J S z Y'
    σ rs ρ P Y q E hfree hmult Ξ
  obtain ⟨h0, key⟩ := hnew ⟨hγ.1, hγ.2.trans (min_le_left _ _)⟩ hp hpow M hM hrot
    hcT hCt h hh T v cv hcv i hi ha ς Qbar S z E hfree hmult
  refine ⟨h0, fun w y hy hvw hcw ↦ ?_⟩
  have hρ := hheight γ hγ.1 (hγ.2.trans (min_le_right _ _)) h hh
  obtain ⟨hcut, hUU, -, -, -, -, hind⟩ := treeWindow_child_sigma M hM.2.2 (n := 0) (r := 0)
    (V := w) (cV := w.scale) le_rfl .root hρ hy
  rw [hcut, ← hvw, ← hcw] at hind
  rw [← hvw] at hUU
  have hGm := outsideSigma_le_completedSigma M w
  have hind' : @Indep _ (localSigma M v cv) (outsideSigma M w) (completedSigma M)
      (completedLaw M) := (Indep_iff _ _ _).2 ((Indep_iff _ _ _).1 hind)
  refine ae_le_of_ae_le_trim (hm := hGm)
    (ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_condLExp _ _ _) fun A hA _ ↦ ?_)
  rw [setLIntegral_condLExp_trim hGm _ _ hA, setLIntegral_trim hGm measurable_const hA,
    setLIntegral_const]
  exact key _ hUU hind' A hA

/-- `exists_weighted_conditional_sizes_of_rarePower` in the pressure range (`β = 1 / 4`). -/
theorem exists_weighted_conditional_sizes_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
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
        ∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂completedLaw M ≤ 8 ∧
          ∀ (w : Window d), ∀ y ∈ cellIndex d 0 h, v = childWindow h w y → cv = w.scale →
            ∀ᵐ ω ∂completedLaw M,
              condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8 := by
  obtain ⟨Cfr, γ₀, hCfr, hγ₀, H⟩ := exists_weighted_conditional_sizes_of_rarePower d hd (β := 1 / 4)
    hcstar hκ (by norm_num) hs₀ hε₀ hδ hCX D aStar
  exact ⟨Cfr, γ₀, hCfr, hγ₀, fun hc hr ↦
    have ⟨hγ, hp, hpow⟩ := rarePower_of_pressureRange hκ hc hγ₀.2 hr
    H hγ hp hpow⟩

/-- The order-two specialization of the conditional size bound. -/
theorem exists_weighted_conditional_sizes (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ : ℝ}
    (hcstar : 0 < cstar) (hκ : 2 / 3 < κ) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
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
        ∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂completedLaw M ≤ 8 ∧
          ∀ (w : Window d), ∀ y ∈ cellIndex d 0 h, v = childWindow h w y → cv = w.scale →
            ∀ᵐ ω ∂completedLaw M,
              condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8 := by
  obtain ⟨Cfr, γ₀, hCfr, hγ₀, H⟩ :=
    exists_weighted_conditional_sizes_of_one_le d hd hcstar hκ hs₀ hε₀ hδ hCX D aStar
  exact ⟨Cfr, γ₀, hCfr, hγ₀, fun hc hr ↦ H hc (admissibleRange_subset_pressureRange _ _ _ hr)⟩

end AnomalousScaling.Weighted
