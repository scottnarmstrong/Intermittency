module

public import AnomalousScaling.Exports.RobustMaxRoot
public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Weighted.Defs.Decomposition
public import AnomalousScaling.Frozen.Defs.sigmaBar
import QuenchedIntermittency.Window.Bridge.L53

/-! # Proof of `condLExp_windowSize_sq_le`

Source: *Quenched intermittency*, `sections/03-moments.tex:53-59`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Root.Algebra
open AnomalousScaling.Weighted
open scoped ENNReal

namespace QuenchedIntermittency.Provider

open Classical in
/-- Lemma 5.3, the conditional second moment of the size at the root of an AZ tree. -/
theorem condLExp_windowSize_sq_le (d : ℕ) (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (κ : ℝ) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) (hNstar : 1 ≤ Nstar) {s₀ CX δcnt ε₀ cb cT : ℝ}
    (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32)) (hCX : 1 ≤ CX) (hδ : δcnt ∈ Set.Ioc 0 1)
    (hε : ε₀ ∈ Set.Ioc 0 (1 / 4)) (hcb : cb ∈ Set.Ioc 0 1) (hcT : cT ∈ Set.Ioc 0 cb) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ D₀ ≥ (3 : ℕ), ∀ D ≥ D₀, ∃ Ct₀ ≥ (1 : ℝ), ∀ Ct ≥ Ct₀,
    ∃ c₀ Csplit βsplit : ℝ, c₀ ∈ Set.Ioc 0 1 ∧ 0 < Csplit ∧ 0 < βsplit ∧
    ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc 0 (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∃ ς : ℝ, 0 < ς ∧ ς ≤ Csplit * γ ^ βsplit ∧
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, ∀ r b : ℕ,
      let h := (blockLength κ γ).toNat
      r < h →
      ∀ V : Window d, V.scale = residueScale n h r b →
      ∀ cv : ℤ, ∀ T : Finset ℤ, IsRoot h Nstar V cv T → IsAdapted n h r b T →
      ∀ top : ℤ, V.scale ≤ top →
      ∀ ι : PureIndex RootAtom, ι.factors.length ≤ D → ι.rate ≤ 32 →
        let aStar := 32
        let σ := sigmaBar M
        let rs := rStar cT cstar γ h
        let ρ := radiusProfile Ct p γ rs
        let P := ι.profile CX ρ
        let Y := ι.eval (rootCountExp M.nu σ CX δcnt ε₀ h T V cv)
          (rootError M.nu M.gamma σ V cv s₀ rs)
        let Q := fun z ↦ childWeight M.nu M.gamma σ cb (thetaOne cT cstar γ h) h
          (childWindow h V z)
        let Qbar := childWeightBound d γ h
        let q := ENNReal.ofReal (4 * p)
        let S := if V.scale = bottomScale n h r b then ∅
          else (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
        let Splits := {E : ∀ (z : S) (a : Fin 3),
            RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T V cv z s₀ rs D aStar
              (fun ω ↦ Y ω * Q z a ω) |
          ∀ z a, (a = 2 → (E z a).free = fun _ ↦ 0) ∧
            eLpNorm (E z a).free q (completedLaw M) ≤ Qbar a * P ∧
            (∑ j, eLpNorm (fun ω ↦ (E z a).mult j ω * (E z a).selectedProfile CX ρ j ω) q
              (completedLaw M)) ≤ ENNReal.ofReal ς * Qbar a * P}
        Nonempty Splits ∧ ∀ E : Splits,
          let Ξ := windowSize (completedLaw M) (outsideSigma M V) p P Y Finset.univ fun z ↦
            childSize (completedLaw M) (outsideSigma M V) p CX ρ (ENNReal.ofReal ς) P Qbar (E.val z)
          (∀ G ≤ outsideSigma M V,
            @Indep _ (localSigma M V cv) G (completedSigma M) (completedLaw M) →
            ∀ᵐ ω ∂completedLaw M, condLExp G (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8) ∧
          (cv = V.scale → ∀ B : Set (Vec d), MeasurableSet B →
            (∀ y ∈ V.nbhd (rhoC d + 3), ∀ z ∈ B,
              Real.sqrt d * (3 : ℝ) ^ V.scale ≤ vecNorm (y - z)) →
            let G := sigmaGT M V.scale ⊔ sigmaLE M V.scale B
            ∀ᵐ ω ∂completedLaw M, condLExp G (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8) := by
  exact qib2_condLExp_windowSize_sq_le d hd cstar hcstar κ hκ Nstar hNstar
    hs₀ hCX hδ hε hcb hcT

end QuenchedIntermittency.Provider
