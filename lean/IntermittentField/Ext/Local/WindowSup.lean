module

public import IntermittentField.Exponents.Maximal.Moment
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Weighted.Defs.Maximal

/-!
# Fact (M2) with the infinite top

`sections/08-exponents.tex:146-154`, for the tops `l̄ → ∞`: by monotone convergence the supremum of
the maximal observables over all cutoffs `l' ≥ l` has the bound of the finite tops.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace IntermittentField

/-- **(M2) with the infinite top.** In the molecular regime the mean of
`sup_{l' ≥ l} S*_w(a_{l'})` is at most `C^p 𝒮^ν_p(l;n)`. -/
theorem exlocal_sup_window (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ C ≥ (1 : ℝ), ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ ≥ Cδ₀,
    ∃ c ∈ Set.Ioc (0 : ℝ) 1, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ), molecularRatio M.nu γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (w : Window d) (hn : n + 2 ≤ w.scale),
      (∫⁻ ω, ⨆ (l : ℤ) (_ : w.scale ≤ l),
          maximalObservable (sigmaBar M) Cδ n e' p w (coeffField M.nu l ω) ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C ^ p) * structureFn M e' p w.scale n hn := by
  obtain ⟨C, hC, Cδ₀, hCδ₀, H⟩ := exmax_M2 d hd hcstar hκ
  refine ⟨C, hC, Cδ₀, hCδ₀, fun Cδ hCδ ↦ ?_⟩
  obtain ⟨c, hc, γ₀, hγ₀, H⟩ := H Cδ hCδ
  refine ⟨c, hc, γ₀, hγ₀, fun {γ p} hr M hM hrot n hmol e' he' w hn ↦ ?_⟩
  have hp : 0 ≤ p := zero_le_two.trans hr.2.2.1
  set F : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦
    flatObservable (sigmaBar M) Cδ M.nu n e' p (w.scale + k) w ω with hF
  have hm : ∀ k, Measurable (F k) := fun k ↦
    measurable_flatObservable M.nu_pos (sigmaBar M) Cδ e' hn hp fun l _ x _ i j ↦
      (measurable_apply_entry x i j).comp (measurable_coeffField M.nu l)
  have hmono : Monotone F := fun a b hab ω ↦
    Finset.sup_mono (Finset.Icc_subset_Icc le_rfl (by omega))
  have hsup : ∀ ω, (⨆ (l : ℤ) (_ : w.scale ≤ l),
      maximalObservable (sigmaBar M) Cδ n e' p w (coeffField M.nu l ω)) = ⨆ k, F k ω := by
    intro ω
    refine le_antisymm (iSup₂_le fun l hl ↦ ?_) (iSup_le fun k ↦ Finset.sup_le fun l hl ↦ ?_)
    · refine le_iSup_of_le (l - w.scale).toNat (Finset.le_sup (f := fun l ↦
        maximalObservable (sigmaBar M) Cδ n e' p w (coeffField M.nu l ω))
        (Finset.mem_Icc.2 ⟨hl, by omega⟩))
    · exact le_iSup₂ (f := fun (l : ℤ) (_ : w.scale ≤ l) ↦
        maximalObservable (sigmaBar M) Cδ n e' p w (coeffField M.nu l ω)) l (Finset.mem_Icc.1 hl).1
  simp only [hsup]
  rw [lintegral_iSup hm hmono]
  exact iSup_le fun k ↦ H hr M hM hrot n hmol e' he' w hn _ (by omega)

end IntermittentField
