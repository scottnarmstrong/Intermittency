module

public import AnomalousScaling.Root.Defs.Canonical
import AnomalousScaling.Root.CountA.Pointwise
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Model.Core.Model
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Root.CountA.OutsideMoment
import AnomalousScaling.Root.CountA.Regions
import AnomalousScaling.Root.Defs.Sigma
import Mathlib.Tactic.Linarith

/-!
# Heredity of counts along a chain

Lemma `l.root.count`(a) of AZ, `sections/07-root.tex:143–150`,
proved in `sections/07-root.tex:355–420`. The two windows are the
members of a chain with one gap. Bad-scale counts take values in
`ℝ≥0∞`, so subtraction of the allowance is truncated.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

/-- **Counts along chains, heredity** (`07:143–150`). The child rate allowance is subtracted at the
full gap. The outside contribution is measurable for both the child outside and parent local
σ-algebras. The range threshold can be chosen independently of `Ccircle` in this part. -/
theorem exists_count_heredity_of_budget (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ cε ∈ Set.Ioc (0 : ℝ) 1,
      ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
      ∀ {ε₀ δcnt CX : ℝ}, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
      ∀ (Nstar astar : ℕ) (Ccircle : ℝ), 1 ≤ Ccircle →
      ∃ cRange ∈ Set.Ioc (0 : ℝ) 1,
        ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
          ∀ {γ : ℝ}, γ ∈ Set.Ioc 0 γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
          ∀ {T : Finset ℤ}, IsMarkedScales h T →
          ∀ {V₀ V₁ : Window d}, V₀.rot = V₁.rot → V₀.scale ∈ T → V₁.scale ∈ T →
          V₁.centre ∈ cube V₀.centre (V₀.scale - 2) →
          let g := V₀.scale - V₁.scale
          (h : ℤ) ≤ g → g ≤ (Nstar : ℤ) * h →
          ∀ {cutoff : ℤ}, V₀.scale ≤ cutoff →
          ∀ {a : ℕ}, a ≤ astar → ∀ {q : ℝ}, 1 ≤ q → q ≤ cRange / (γ * (h : ℝ) ^ 2) →
          ∃ O : (ℤ → ShellField d) → ℝ,
            Measurable[outsideSigma M V₁ ⊓ localSigma M V₀ cutoff] O ∧
            (∀ ω, 0 ≤ O ω) ∧
            eLpNorm (fun ω ↦ Real.exp ((a : ℝ) * CX * O ω))
              (ENNReal.ofReal q) (completedLaw M) ≤ ENNReal.ofReal (2 * Real.exp ((a : ℝ) * CX)) ∧
            ∀ᵐ ω ∂M.P.toMeasure,
              let X₀ := windowCount M.nu (sigmaBar M) δcnt ε₀ h T V₀ cutoff ω
              let X₁ := windowCount M.nu (sigmaBar M) δcnt ε₀ h T V₁ V₀.scale ω
              let inner := if ENNReal.ofReal (cε * ε₀) <
                  canonicalError M.nu γ (sigmaBar M) V₁ V₀.scale .plus (1 / 32) 0 ω
                then (g : ℝ) else 0
              X₀ ≤ ENNReal.ofReal (O ω + inner) + (X₁ - ENNReal.ofReal (δcnt * (g : ℝ))) := by
  obtain ⟨D, Cfar, cε, γp, hD, hCfar, hcε, hcε', hγp, hpoint⟩ :=
    exists_countA_pointwise d hd hc.1
  refine ⟨cε, ⟨hcε, hcε'⟩, ?_⟩
  intro κ hκ ε₀ δcnt CX hε hδ hCX Nstar astar _ _
  let t := cε * ε₀
  have ht : 0 < t := mul_pos hcε hε.1
  obtain ⟨b, η, γm, hb, hη, hγm, hmom⟩ :=
    exists_countA_outside_moment d Nstar hd hc.1 hε.1 hε.2 hCfar hδ.1 hδ.2 hD ht
  obtain ⟨Cσ, γσ, hCσ, hγσ, hSig⟩ := sigmaBar_root_defect_le d hc.1 hκ.1 hκ.2 Nstar
  let cRange := min 1 (b / (((astar : ℝ) + 1) * CX))
  have hCX₀ := zero_lt_one.trans_le hCX
  have hcRange : 0 < cRange := lt_min zero_lt_one (div_pos hb (by positivity))
  refine ⟨cRange, ⟨hcRange, min_le_left ..⟩, ?_⟩
  let U := min (min η (t / Cσ)) (1 / (2 * ((Nstar : ℝ) + 1)))
  have hU : 0 < U := lt_min (lt_min hη (div_pos ht (zero_lt_one.trans_le hCσ))) (by positivity)
  obtain ⟨γs, hγs, hγs', hs⟩ := Range.exists_block_length_threshold hκ.1
    (max 8 (rhoC d + 3)) (a := 1) zero_lt_one 3 hU
  let γ₀ := min (min γp γm) (min γσ γs)
  refine ⟨γ₀, ⟨lt_min (lt_min hγp hγm) (lt_min hγσ hγs),
    (min_le_right ..).trans ((min_le_right ..).trans hγs')⟩, ?_⟩
  intro γ hrange M hM hrot h hh T hT V₀ V₁ hR hT₀ hT₁ hy g hgap hspan cutoff hcutoff a ha q hq hq'
  have he := hM.1
  subst γ
  have hγ := M.shellPrefix.gamma_pos
  have hγ₀ := hrange.2
  have hγ256 := hγ₀.trans ((min_le_right ..).trans ((min_le_right ..).trans hγs'))
  have ⟨hlarge, hsmall⟩ := hs M.gamma hγ
    (hγ₀.trans ((min_le_right ..).trans (min_le_right ..))) h hh
  simp only [Real.rpow_one, Real.rpow_ofNat] at hsmall
  have hh8 : 8 ≤ h := by exact_mod_cast (le_max_left _ _).trans hlarge
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hG : rhoC d + 3 ≤ (3 : ℝ) ^ (V₀.scale - V₁.scale) := by
    refine ((le_max_right _ _).trans hlarge).trans ?_
    have hp : (h : ℝ) ≤ (3 : ℝ) ^ h := by
      exact_mod_cast (show h ≤ 3 ^ h from (Nat.lt_pow_self (n := h) (by norm_num : 1 < 3)).le)
    exact hp.trans (by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) hgap)
  have hS := (Window.countA_child_nbhd_subset hR (by dsimp only [g] at hgap; omega) hy hG).2.trans
    (V₀.nbhd_mono (le_add_of_nonneg_left (by unfold rhoC rho2; positivity)) :
      V₀.nbhd 1 ⊆ V₀.nbhd (rhoC d + 1))
  have hH2 : M.gamma * (h : ℝ) ^ 2 ≤ U := by
    refine (mul_le_mul_of_nonneg_left ?_ hγ.le).trans hsmall
    rw [pow_succ (h : ℝ) 2]
    exact le_mul_of_one_le_right (sq_nonneg _) h1
  have hH : M.gamma * (h : ℝ) ≤ U :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ h1 (by norm_num)) hγ.le).trans hH2
  have hpow : (3 : ℝ) ^ (M.gamma * ((V₀.scale : ℝ) - V₁.scale)) ≤ 2 := by
    have hg' : (V₀.scale : ℝ) - V₁.scale ≤ Nstar * (h : ℝ) := by exact_mod_cast hspan
    have hl := (le_div_iff₀ (show 0 < 2 * ((Nstar : ℝ) + 1) by positivity)).1
      (hH.trans (min_le_right ..))
    have hg'' : M.gamma * ((V₀.scale : ℝ) - V₁.scale) ≤ 1 / 2 := by
      have hge := mul_le_mul_of_nonneg_left hg' hγ.le
      nlinarith only [hge, hl, show 0 ≤ M.gamma * (h : ℝ) by positivity]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hg'').trans ?_
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hϑ (i : ℤ) (hi : i ∈ Finset.Icc (V₁.scale + 2) V₀.scale) :
      |sigmaBar M i / sigmaBar M V₁.scale - 1| ≤ t := by
    obtain ⟨hi₁, hi₀⟩ := Finset.mem_Icc.1 hi
    have hspan' : i - V₁.scale ≤ 2 * (Nstar : ℤ) * h := by
      have hh₀ : 0 ≤ (Nstar : ℤ) * h := by positivity
      dsimp only [g] at hspan
      nlinarith only [hi₀, hspan, hh₀]
    have h := hSig M hM.2.1 (hγ₀.trans ((min_le_right ..).trans (min_le_left ..))) h hh
      V₁.scale i (by omega) hspan'
    have hsmall' := hH2.trans ((min_le_left ..).trans (min_le_right ..))
    have hCt := (le_div_iff₀' (zero_lt_one.trans_le hCσ)).1 hsmall'
    rw [← mul_assoc] at hCt
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (h.trans hCt)
  have hsmom : M.gamma * (h : ℝ) ^ 3 ≤ η := hsmall.trans
    ((min_le_left ..).trans (min_le_left ..))
  have hRate : ((a : ℝ) * CX) * q * (M.gamma * (h : ℝ) ^ 2) ≤ b := by
    have hh₀ : 0 < M.gamma * (h : ℝ) ^ 2 := by positivity
    have ha' : (a : ℝ) ≤ astar := by exact_mod_cast ha
    have hq'' := (le_div_iff₀ hh₀).1 hq'
    have hc' := (le_div_iff₀ (show 0 < ((astar : ℝ) + 1) * CX by positivity)).1
      (min_le_right 1 (b / (((astar : ℝ) + 1) * CX)))
    have hh' := mul_le_mul_of_nonneg_left hq'' (show 0 ≤ (a : ℝ) * CX by positivity)
    have hbound := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show (a : ℝ) ≤ astar + 1 by linarith only [ha']) hCX₀.le) hcRange.le
    linarith only [hh', hbound, hc']
  obtain ⟨hfinite, hO, hO₀, hOexp⟩ := hmom M hM hrot (hγ₀.trans
    ((min_le_left ..).trans (min_le_right ..))) hh8 hsmom hT hR hT₁
      (by dsimp only [g] at hgap; omega) hspan hcutoff
  refine ⟨_, hO, hO₀, hOexp (by positivity) hq hRate, ?_⟩
  filter_upwards [hfinite, Cutoff.ae_lowerTailGood M] with ω hfin hgood
  exact hpoint M hM.2.1 (hγ₀.trans ((min_le_left ..).trans (min_le_left ..))) hγ256
    hε.1 hε.2 hh8 hT hR hT₀ hT₁ hgap hcutoff hS hpow hϑ hδ.1.le ω hgood hfin.1 hfin.2

/-- Heredity in the original pressure range. -/
theorem exists_count_heredity_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ cε ∈ Set.Ioc (0 : ℝ) 1,
      ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
      ∀ {ε₀ δcnt CX : ℝ}, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
      ∀ (Nstar astar : ℕ) (Ccircle : ℝ), 1 ≤ Ccircle →
      ∃ cRange ∈ Set.Ioc (0 : ℝ) 1,
        ∀ c ∈ Set.Ioc 0 cRange, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
          ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
          ∀ {T : Finset ℤ}, IsMarkedScales h T →
          ∀ {V₀ V₁ : Window d}, V₀.rot = V₁.rot → V₀.scale ∈ T → V₁.scale ∈ T →
          V₁.centre ∈ cube V₀.centre (V₀.scale - 2) →
          let g := V₀.scale - V₁.scale
          (h : ℤ) ≤ g → g ≤ (Nstar : ℤ) * h →
          ∀ {cutoff : ℤ}, V₀.scale ≤ cutoff →
          ∀ {a : ℕ}, a ≤ astar → ∀ {q : ℝ}, 1 ≤ q → q ≤ cRange / (γ * (h : ℝ) ^ 2) →
          ∃ O : (ℤ → ShellField d) → ℝ,
            Measurable[outsideSigma M V₁ ⊓ localSigma M V₀ cutoff] O ∧
            (∀ ω, 0 ≤ O ω) ∧
            eLpNorm (fun ω ↦ Real.exp ((a : ℝ) * CX * O ω))
              (ENNReal.ofReal q) (completedLaw M) ≤ ENNReal.ofReal (2 * Real.exp ((a : ℝ) * CX)) ∧
            ∀ᵐ ω ∂M.P.toMeasure,
              let X₀ := windowCount M.nu (sigmaBar M) δcnt ε₀ h T V₀ cutoff ω
              let X₁ := windowCount M.nu (sigmaBar M) δcnt ε₀ h T V₁ V₀.scale ω
              let inner := if ENNReal.ofReal (cε * ε₀) <
                  canonicalError M.nu γ (sigmaBar M) V₁ V₀.scale .plus (1 / 32) 0 ω
                then (g : ℝ) else 0
              X₀ ≤ ENNReal.ofReal (O ω + inner) + (X₁ - ENNReal.ofReal (δcnt * (g : ℝ))) := by
  obtain ⟨cε, hcε, H⟩ := exists_count_heredity_of_budget d hd hc
  refine ⟨cε, hcε, ?_⟩
  intro κ hκ ε₀ δcnt CX hε hδ hCX Nstar astar Ccircle hCcircle
  obtain ⟨cRange, hcRange, γ₀, hγ₀, H⟩ := H hκ hε hδ hCX Nstar astar Ccircle hCcircle
  exact ⟨cRange, hcRange, fun _ _ ↦ ⟨γ₀, hγ₀, fun hr ↦ H ⟨hr.1, hr.2.1⟩⟩⟩

/-- The order-two specialization, in the range of AZ Definition 3.1. -/
theorem exists_count_heredity (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ cε ∈ Set.Ioc (0 : ℝ) 1,
      ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
      ∀ {ε₀ δcnt CX : ℝ}, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
      ∀ (Nstar astar : ℕ) (Ccircle : ℝ), 1 ≤ Ccircle →
      ∃ cRange ∈ Set.Ioc (0 : ℝ) 1,
        ∀ c ∈ Set.Ioc 0 cRange, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
          ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
          ∀ {T : Finset ℤ}, IsMarkedScales h T →
          ∀ {V₀ V₁ : Window d}, V₀.rot = V₁.rot → V₀.scale ∈ T → V₁.scale ∈ T →
          V₁.centre ∈ cube V₀.centre (V₀.scale - 2) →
          let g := V₀.scale - V₁.scale
          (h : ℤ) ≤ g → g ≤ (Nstar : ℤ) * h →
          ∀ {cutoff : ℤ}, V₀.scale ≤ cutoff →
          ∀ {a : ℕ}, a ≤ astar → ∀ {q : ℝ}, 1 ≤ q → q ≤ cRange / (γ * (h : ℝ) ^ 2) →
          ∃ O : (ℤ → ShellField d) → ℝ,
            Measurable[outsideSigma M V₁ ⊓ localSigma M V₀ cutoff] O ∧
            (∀ ω, 0 ≤ O ω) ∧
            eLpNorm (fun ω ↦ Real.exp ((a : ℝ) * CX * O ω))
              (ENNReal.ofReal q) (completedLaw M) ≤ ENNReal.ofReal (2 * Real.exp ((a : ℝ) * CX)) ∧
            ∀ᵐ ω ∂M.P.toMeasure,
              let X₀ := windowCount M.nu (sigmaBar M) δcnt ε₀ h T V₀ cutoff ω
              let X₁ := windowCount M.nu (sigmaBar M) δcnt ε₀ h T V₁ V₀.scale ω
              let inner := if ENNReal.ofReal (cε * ε₀) <
                  canonicalError M.nu γ (sigmaBar M) V₁ V₀.scale .plus (1 / 32) 0 ω
                then (g : ℝ) else 0
              X₀ ≤ ENNReal.ofReal (O ω + inner) + (X₁ - ENNReal.ofReal (δcnt * (g : ℝ))) := by
  have H := exists_count_heredity_of_one_le d hd hc
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

end AnomalousScaling.Root
