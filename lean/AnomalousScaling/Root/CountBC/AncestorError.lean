module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Root.CountBC.CubeExpansion
import AnomalousScaling.Root.CountBC.TopError
import AnomalousScaling.Root.CountBC.SumExpansion
import AnomalousScaling.Root.Algebra.Calculus
import AnomalousScaling.Weighted.TransferB.TopCubes
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus

/-!
# Canonical error expansions at the terminal root

The sum over the ancestor's top cubes in AZ, sections/07-root.tex:447–458.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root.Algebra
open scoped ENNReal BigOperators

namespace AnomalousScaling.Root

/-- An ancestor's zero-radius plus error has a rate-zero cubic expansion at the terminal root. -/
theorem exists_count_chain_ancestor_expansion_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hc : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    {cT Ct : ℝ} (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct) :
    ∃ C cRange : ℝ, 1 ≤ C ∧ cRange ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc 0 cRange, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
        ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
        ∀ {T : Finset ℤ} {V W : Window d} {cV L : ℤ}, IsRoot h Nstar V cV T →
          V.rot = W.rot → V.scale ≤ W.scale → W.scale - V.scale ≤ (Nstar : ℤ) * h →
          W.scale + 2 ≤ L → outsideSigma M W ≤ outsideSigma M V →
          ∀ CX δcnt ε₀ : ℝ,
          let σ := sigmaBar M
          let rs := rStar cT cstar γ h
          let Y := canonicalError M.nu γ σ W L .plus (1 / 32) 0
          ∃ (ι : Type) (hι : Countable ι),
            let : Countable ι := hι
            ∃ E : RootExpansion M M.nu γ σ CX δcnt ε₀ h T V cV s₀ rs ι Y,
              (∀ j, (E.index j).Admissible 3 0) ∧
              ∀ m ∈ Set.Icc 1 (cRange / (γ * (h : ℝ) ^ 2)),
                E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal m) ≤
                  ENNReal.ofReal (C * Real.sqrt (max p m * γ)) := by
  obtain ⟨C, cRange, hC, hcRange, hexp⟩ :=
    exists_count_chain_cube_expansion_of_one_le d hd hc hκ Nstar hs₀ hcT hCt
  obtain ⟨B, hcover⟩ := AnomalousScaling.Weighted.exists_transfer_top_cubes d
  let f : ℝ := (3 : ℝ) ^ (1 / 16 : ℝ)
  have hf : 1 ≤ f := Real.one_le_rpow (by norm_num) (by norm_num)
  let A := f * ((B : ℝ) + 1) * C
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hf (le_add_of_nonneg_left (Nat.cast_nonneg B))) hC
  refine ⟨A, cRange, hA, hcRange, fun c hc' ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hexp⟩ := hexp c hc'
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot h hh T V W cV L hroot hR hs hspan hL hout CX δcnt ε₀ σ rs Y
  obtain ⟨S, hS, hSm, _, hSc⟩ := hcover W .plus
  let X x ω := ENNReal.ofReal (homogErrorS (1 / 32 : ℝ) (W.rot : Mat d)
    x (W.scale + 2) (canonicalField M.nu W L .plus ω) (σ W.scale))
  let cnt := rootCountExp M.nu σ CX δcnt ε₀ h T V cV
  let err := rootError M.nu γ σ V cV s₀ rs
  let out := outsideSigma M V
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  let μ := completedLaw M
  let prof := radiusProfile Ct p γ rs
  let Lmax := cRange / (γ * (h : ℝ) ^ 2)
  let cost (q : ℝ≥0∞) := if q ≠ ⊤ ∧ q.toReal ∈ Set.Icc 1 Lmax then
    ENNReal.ofReal (C * Real.sqrt (max p q.toReal * γ)) else ⊤
  obtain ⟨ι, hi, E, hE, hEn⟩ := Expansion.exists_finset_sum (μ := μ)
    (outside := out) (countExp := cnt) (error := err) S X (D := 3) (a := 0)
    CX prof (fun _ ↦ cost) (fun x hx ↦ by
      obtain ⟨ι, hi, E, hE, hnorm⟩ :=
        hexp hr M hM hrot hh hroot hR hs hspan hL hout x (hSm x hx) CX δcnt ε₀
      refine ⟨ι, hi, E, hE, fun q ↦ ?_⟩
      by_cases hq : q ≠ ⊤ ∧ q.toReal ∈ Set.Icc 1 Lmax
      · change _ ≤ (if q ≠ ⊤ ∧ q.toReal ∈ Set.Icc 1 Lmax then _ else _)
        rw [ite_eq_left hq]
        have H := hnorm q.toReal hq.2
        rw [ENNReal.ofReal_toReal hq.1] at H
        exact H
      · change _ ≤ (if q ≠ ⊤ ∧ q.toReal ∈ Set.Icc 1 Lmax then _ else _)
        rw [ite_eq_right hq]
        exact le_top)
  let : Countable ι := hi
  let F := E.mulOutside (Z := fun _ ↦ ENNReal.ofReal f) measurable_const
  let G : RootExpansion M M.nu γ σ CX δcnt ε₀ h T V cV s₀ rs ι Y :=
    ⟨F.coeff, F.measurable_coeff, F.index, by
      filter_upwards [F.dominates] with ω hω
      refine (canonicalPlus_le_sum_top M.nu_pos γ σ W L (by norm_num : 0 < (1 / 32 : ℝ))
        le_rfl (Provider.Orlicz.sigmaBar_pos M W.scale) ω S hSm hSc).trans ?_
      refine le_trans (b := ENNReal.ofReal f * ∑ x ∈ S, X x ω) ?_ hω
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ homogErrorS_nonneg (by norm_num : 0 < (1 / 32 : ℝ)) ..,
        ← ENNReal.ofReal_mul (zero_le_one.trans hf)]
      norm_num [f]⟩
  refine ⟨ι, hi, G, hE, fun m hm ↦ ?_⟩
  let q := ENNReal.ofReal m
  have hm₀ : 0 ≤ m := zero_le_one.trans hm.1
  have hq : q.toReal = m := ENNReal.toReal_ofReal hm₀
  change F.norm CX prof q ≤ _
  refine (E.norm_mulOutside_const_le (outsideSigma_le_completedSigma M V) _ CX prof q).trans ?_
  refine (mul_le_mul' le_rfl (hEn q)).trans ?_
  have hqnt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqI : q.toReal ∈ Set.Icc 1 Lmax := by rw [hq]; exact hm
  have hcost : cost q = ENNReal.ofReal (C * Real.sqrt (max p m * γ)) := by
    change (if q ≠ ⊤ ∧ q.toReal ∈ Set.Icc 1 Lmax then _ else _) = _
    rw [ite_eq_left ⟨hqnt, hqI⟩, hq]
  simp only [hcost, Finset.sum_const, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (zero_le_one.trans hf)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hB : (S.card : ℝ) ≤ (B : ℝ) + 1 := by exact_mod_cast hS.trans (Nat.le_succ _)
  dsimp only [A]
  calc
    _ ≤ f * (((B : ℝ) + 1) * (C * Real.sqrt (max p m * γ))) := by gcongr
    _ = _ := by ring

/-- The order-two specialization, in the range of AZ Definition 3.1. -/
theorem exists_count_chain_ancestor_expansion (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hc : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    {cT Ct : ℝ} (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct) :
    ∃ C cRange : ℝ, 1 ≤ C ∧ cRange ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc 0 cRange, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
        ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
        ∀ {T : Finset ℤ} {V W : Window d} {cV L : ℤ}, IsRoot h Nstar V cV T →
          V.rot = W.rot → V.scale ≤ W.scale → W.scale - V.scale ≤ (Nstar : ℤ) * h →
          W.scale + 2 ≤ L → outsideSigma M W ≤ outsideSigma M V →
          ∀ CX δcnt ε₀ : ℝ,
          let σ := sigmaBar M
          let rs := rStar cT cstar γ h
          let Y := canonicalError M.nu γ σ W L .plus (1 / 32) 0
          ∃ (ι : Type) (hι : Countable ι),
            let : Countable ι := hι
            ∃ E : RootExpansion M M.nu γ σ CX δcnt ε₀ h T V cV s₀ rs ι Y,
              (∀ j, (E.index j).Admissible 3 0) ∧
              ∀ m ∈ Set.Icc 1 (cRange / (γ * (h : ℝ) ^ 2)),
                E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal m) ≤
                  ENNReal.ofReal (C * Real.sqrt (max p m * γ)) := by
  have H := exists_count_chain_ancestor_expansion_of_one_le d hd hc hκ Nstar hs₀ hcT hCt
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

end AnomalousScaling.Root
