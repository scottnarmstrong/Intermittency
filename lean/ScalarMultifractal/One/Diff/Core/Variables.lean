module

public import AnomalousScaling.Prelim.CountGeo.Variables
public import ScalarMultifractal.One.Diff.Core.Annuli

/-! # The parts of the variables of the test (T1)

Source: `sections/14b-one.tex:363-377`. The variables `Ξ_k` and `Ψ_k` of the test at the scale `k` are
sums over the sites `ι` (annuli) and over the shells `m`. The variables of Claim B are their parts over
a set of sites or shells: `Ξ^loc`, `Ξ^fine` are the parts over `ι ≥ n_t + 2` at the centre of the buffer cell
and over `ι < n_t + 2` at the centre of the cell `I`; `Ψ^loc`, `Ψ^fine`, `Ψ^coarse` are the parts over
`n_t + 2 ≤ m ≤ ℓ_t`, over `m < n_t + 2` and over `m > ℓ_t`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root
open ScalarMultifractal.One.Diff.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ}

/-- The part of `Ξ_k(w) = ∑_{ι ≤ k} 3^{-s(k-ι)} Z_ι(w)` over the sites `ι ∈ S`. -/
@[expose] noncomputable def xiPart [NeZero d] (M : ABKModel d) (T : Finset ℤ) (w : Vec d) (S : Set ℤ)
    (k : ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 256 * (n : ℝ)))) *
    S.indicator (fun ι ↦ annularError M T w ι ω) (k - n)

/-- The part of `Ψ_k(w) = γ ∑_m 3^{-2s|k-m|} ζ_{k,m}²` over the shells `m ∈ S`. -/
@[expose] noncomputable def psiPart (γ : ℝ) (T : Finset ℤ) (w : Vec d) (S : Set ℤ) (k : ℤ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ENNReal.ofReal γ * ∑' m : ℤ, ENNReal.ofReal ((3 : ℝ) ^ (-(2 * (1 / 256) * |(k : ℝ) - m|))) *
    S.indicator (fun m ↦ countZeta γ T ω w k m ^ 2) m

/-- **(B2) for `Ξ`**: the part over the sites `ι ∈ S` reads, for `ι ∈ S` with `ι ≤ k`, the shells of scale at
most `ι - d_0` on the annulus of `ι`. -/
theorem measurable_xiPart [NeZero d] (M : ABKModel d) (T : Finset ℤ) (w : Vec d) (S : Set ℤ) (k : ℤ)
    {m : MeasurableSpace (ℤ → ShellField d)}
    (h : ∀ ι ∈ S, ι ≤ k → sigmaLE M (ι - separationDepth d) (siteAnnulus w ι) ≤ m) :
    Measurable[m] (xiPart M T w S k) := by
  let : MeasurableSpace (ℤ → ShellField d) := m
  refine Measurable.tsum fun n ↦ measurable_const.mul ?_
  by_cases hS : k - (n : ℤ) ∈ S
  · simp only [Set.indicator_of_mem hS]
    exact (measurable_annularError M T w _).mono (h _ hS (by lia)) le_rfl
  · simp only [Set.indicator_of_notMem hS]
    exact measurable_const

/-- **(B2) for `Ψ`**: the part over the shells `m ∈ S` is measurable if those suprema are. -/
theorem measurable_psiPart (γ : ℝ) (T : Finset ℤ) (w : Vec d) (S : Set ℤ) (k : ℤ)
    {m : MeasurableSpace (ℤ → ShellField d)}
    (h : ∀ i ∈ S, Measurable[m] fun ω ↦ countZeta γ T ω w k i) :
    Measurable[m] (psiPart γ T w S k) := by
  let : MeasurableSpace (ℤ → ShellField d) := m
  refine Measurable.const_mul (Measurable.tsum fun i ↦ measurable_const.mul ?_) _
  by_cases hS : i ∈ S
  · simp only [Set.indicator_of_mem hS]
    exact (h i hS).pow_const 2
  · simp only [Set.indicator_of_notMem hS]
    exact measurable_const

/-- `Ψ` is at most the sum of its parts over sets of shells which cover `ℤ`. -/
theorem countPsi_le_add (γ : ℝ) (T : Finset ℤ) (w : Vec d) (k : ℤ) (ω : ℤ → ShellField d)
    {S₁ S₂ S₃ : Set ℤ} (h : ∀ m, m ∈ S₁ ∨ m ∈ S₂ ∨ m ∈ S₃) :
    countPsi γ T ω w k ≤
      psiPart γ T w S₁ k ω + psiPart γ T w S₂ k ω + psiPart γ T w S₃ k ω := by
  rw [psiPart, psiPart, psiPart, ← mul_add, ← mul_add, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine mul_le_mul_right (ENNReal.tsum_le_tsum fun m ↦ ?_) _
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_right ?_ _
  rcases h m with h | h | h <;> rw [Set.indicator_of_mem h]
  · exact le_add_right le_self_add
  · exact le_add_right le_add_self
  · exact le_add_self

end ScalarMultifractal.One.Diff.Core
