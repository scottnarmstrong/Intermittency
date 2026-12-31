module

public import SpontaneousStochasticity.Interfaces.Compare
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! # Smooth extension and derivative bounds for the comparison bump -/

public section

namespace SpontaneousStochasticity.Compare

open scoped NNReal ContDiff Topology

/-- Extend the bump by its constant value to the negative half-line. -/
theorem comparison_bump_extension {ψ : ℝ → ℝ} (hψ : Interfaces.Compare.IsComparisonBump ψ) :
    let φ : ℝ → ℝ := fun t => ψ (max t 0)
    Set.EqOn φ ψ (Set.Ici 0) ∧ ContDiff ℝ (⊤ : ℕ∞) φ := by
  intro φ
  have heq : Set.EqOn φ ψ (Set.Ici 0) := fun t ht => by
    change ψ (max t 0) = ψ t
    rw [max_eq_left ht]
  refine ⟨heq, contDiff_iff_contDiffAt.mpr fun t => ?_⟩
  by_cases ht : 0 < t
  · have hn : Set.Ici (0 : ℝ) ∈ 𝓝 t := Filter.mem_of_superset (lt_mem_nhds ht) Set.Ioi_subset_Ici_self
    exact (hψ.1.contDiffAt hn).congr_of_eventuallyEq
      (Filter.mem_of_superset hn heq)
  · have ht' : t < (1 : ℝ) / 2 := by linarith
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      (Filter.mem_of_superset (gt_mem_nhds ht') fun u hu => ?_)
    exact hψ.2.2.1 _ ⟨le_max_right _ _, max_le hu.le (by norm_num)⟩

private theorem comparison_bump_bounded_on_halfLine {g : ℝ → ℝ}
    (hcont : Continuous g) (hzero : ∀ t > 1, g t = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, |g t| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).bddAbove_image
    hcont.abs.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t ht => ?_⟩
  by_cases h : t ≤ 1
  · exact (hB (Set.mem_image_of_mem _ ⟨ht, h⟩)).trans (le_max_left _ _)
  · rw [hzero t (lt_of_not_ge h), abs_zero]
    exact le_max_right _ _

/-- Smoothness and support give a single bound on both derivatives on the half-line. -/
theorem comparison_bump_derivatives_bounded {ψ : ℝ → ℝ}
    (hψ : Interfaces.Compare.IsComparisonBump ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0,
      |derivWithin ψ (Set.Ici 0) t| ≤ B ∧
      |derivWithin (derivWithin ψ (Set.Ici 0)) (Set.Ici 0) t| ≤ B := by
  let φ : ℝ → ℝ := fun t => ψ (max t 0)
  obtain ⟨heq, hφ⟩ := comparison_bump_extension hψ
  have hφz : Set.EqOn φ (0 : ℝ → ℝ) (Set.Ioi 1) :=
    fun t ht => by
      have ht' : 1 < t := ht
      exact (heq (show 0 ≤ t by linarith)).trans (hψ.2.2.2 t ht'.le)
  have hz₁ : Set.EqOn (deriv φ) (0 : ℝ → ℝ) (Set.Ioi 1) := by
    simpa only [deriv_zero] using hφz.deriv isOpen_Ioi
  have hz₂ : Set.EqOn (deriv (deriv φ)) (0 : ℝ → ℝ) (Set.Ioi 1) := by
    simpa only [deriv_zero] using hz₁.deriv isOpen_Ioi
  have hφ₁ : ContDiff ℝ 1 (deriv φ) := ((contDiff_infty_iff_deriv.mp hφ).2.of_le (by norm_num))
  obtain ⟨B₁, hB₁, hb₁⟩ := comparison_bump_bounded_on_halfLine
    (hφ.continuous_deriv (by norm_num)) (fun t ht => hz₁ ht)
  obtain ⟨B₂, _, hb₂⟩ := comparison_bump_bounded_on_halfLine
    (hφ₁.continuous_deriv_one) (fun t ht => hz₂ ht)
  have hs : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici _
  have heq₁ : Set.EqOn (derivWithin ψ (Set.Ici 0)) (deriv φ) (Set.Ici 0) := by
    intro t ht
    rw [derivWithin_congr heq.symm (heq.symm ht)]
    exact (hφ.differentiable (by norm_num) t).derivWithin (hs t ht)
  have heq₂ : Set.EqOn (derivWithin (derivWithin ψ (Set.Ici 0)) (Set.Ici 0))
      (deriv (deriv φ)) (Set.Ici 0) := by
    intro t ht
    rw [derivWithin_congr heq₁ (heq₁ ht)]
    exact (hφ₁.differentiable (by norm_num) t).derivWithin (hs t ht)
  refine ⟨max B₁ B₂, hB₁.trans (le_max_left _ _), fun t ht => ?_⟩
  rw [heq₁ ht, heq₂ ht]
  exact ⟨(hb₁ t ht).trans (le_max_left _ _), (hb₂ t ht).trans (le_max_right _ _)⟩

/-- The extension is Lipschitz on the full real line. -/
theorem comparison_bump_lipschitz {ψ : ℝ → ℝ}
    (hψ : Interfaces.Compare.IsComparisonBump ψ) :
    ∃ (φ : ℝ → ℝ) (L : ℝ≥0),
      Set.EqOn φ ψ (Set.Ici 0) ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧ LipschitzWith L φ := by
  let φ : ℝ → ℝ := fun t => ψ (max t 0)
  obtain ⟨heq, hφ⟩ := comparison_bump_extension hψ
  obtain ⟨B, hB, hb⟩ := comparison_bump_derivatives_bounded hψ
  have hf := hφ.differentiable (by simp)
  refine ⟨φ, ⟨B, hB⟩, heq, hφ, lipschitzWith_of_nnnorm_deriv_le hf fun t => ?_⟩
  change ‖deriv φ t‖ ≤ B
  by_cases ht : 0 ≤ t
  · have hs : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici _
    have h := (hf t).derivWithin (hs t ht)
    rw [derivWithin_congr heq (heq ht)] at h
    rw [← h, Real.norm_eq_abs]
    exact (hb t ht).1
  · have hconst : Set.EqOn φ (fun _ => ψ 0) (Set.Iio 0) := fun u hu => by
      change ψ (max u 0) = ψ 0
      rw [max_eq_right (le_of_lt hu)]
    have hz := hconst.deriv isOpen_Iio (lt_of_not_ge ht)
    rw [hz, deriv_const, norm_zero]
    exact hB

end SpontaneousStochasticity.Compare
