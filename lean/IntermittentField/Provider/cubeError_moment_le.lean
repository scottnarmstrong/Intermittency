module

public import IntermittentField.Frozen.Defs.cubeError
import AnomalousScaling.Root.Moments.Estimate
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Prelim.Count.PathLaw
import IntermittentField.Frozen.pathError_eq_cubeError

/-! Proof of the theorem `IntermittentField.cubeError_moment_le` (Lemma 8.2, (8.3),
`sections/05-dissipation.tex:31-35`, proof `:43`): AZ `Root.l_root_moments` with `s₀ = s = 1/32`, `R = 1`,
`i = l ≤ m = L` (so `t = 0`) and `p = 2`; `γ₀` is shrunk until `(γ, 2)` is in `admissibleRange`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem cubeError_moment_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C c γ₀ : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (x : Vec d) (l : ℤ), l ≤ m → ∀ r : ℝ, 1 ≤ r → r ≤ c / γ →
      eLpNorm (fun ω ↦ cubeError M m x l (1 / 32) ω) (ENNReal.ofReal r) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt (r * γ)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Chom₀, -, h⟩ := Root.l_root_moments d hd cstar κ ⟨hcstar.1, hcstar.2⟩ ⟨hκ.1, hκ.2⟩
  obtain ⟨C, c₀, hC, hc₀, h⟩ := h Chom₀ le_rfl 0 (1 / 32) ⟨by norm_num, le_rfl⟩
  obtain ⟨γ₁, hγ₁, h⟩ := h c₀ ⟨hc₀.1, le_rfl⟩
  obtain ⟨δ, hδ, -, hδγ⟩ := Range.exists_block_length_threshold hκ.1 0
    (by norm_num : (0 : ℝ) < 1) 1 (show 0 < (c₀ / 2) ^ 2 from by have := hc₀.1; positivity)
  refine ⟨2 * C, c₀, min δ γ₁, by linarith [hC], hc₀.1, lt_min hδ hγ₁.1, ?_⟩
  intro γ hγ hγ₀ M hM hrot m x l hlm r hr hrc
  have hγδ := hγ₀.trans (min_le_left _ _)
  have hγγ₁ := hγ₀.trans (min_le_right _ _)
  have hrγ : r * γ ≤ c₀ := (le_div_iff₀ hγ).1 hrc
  have hnon : 0 ≤ blockLength κ γ :=
    Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  have hh : ((blockLength κ γ).toNat : ℤ) = blockLength κ γ := Int.toNat_of_nonneg hnon
  have hγ256 : γ ≤ 1 / 256 := hγγ₁.trans hγ₁.2
  have hh4 := Range.four_le_block_length hγ hγ256 hκ.1 hh
  have hcast : ((blockLength κ γ : ℤ) : ℝ) = ((blockLength κ γ).toNat : ℝ) := by
    rw [← Int.cast_natCast, hh]
  have hrange : (γ, 2) ∈ admissibleRange κ c₀ γ₁ := by
    refine ⟨hγ, hγγ₁, le_rfl, ?_⟩
    have hP := (hδγ γ hγ hγδ _ hh).2
    rw [Real.rpow_one, Real.rpow_one] at hP
    have hH : (4 : ℝ) ≤ ((blockLength κ γ).toNat : ℝ) := by exact_mod_cast hh4
    have hpos : 0 < γ * ((blockLength κ γ : ℤ) : ℝ) := by rw [hcast]; positivity
    show 2 ≤ c₀ * (γ * ((blockLength κ γ : ℤ) : ℝ)) ^ (-(1 / 2 : ℝ))
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hpos)]
    have : Real.sqrt (γ * ((blockLength κ γ : ℤ) : ℝ)) ≤ c₀ / 2 := by
      rw [hcast]
      exact Real.sqrt_le_iff.2 ⟨by linarith [hc₀.1], hP⟩
    linarith
  have hb := h γ 2 hrange M hM hrot 1 (one_mem _) x l m (by simp; omega) (1 / 32)
    ⟨le_rfl, by norm_num⟩ r ⟨hr, hrc⟩
  have hl0 : max (0 : ℝ) ((l : ℝ) - m) = 0 := max_eq_left (by simp [hlm])
  simp only [hl0, mul_zero, Real.rpow_zero, add_zero, one_mul] at hb
  have hnn (ω : ℤ → ShellField d) : 0 ≤ cubeError M m x l (1 / 32) ω :=
    homogErrorS_nonneg (by norm_num) ..
  have hmeas : Measurable fun ω ↦ cubeError M m x l (1 / 32) ω := by
    have := measurable_pathError M.nu_pos (sigmaBar M) ∅ (one_mem _) x l m (Annealed.sigmaBar M l).2
    simpa only [pathError_eq_cubeError M ∅ _ x hlm, pathCentre_empty] using this
  have hr' : eLpNorm (fun ω ↦ cubeError M m x l (1 / 32) ω) (ENNReal.ofReal r) M.P.toMeasure =
      eLpNorm (fun ω ↦ ENNReal.ofReal (cubeError M m x l (1 / 32) ω)) (ENNReal.ofReal r)
        M.P.toMeasure :=
    eLpNorm_congr_enorm_ae hmeas.aestronglyMeasurable
      (ENNReal.measurable_ofReal.comp hmeas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.enorm_eq_ofReal (hnn ω), enorm_eq_self])
  simp only [min_eq_left hlm] at hb
  rw [hr']
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hs : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have := Real.sqrt_nonneg (r * γ)
  nlinarith [mul_nonneg (by linarith : 0 ≤ C) this]

end IntermittentField.Provider
