module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.Shell.Solution
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# Consequences of the good event: comparisons of cubes

For the proof of AZ Lemma `l.fo.good` (`sections/13-first-order.tex:212-226`): volume comparison
of the oscillations and energies between cubes of nearby scales, and the bound of
`M(Q;φ) + 3^{(s-1)l} 𝔥_s(φ;Q)` for a solution on a cube with a small error.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On normalizedL2On_nonneg
  normalizedL2On_le_of_subset)
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open Homogenization.Book.Ch02 (vecNorm vecNorm_sq_eq_vecNormSq)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- Nested cubes have ordered scales. -/
theorem foGood_scale_le [NeZero d] {c c' : Vec d} {l l' : ℤ} (h : cube c l ⊆ cube c' l') :
    l ≤ l' := by
  have h' := ENNReal.toReal_mono (compare_cube_domain c' l').2.2.1 (measure_mono (μ := volume) h)
  rw [(compare_cube_domain c l).2.2.2, (compare_cube_domain c' l').2.2.2] at h'
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1
    ((pow_le_pow_iff_left₀ (zpow_nonneg zero_le_three _) (zpow_nonneg zero_le_three _)
      (NeZero.ne d)).1 h')

/-- `M(Q;φ) ≤ 3^{(1+d/2)n} M(Q';φ)` for `Q ⊆ Q'` whose scales differ by at most `n`. -/
theorem foGood_oscillation_le {c c' : Vec d} {l l' : ℤ} (h : cube c l ⊆ cube c' l') {n : ℕ}
    (hn : l' ≤ l + n) {φ : Vec d → ℝ} (hφ : MemLp φ 2 (volume.restrict (cube c' l'))) :
    cubeOscillation (cube c l) l φ ≤
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * n) * cubeOscillation (cube c' l') l' φ := by
  have h' := AnomalousScaling.TwoLevel.cubeOscillation_le_of_subset_box (AnomalousScaling.TwoLevel.isBox_cube c' l')
    (AnomalousScaling.TwoLevel.isBox_cube c l) h hφ
  rw [AnomalousScaling.TwoLevel.three_zpow_mul_sqrt_volume_cube] at h'
  refine h'.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    (mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)))
  have : (l' : ℝ) ≤ l + n := by exact_mod_cast hn
  linarith only [this]

/-- The same comparison for `M(Q;φ) + 3^{(s-1)l} 𝔥_s(φ;Q)`. -/
theorem foGood_osc_le [NeZero d] {s : ℝ} (hs : 0 ≤ s) {c c' : Vec d} {l l' : ℤ}
    (h : cube c l ⊆ cube c' l') {n : ℕ} (hn : l' ≤ l + n) {φ : Vec d → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (cube c' l'))) :
    foOsc s c l φ ≤ ENNReal.ofReal ((3 : ℝ) ^ ((1 + (d : ℝ) / 2) * n)) * foOsc s c' l' φ := by
  have hll : (l : ℝ) ≤ l' := by exact_mod_cast foGood_scale_le h
  have hn' : (l' : ℝ) ≤ l + n := by exact_mod_cast hn
  rw [foOsc, foOsc, mul_add]
  refine add_le_add ?_ ?_
  · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _)]
    exact ENNReal.ofReal_le_ofReal (foGood_oscillation_le h hn hφ)
  have hfrac := foFracSeminorm_subset_le h (volume_cube_pos c' l').ne'
    (volume_cube_lt_top c' l').ne s fun y ↦ Pi.single 0 (φ y)
  have hvol : ∀ (p : Vec d) (k : ℤ), volume (cube p k) = ENNReal.ofReal (((3 : ℝ) ^ k) ^ d) :=
    fun p k ↦ by
      rw [← (compare_cube_domain p k).2.2.2,
        ENNReal.ofReal_toReal (compare_cube_domain p k).2.2.1]
  have hratio : (volume (cube c' l') / volume (cube c l)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) / 2 * ((l' : ℝ) - l))) := by
    have h3 : (0 : ℝ) < ((3 : ℝ) ^ l) ^ d := by positivity
    rw [hvol, hvol, ← ENNReal.ofReal_div_of_pos h3,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← div_pow,
      ← zpow_sub₀ (three_ne_zero' ℝ), ← Real.rpow_intCast, ← Real.rpow_mul_natCast zero_le_three,
      ← Real.rpow_mul zero_le_three]
    congr 2
    push_cast
    ring
  rw [hratio] at hfrac
  refine (mul_le_mul' le_rfl hfrac).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _), ← Real.rpow_add three_pos,
    ← Real.rpow_add three_pos]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)) le_rfl
  have h1 : (d : ℝ) / 2 * ((l' : ℝ) - l) ≤ (d : ℝ) / 2 * n :=
    mul_le_mul_of_nonneg_left (by linarith only [hn']) (by positivity)
  have h2 : s * l ≤ s * l' := mul_le_mul_of_nonneg_left hll hs
  have h3 : s * ((l : ℝ) - l') ≤ 0 := by linarith only [h2]
  linear_combination h1 + hn' + h2

/-- `𝖾(Q;·) ≤ 3^{nd/2} 𝖾(Q';·)` for `Q ⊆ Q'` whose scales differ by at most `n`. -/
theorem foGood_energy_le (σ ν : ℝ) {c c' : Vec d} {l l' : ℤ} (h : cube c l ⊆ cube c' l')
    {n : ℕ} (hn : l' ≤ l + n) {G : Vec d → Vec d} (hG : MemVectorL2 (cube c' l') G) :
    foEnergy σ ν (cube c l) G ≤
      (3 : ℝ) ^ ((d : ℝ) / 2 * n) * foEnergy σ ν (cube c' l') G := by
  have hint : IntegrableOn (fun y ↦ vecNorm (G y) ^ 2) (cube c' l') := by
    simp only [vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hG.eval i).integrable_mul (hG.eval i)
  have hpos : ∀ (p : Vec d) (k : ℤ), 0 < (volume (cube p k)).toReal := fun p k ↦ by
    rw [(compare_cube_domain p k).2.2.2]
    positivity
  have h' := normalizedL2On_le_of_subset h (hpos c' l') (hpos c l) hint
  have hratio : Real.sqrt ((volume (cube c' l')).toReal / (volume (cube c l)).toReal) ≤
      (3 : ℝ) ^ ((d : ℝ) / 2 * n) := by
    rw [(compare_cube_domain c l).2.2.2, (compare_cube_domain c' l').2.2.2, ← div_pow,
      ← zpow_sub₀ (three_ne_zero' ℝ), Real.sqrt_eq_rpow, ← Real.rpow_intCast,
      ← Real.rpow_mul_natCast zero_le_three, ← Real.rpow_mul zero_le_three]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hn' : ((l' - l : ℤ) : ℝ) ≤ n := by exact_mod_cast (by lia : l' - l ≤ n)
    have := mul_le_mul_of_nonneg_left hn' (show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity)
    linear_combination this
  unfold foEnergy
  have := h'.trans (mul_le_mul_of_nonneg_right hratio (normalizedL2On_nonneg _ _))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg ν))
    (inv_nonneg.2 (Real.sqrt_nonneg σ))).trans_eq (by ring)

/-- The vanishing forcing has no fractional seminorm. -/
theorem foGood_fracSeminorm_zero (s : ℝ) (U : Set (Vec d)) :
    fracSeminorm s U (0 : Vec d → Vec d) = 0 := by
  have h : vecNormSq (0 : Vec d) = 0 := vecDot_zero_left _
  simp [fracSeminorm, h]

/-- **`l.fo.shell`(c) on a good cube**: if `-∇·η∇φ = ∇·g` in `V`, then
`M(Q;φ) + 3^{(s-1)l} 𝔥_s(φ;Q) ≤ C (𝖾(Q;φ) + 𝖿(Q;g))` on every cube `Q ⊆ V` with `ε(Q;η) ≤ 1`. -/
theorem foGood_osc_solution (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs4 : s ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (xV : Vec d) (mV : ℤ) (η : CoeffField d),
      IsUniformlyElliptic (cube xV mV) η →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ y ∂volume.restrict (cube xV mV), symmPart (η y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ g : Vec d → Vec d, MemVectorL2 (cube xV mV) g →
        fracSeminorm s (cube xV mV) g ≠ ∞ →
      ∀ φ : H1Function (cube xV mV), IsDivFormWeakSolutionOn η (cube xV mV) φ g →
      ∀ (c : Vec d) (l : ℤ), cube c l ⊆ cube xV mV → foError (s / 8) σ c l η ≤ 1 →
        foOsc s c l φ.toFun ≤
          ENNReal.ofReal (C * (foEnergy σ ν (cube c l) φ.grad + foForcing σ s c l g)) := by
  obtain ⟨C, hC, H⟩ := fo_shell_solution d hs hs4
  refine ⟨4 * C, by positivity, fun xV mV η hη ν hν hsymm σ hσ g hg hfin φ hφ c l h hε ↦ ?_⟩
  have hopen := (compare_cube_domain c l).1.isOpen
  have hfin' : fracSeminorm s (cube c l) g ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.div_ne_top (compare_cube_domain xV mV).2.2.1 (volume_cube_pos c l).ne')) hfin)
      (foFracSeminorm_subset_le h (volume_cube_pos xV mV).ne'
        (compare_cube_domain xV mV).2.2.1 s g)
  have h' := H c l η (compare_isUniformlyElliptic_mono hη h) ν hν
    (ae_restrict_of_ae_restrict_of_subset h hsymm) σ hσ g
    (hg.mono_measure (Measure.restrict_mono h le_rfl)) hfin' (φ.restrict hopen h)
    (isDivFormWeakSolutionOn_restrict hopen h hφ)
  refine (le_self_add.trans h').trans (ENNReal.ofReal_le_ofReal ?_)
  change C * (1 + foError (s / 8) σ c l η) * foEnergy σ ν (cube c l) φ.grad +
      C * (1 + foError (s / 8) σ c l η) ^ 2 * foForcing σ s c l g ≤ _
  have hε0 : 0 ≤ foError (s / 8) σ c l η := foError_nonneg (by linarith only [hs]) ..
  have he : 0 ≤ foEnergy σ ν (cube c l) φ.grad := foEnergy_nonneg ..
  have hf : 0 ≤ foForcing σ s c l g := foForcing_nonneg hσ.le ..
  have h1 : C * (1 + foError (s / 8) σ c l η) ≤ 4 * C := by
    have := mul_le_mul_of_nonneg_left
      (show 1 + foError (s / 8) σ c l η ≤ 4 by linarith only [hε]) hC.le
    rwa [mul_comm C 4] at this
  have h2 : C * (1 + foError (s / 8) σ c l η) ^ 2 ≤ 4 * C := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hε0])
      (show 1 + foError (s / 8) σ c l η ≤ 2 by linarith only [hε]) 2) hC.le
    linarith only [this]
  exact (add_le_add (mul_le_mul_of_nonneg_right h1 he)
    (mul_le_mul_of_nonneg_right h2 hf)).trans_eq (mul_add _ _ _).symm

end AnomalousScaling.FirstOrder
