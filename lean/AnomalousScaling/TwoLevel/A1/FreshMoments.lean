module

public import AnomalousScaling.TwoLevel.Defs.Config
public import AnomalousScaling.Frozen.Defs.blockFresh
public import AnomalousScaling.Frozen.Defs.sigmaIoc
import AnomalousScaling.Fresh.Fresh.Concentration
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.Fresh.Fresh.Ratio
import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.Common.SubGaussian.Moments

/-!
# Measurability and moments of the fresh matrix

The fresh matrix in AZ 09:394 is measurable in the completed upper band.
The estimate is uniform as soon as the moment order times the clock length
(q\gamma(m-L)) is bounded.
-/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.SubGaussian
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {n L' L m : ℤ}

/-- The fresh matrix in a configuration is measurable in its upper shell band. -/
theorem measurable_blockFresh [NeZero d] (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) :
    Measurable[sigmaIoc M L m] (blockFresh M hs i) := by
  have hD := subcube_subset_cube (x := (0 : Fin d → ℤ)) (k := L) (k' := L - 2)
    (by omega) hs.2.2 (by simpa using i.2.1)
  have he : m - ((m - L).toNat : ℤ) = L := by omega
  have hm := (Fresh.freshMatrix_measurable_and_map_neg M (latticePt n 0) m
    (m - L).toNat _ hD).1
  rwa [he] at hm

/-- Uniform moments of the configuration fresh matrix, at orders with bounded
(q\gamma(m-L)). The norm bound also gives finiteness of the moment. -/
theorem exists_eLpNorm_one_add_blockFresh_le (d : ℕ) [NeZero d]
    {cstar B : ℝ} (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      ∀ {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
        (i : pairIndex d n L' L m) (q : ℝ), 1 ≤ q → q * γ * ((m - L : ℤ) : ℝ) ≤ B →
        eLpNorm (fun ω ↦ 1 + matrixOperatorNorm (blockFresh M hs i ω))
          (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal C := by
  obtain ⟨K, γ₀, hK, hγ₀, hRatio⟩ :=
    Fresh.exists_freshMatrix_shell_ratio d (B := B) hcstar
  refine ⟨1 + 2 * (d : ℝ) ^ 2 * K * Real.sqrt (48 * B), γ₀, ?_, hγ₀, ?_⟩
  · have : 0 ≤ 2 * (d : ℝ) ^ 2 * K * Real.sqrt (48 * B) := by
      exact mul_nonneg (by positivity) (Real.sqrt_nonneg (48 * B))
    linarith
  intro γ hγ hsmall M hM n L' L m hs i q hq hqB
  let g := (m - L).toNat
  have hg : (g : ℤ) = m - L := Int.toNat_of_nonneg (sub_nonneg.2 hs.2.2)
  have hgR : (g : ℝ) = ((m - L : ℤ) : ℝ) := by exact_mod_cast hg
  have hqB' : q * (γ * (g : ℝ)) ≤ B := by rw [hgR, ← mul_assoc]; exact hqB
  have hgB : γ * g ≤ B :=
    (le_mul_of_one_le_left (by positivity) hq).trans hqB'
  have hD := subcube_subset_cube (x := (0 : Fin d → ℤ)) (k := L) (k' := L - 2)
    (by omega) hs.2.2 (by simpa using i.2.1)
  let A (ω : ℤ → ShellField d) := matrixOperatorNorm (blockFresh M hs i ω)
  have hψ : psi2Norm A M.P.toMeasure ≤
      ENNReal.ofReal ((d : ℝ) ^ 2 * (Real.sqrt (48 * g) * (K * Real.sqrt γ))) :=
    Fresh.psi2Norm_freshMatrix_le_of_shells M hM (latticePt n 0) m g _ hD
      (by positivity) fun k hk ↦
        (hRatio γ hγ hsmall M hM m g hgB k hk).2 _ _ hD.1 hD.2.1 hD.2.2
  have hAm : AEStronglyMeasurable A M.P.toMeasure := by
    have hm := ShellField.continuous_matrixOperatorNorm.measurable.comp
      (measurable_blockFresh M hs i)
    exact (NullMeasurable.aemeasurable (hm.mono
      (Root.completion_le_completedSigma M (iSup₂_le fun k _ ↦
        (measurable_pi_apply k).comap_le)) le_rfl)).aestronglyMeasurable
  have hmain := (eLpNorm'_le_psi2Norm (X := A) (μ := M.P.toMeasure) hq).trans
    (mul_le_mul_right hψ _)
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hq)).ne'
  have hnorm := eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hAm
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hq)] at hnorm
  rw [← hnorm] at hmain
  change eLpNorm ((fun _ : ℤ → ShellField d ↦ (1 : ℝ)) + A) _ _ ≤ _
  refine (eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hq)).trans ?_
  rw [eLpNorm_const (1 : ℝ) hp0 (IsProbabilityMeasure.ne_zero _), show (‖(1 : ℝ)‖ₑ : ℝ≥0∞) = 1 by simp]
  simp only [measure_univ, ENNReal.one_rpow, mul_one]
  refine (add_le_add_right hmain _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : (2 * Real.sqrt q) * ((d : ℝ) ^ 2 * (Real.sqrt (48 * g) * (K * Real.sqrt γ))) =
      (2 * (d : ℝ) ^ 2 * K) * Real.sqrt (48 * (q * (γ * (g : ℝ)))) := by
    rw [show 48 * (q * (γ * (g : ℝ))) = q * ((48 * (g : ℝ)) * γ) by ring,
      Real.sqrt_mul (by linarith : 0 ≤ q), Real.sqrt_mul (by positivity : 0 ≤ 48 * (g : ℝ))]
    ring
  rw [he]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hqB' (show (0 : ℝ) ≤ 48 by norm_num)))
    (show 0 ≤ 2 * (d : ℝ) ^ 2 * K by positivity)) 1

end AnomalousScaling.TwoLevel
