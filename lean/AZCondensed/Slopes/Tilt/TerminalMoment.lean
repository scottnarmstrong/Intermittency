module

public import AZCondensed.Slopes.Tilt.Envelope
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.threeScaleLadder
import AZCondensed.Fresh.Real.Binomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! # The p-moment of the terminal pair. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.Slopes

noncomputable section

/-- The order-p moment of `1 + |f|` is bounded using the integer moments
of the perturbation through the ceiling of `3*p`. -/
theorem tilt_inflation_moment (K : ℝ) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 < B ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ), 2 ≤ p → ∀ f : Ω → ℝ, AEMeasurable f μ →
    (∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      (∫⁻ ω, (ENNReal.ofReal |f ω|) ^ q ∂μ) ^ (1 / q) ≤ ENNReal.ofReal (K * Real.sqrt q / p)) →
    (∫⁻ ω, ENNReal.ofReal ((1 + |f ω|) ^ p) ∂μ) ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB, H⟩ := Fresh.RealMoment.exists_integral_one_add_abs_rpow_le K
  refine ⟨B, hB, ?_⟩
  intro Ω _ μ _ p hp f hf hmom
  obtain ⟨hI, hbound⟩ := H μ p hp f fun q hq hqp ↦ by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hq' : 0 < (q : ℝ) := by linarith
    have hceil := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 3 * p)).le
    have hqmax : (q : ℝ) ≤ 4 * p :=
      (Nat.cast_le.2 hqp).trans (hceil.trans (by linarith))
    let g := fun ω ↦ |f ω| ^ q
    have hf' : AEMeasurable (fun ω ↦ |f ω|) μ := by
      simpa only [Real.norm_eq_abs] using hf.norm
    have hg : AEMeasurable g μ := hf'.pow_const q
    have hg₀ (ω) : 0 ≤ g ω := pow_nonneg (abs_nonneg _) _
    have hb (ω) : ENNReal.ofReal (g ω) = (ENNReal.ofReal |f ω|) ^ (q : ℝ) := by
      simpa only [g, Real.rpow_natCast] using
        (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f ω)) hq'.le).symm
    have hn : (∫⁻ ω, ENNReal.ofReal (g ω) ∂μ) ^ (1 / (q : ℝ)) ≤
        ENNReal.ofReal (K * Real.sqrt q / p) := by simpa only [hb] using hmom q hq1 hqmax
    have hfin : (∫⁻ ω, ENNReal.ofReal (g ω) ∂μ) < ⊤ := by
      rw [one_div, ENNReal.rpow_inv_le_iff hq'] at hn
      exact hn.trans_lt (ENNReal.rpow_lt_top_of_nonneg hq'.le ENNReal.ofReal_ne_top)
    refine ⟨⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg₀)).2 hfin⟩, ?_⟩
    change (∫ ω, g ω ∂μ) ^ (1 / (q : ℝ)) ≤ _
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg₀) hg.aestronglyMeasurable,
      ENNReal.toReal_rpow]
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ K * Real.sqrt q / p by positivity)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  have hnonneg : ∀ ω, 0 ≤ (1 + |f ω|) ^ (3 * p) := fun _ ↦ by positivity
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((1 + |f ω|) ^ (3 * p)) ∂μ :=
      lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
        (le_add_of_nonneg_right (abs_nonneg _)) (by linarith))
    _ = ENNReal.ofReal (∫ ω, (1 + |f ω|) ^ (3 * p) ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hnonneg)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbound

/-- Proposition 8.3 (last pair). The normalized terminal-pair p-moment is controlled by the fine
observation moment. -/
theorem terminal_pair_moment_of_inputs {d : ℕ} (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : ABKModel d) (n : ℤ) (e' : Vec d), vecNorm e' = 1 →
    ∀ (obs : Observation d n) (p γ : ℝ), 2 ≤ p → 0 < γ →
    ∀ (g₀ : ℤ) (J k : ℕ), 64 ≤ J → 3 * J ≤ k →
    let h := blockLength γ
    let m := ladderScale g₀ h k
    let L' := m - ((J : ℤ) + 1) * h
    let S := fun j ↦ observationMoment M n e' obs p j 0
    maximalHistory S n g₀ h (k - 1) →
    ∀ U : ℤ, (∃ i : ℕ, (threeScaleLadder n g₀ h J k)[i]? = some U ∧
      (threeScaleLadder n g₀ h J k)[i + 1]? = some (n + 2)) →
    ∀ zi ∈ cellIndex d n (U - 2),
    let z : Vec d := (3 : ℝ) ^ n • fun j ↦ (zi j : ℝ)
    let η := observationVector M n e' obs z (n + 2) z
    let ρ := pairObservationRemainder M n e' obs 0 z U (n + 2) z
    let X := fun ω ↦ vecNorm (η ω - e') + vecNorm (ρ ω) / (p * Real.sqrt γ)
    let μ := M.P.toMeasure
    AEMeasurable X μ →
    (∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ q ∂μ) ^ (1 / q) ≤ ENNReal.ofReal (K * Real.sqrt q / p)) →
    (∫⁻ ω, ENNReal.ofReal ((vecNorm (η ω) + vecNorm (ρ ω) / (p * Real.sqrt γ)) ^ p) ∂μ) ≤
      ENNReal.ofReal C * S L' := by
  obtain ⟨B, hB, H⟩ := tilt_inflation_moment K hK
  refine ⟨4 * B, by positivity, ?_⟩
  intro M n e' he' obs p γ hp hγ g₀ J k hJ hk h m L' S hhist U _hU zi _hzi z η ρ X μ hX HX
  have hs : 0 ≤ p * Real.sqrt γ := by positivity
  have hnn (ω) : 0 ≤ X ω := add_nonneg (vecNorm_nonneg _) (div_nonneg (vecNorm_nonneg _) hs)
  have he (ω) : vecNorm (η ω) ≤ vecNorm (η ω - e') + 1 := by
    rw [← he']
    calc
      _ = vecNorm (η ω - e' + e') := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le (WithLp.toLp 2 (η ω - e') : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 e')
  have hb := H μ p hp X hX (fun q hq hqp ↦ by
    simpa only [abs_of_nonneg (hnn _)] using HX q hq hqp)
  have hJL : J + 1 ≤ k := by omega
  let i := k - (J + 1)
  have hL : L' = ladderScale g₀ h i := by
    simp only [L', m, ladderScale, i, Nat.cast_sub hJL, Nat.cast_add, Nat.cast_one]
    ring
  have hS : (1 / 4 : ℝ≥0∞) ≤ S L' := by
    rw [hL]
    have hle := (le_max_left _ _).trans (hhist.2 i i le_rfl (by dsimp only [i]; omega)).1
    calc
      _ = (1 / 2 : ℝ≥0∞) / 2 := by
        simp only [div_eq_mul_inv, one_mul]
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num)),
          show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
      _ ≤ _ := (ENNReal.div_le_iff' (by norm_num) (by norm_num)).2 (hhist.1.trans hle)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((1 + |X ω|) ^ p) ∂μ := by
      apply lintegral_mono
      intro ω
      change ENNReal.ofReal ((vecNorm (η ω) + vecNorm (ρ ω) / (p * Real.sqrt γ)) ^ p) ≤
        ENNReal.ofReal ((1 + |X ω|) ^ p)
      rw [abs_of_nonneg (hnn ω)]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
        (add_nonneg (vecNorm_nonneg _) (div_nonneg (vecNorm_nonneg _) hs)) ?_ (by linarith))
      change _ ≤ 1 + (vecNorm (η ω - e') + vecNorm (ρ ω) / (p * Real.sqrt γ))
      linarith only [he ω]
    _ ≤ ENNReal.ofReal B := hb
    _ = ENNReal.ofReal (4 * B) * (1 / 4 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
      calc
        _ = ENNReal.ofReal B * (4 * (1 / 4 : ℝ≥0∞)) := by
          rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
        _ = _ := by rw [← mul_assoc, mul_comm (ENNReal.ofReal B) (4 : ℝ≥0∞)]
    _ ≤ _ := by gcongr

end

end AZCondensed.Slopes
