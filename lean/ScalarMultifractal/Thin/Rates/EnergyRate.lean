module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import IntermittentField.Exponents.Dimension.Cells
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Frozen.block_fractional_moment

/-! # The upper bound of the energy averages with explicit thresholds (Theorem 3.14, Step 1)

Source: `sections/09-thin.tex`, proof of Theorem 3.14, Step 1. For `q ∈ (0, 1)`, `η > 0`, small `γ` and
`h = k γ log 3 ≥ H₀` the mean of the average of `(τ(P)/|P|)^q` over the cells of depth `k` in `□_{-n₀}`, `n₀ ∈ {1, 2}`, is
at most `exp (-(2q(1-q)/(d+2) - η) h)`. The thresholds depend only on the data, `q` and `η`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Thin.Rates

variable {d : ℕ}

private theorem closure_subset (d : ℕ) {n₀ : ℤ} (hn : 1 ≤ n₀) :
    closure (cube (latticePt (-n₀) (0 : Fin d → ℤ)) (-n₀)) ⊆ cube (0 : Vec d) 0 := by
  have h0 : latticePt (-n₀) (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
  rw [h0, Dimension.closure_cube_eq, Dimension.cube_eq_ball]
  refine Metric.closedBall_subset_ball ?_
  have : (3 : ℝ) ^ (-n₀) < 3 ^ (0 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
  linarith only [this]

/-- The number `K = ⌊k/M_b⌋` of blocks: `Λ K ≥ h/(1 + ε) - Λ`. -/
private theorem blocks_ge {Λ γ ε : ℝ} {b k : ℕ} (hΛ : 1 ≤ Λ) (hγ : 0 < γ) (hε : 0 < ε)
    (hγb : γ * Real.log 3 * (b + 2) ≤ ε) :
    k * γ * Real.log 3 / (1 + ε) - Λ ≤ Λ * ((k / (⌊Λ / (γ * Real.log 3)⌋₊ + b + 2) : ℕ) : ℝ) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set Mb := ⌊Λ / (γ * Real.log 3)⌋₊ + b + 2 with hMb
  set K := k / Mb with hK
  have hg : 0 < γ * Real.log 3 := by positivity
  have h1 : γ * Real.log 3 * Mb ≤ Λ * (1 + ε) := by
    have h2 : (⌊Λ / (γ * Real.log 3)⌋₊ : ℝ) ≤ Λ / (γ * Real.log 3) := Nat.floor_le (by positivity)
    rw [le_div_iff₀ hg] at h2
    have h3 : ε ≤ Λ * ε := le_mul_of_one_le_left hε.le hΛ
    rw [hMb]
    push_cast
    linarith only [h2, h3, hγb]
  have h2 : (k : ℝ) ≤ (K + 1) * Mb := by
    have : k < Mb * (k / Mb + 1) := Nat.lt_mul_div_succ k (by omega)
    have h3 : (k : ℝ) < Mb * (K + 1) := by exact_mod_cast this
    linarith only [h3]
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  calc k * γ * Real.log 3 = γ * Real.log 3 * k := by ring
    _ ≤ γ * Real.log 3 * ((K + 1) * Mb) := mul_le_mul_of_nonneg_left h2 hg.le
    _ = (K + 1) * (γ * Real.log 3 * Mb) := by ring
    _ ≤ (K + 1) * (Λ * (1 + ε)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- The arithmetic of the exponents. -/
private theorem bound_le {A a q Λ ε h K η : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (haq : a ≤ 2 * (1 - q)) (hΛ : 1 ≤ Λ)
    (hε : 0 < ε) (hε1 : ε < 1 / 4) (hK0 : 0 ≤ K) (hη : 2 * ε * a ≤ η / 2) (hh : 0 ≤ h) (hK : h / (1 + ε) - Λ ≤ Λ * K)
    (hAh : A * 18 * Real.exp (3 * Λ * a) ≤ Real.exp (η / 2 * h)) :
    A * (2 * Real.exp (-((1 - ε / 5) * (Λ * a) * (K - 2))) + 16 * Real.exp (-(2 * (1 - q) * Λ * K))) ≤
      Real.exp (-((a - η) * h)) := by
  have h1 : (1 - 2 * ε) * h ≤ (1 - ε / 5) * (h / (1 + ε)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h2 : (1 - 2 * ε) * (1 + ε) ≤ 1 - ε / 5 := by nlinarith only [hε]
    have h3 := mul_le_mul_of_nonneg_right h2 hh
    linarith only [h3]
  have hεa : 0 ≤ ε * a := by positivity
  have h4 : (a - η / 2) * h - 3 * Λ * a ≤ (1 - ε / 5) * (Λ * a) * (K - 2) := by
    have h5 := mul_le_mul_of_nonneg_left hK (show 0 ≤ (1 - ε / 5) * a by
      have : 0 ≤ 1 - ε / 5 := by linarith only [hε1]
      positivity)
    have h6 := mul_le_mul_of_nonneg_left h1 ha
    have h7 := mul_le_mul_of_nonneg_right hη hh
    have h8 : 0 ≤ ε * (Λ * a) := by positivity
    linarith only [h5, h6, h7, h8]
  have h9 : (a - η / 2) * h - 3 * Λ * a ≤ 2 * (1 - q) * Λ * K := by
    have h10 := mul_le_mul_of_nonneg_right haq (show 0 ≤ Λ * K by positivity)
    have h11 := mul_le_mul_of_nonneg_left hK ha
    have h12 : (1 - 2 * ε) * h ≤ h / (1 + ε) := by
      refine h1.trans (mul_le_of_le_one_left (by positivity) (by linarith only [hε]))
    have h13 := mul_le_mul_of_nonneg_left h12 ha
    have h14 := mul_le_mul_of_nonneg_right hη hh
    have h15 : 0 ≤ Λ * a := by positivity
    linarith only [h10, h11, h13, h14, h15]
  have h16 := Real.exp_le_exp.2 (neg_le_neg h4)
  have h17 := Real.exp_le_exp.2 (neg_le_neg h9)
  calc _ ≤ A * (2 * Real.exp (-((a - η / 2) * h - 3 * Λ * a)) + 16 * Real.exp (-((a - η / 2) * h - 3 * Λ * a))) := by
        gcongr
    _ = A * 18 * Real.exp (3 * Λ * a) * Real.exp (-((a - η / 2) * h)) := by
        rw [show -((a - η / 2) * h - 3 * Λ * a) = 3 * Λ * a + -((a - η / 2) * h) by ring, Real.exp_add]
        ring
    _ ≤ Real.exp (η / 2 * h) * Real.exp (-((a - η / 2) * h)) := by gcongr
    _ = _ := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- **The energy averages in the mean.** -/
theorem exists_energy_mean_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) {q η : ℝ} (hq : 0 < q)
    (hq1 : q < 1) (hη : 0 < η) :
    ∃ γ₀ H₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ n₀ : ℤ, 1 ≤ n₀ → n₀ ≤ 2 → ∀ k : ℕ, H₀ ≤ k * γ * Real.log 3 →
      ∫⁻ ω, cellDensityAvg (energyCellMass none (μ ω)) q hq 0 (-n₀) (-(n₀ + k)) (by omega) ∂M.P.toMeasure ≤
        ENNReal.ofReal (Real.exp (-((2 * q * (1 - q) / ((d : ℝ) + 2) - η) * (k * γ * Real.log 3)))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨kstar, -, H⟩ := block_fractional_moment d hd
  obtain ⟨Ccmp, -, H⟩ := H cstar hc
  obtain ⟨C, hC, H⟩ := H (5 / 6) (by norm_num)
  set a : ℝ := 2 * q * (1 - q) / ((d : ℝ) + 2) with ha
  have h1q : 0 < 1 - q := by linarith
  have ha0 : 0 < a := by positivity
  have haq : a ≤ 2 * (1 - q) := by
    rw [ha, div_le_iff₀ (by positivity)]
    have h1 : 0 ≤ (1 - q) * (1 - q) := by positivity
    have h2 : 0 ≤ (1 - q) * (d : ℝ) := by positivity
    linarith only [h1, h2, h1q]
  set ε : ℝ := min (1 / 5) (η / (4 * a)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hεη : 2 * ε * a ≤ η / 2 := by
    have : ε ≤ η / (4 * a) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  obtain ⟨Λ, hΛ, -, b, -, -, -, γ₁, hγ₁, -, H⟩ := H q hq hq1 ε hε0 hε1
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set A : ℝ := (C * 9 ^ d) ^ q with hA
  have hA0 : 0 < A := by positivity
  refine ⟨min γ₁ (ε / (Real.log 3 * (b + 2))), max (22 * Λ) (2 / η * Real.log (A * 18 * Real.exp (3 * Λ * a))),
    by positivity, ?_⟩
  intro γ hγ hle M hM hR μ hμ n₀ hn1 hn2 k hk
  have hγb : γ * Real.log 3 * (b + 2) ≤ ε := by
    have := hle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith only [this]
  obtain ⟨-, H⟩ := H γ hγ (hle.trans (min_le_left _ _)) M hM hR n₀ 0 (closure_subset d hn1)
  obtain ⟨-, H1, H2⟩ := H μ hμ
  set Mb := ⌊Λ / (γ * Real.log 3)⌋₊ + b + 2 with hMb
  set K := k / Mb with hKdef
  set h : ℝ := k * γ * Real.log 3 with hh
  have hh0 : 0 ≤ h := by positivity
  have hK := blocks_ge (k := k) hΛ hγ hε0 hγb
  rw [← hMb, ← hKdef, ← hh] at hK
  have hK10 : 10 ≤ K := by
    have h1 : 11 * Λ ≤ h / (1 + ε) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 := (le_max_left _ _).trans hk
      have h3 : Λ * ε ≤ Λ * (1 / 4) := by gcongr
      linarith only [h2, h3, hΛ]
    have h2 : Λ * 10 ≤ Λ * K := by linarith only [h1, hK]
    exact_mod_cast le_of_mul_le_mul_left h2 (by linarith only [hΛ])
  refine (H2 (K * Mb) k (Nat.div_mul_le_self k Mb)).trans ((H1 K hK10).trans (ENNReal.ofReal_le_ofReal ?_))
  have hvol : C / (volume (cube (latticePt (-n₀) (0 : Fin d → ℤ)) (-n₀))).toReal ≤ C * 9 ^ d := by
    rw [Cells.volume_cube_eq_ofReal, ENNReal.toReal_ofReal (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    rw [show (9 : ℝ) ^ d = 3 ^ ((d : ℝ) * 2) by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]; norm_num]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h1 : (n₀ : ℝ) ≤ 2 := by exact_mod_cast hn2
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) d)
    push_cast
    linarith only [h2]
  have e : 2 * Λ / ((d : ℝ) + 2) * q * (1 - q) = Λ * a := by rw [ha]; ring
  rw [e]
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hvol hq.le) (by positivity)).trans ?_
  refine bound_le hA0.le ha0.le haq hΛ hε0 hε1 (Nat.cast_nonneg _) hεη hh0 hK ?_
  rw [← Real.log_le_iff_le_exp (by positivity)]
  have h1 := (le_max_right _ _).trans hk
  rw [div_mul_eq_mul_div, div_le_iff₀ hη] at h1
  linarith only [h1]

end ScalarMultifractal.Thin.Rates
