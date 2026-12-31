module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Zero.Dissipation.Algebra
import Mathlib.Analysis.MeanInequalitiesPow
import ScalarMultifractal.Forced.Spectrum.Good

/-!
# Rates of the cell averages (proof of Proposition 13.6)

Source: `sections/14-forced.tex:191-197, 209-211`. Elementary: bounds of cell masses `R` by
oscillations `o` and of mean gradients `G` by cell masses, with factors `3^{±εN}`, turn the rates of
the moments of `o` and `G` into rates of the moments of `R`.
-/

public section

open Filter Topology
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.Forced

variable {d : ℕ} {S : ℕ → Set (Fin d → ℤ)}

private theorem three_rpow_mul (x y : ℝ) (N : ℕ) : (3 : ℝ) ^ (x * N) * (3 : ℝ) ^ (y * N) =
    (3 : ℝ) ^ ((x + y) * N) := by
  rw [← Real.rpow_add (by norm_num), add_mul]

private theorem rpow_add_le {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 1 ≤ q) :
    (x + y) ^ q ≤ 2 ^ (q - 1) * (x ^ q + y ^ q) := by
  lift x to NNReal using hx
  lift y to NNReal using hy
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow x y hq

/-- **Upper rate**: `R ≤ 3^{(ε-γ)N} (o² + 3^{-bN})`, and the moments of `o` of order `2q` have the
upper rate `a ≥ 0`. -/
theorem upper_rate_of_bound (hS : ∀ N, (S N).Finite) {R o : ℕ → (Fin d → ℤ) → ℝ}
    (hR0 : ∀ N z, 0 ≤ R N z)
    (ho0 : ∀ N z, 0 ≤ o N z) {γ b a q : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hR : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ z ∈ S N,
      R N z ≤ (3 : ℝ) ^ ((ε - γ) * N) * (o N z ^ 2 + (3 : ℝ) ^ (-(b * N))))
    (ho : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, cellAvg (S N) (fun z ↦ o N z ^ (2 * q)) ≤
      (3 : ℝ) ^ ((a + ε) * N)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, cellAvg (S N) (fun z ↦ R N z ^ q) ≤
      (3 : ℝ) ^ ((a - γ * q + ε) * N) := by
  intro ε hε
  have hq0 : 0 < q := by linarith only [hq]
  set η : ℝ := ε / (2 * (q + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηq : η * (q + 1) = ε / 2 := by rw [hη]; field_simp
  filter_upwards [hR η hη0, ho η hη0, eventually_mul_pow_le_rpow (2 ^ (q - 1) * 2) 0 (half_pos hε)]
    with N h1 h2 h3
  rw [pow_zero, mul_one] at h3
  have hy : ((3 : ℝ) ^ (-(b * N))) ^ q ≤ (3 : ℝ) ^ ((a + η) * N) := by
    rw [← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h4 : 0 ≤ b * N * q := by positivity
    have h5 : 0 ≤ (a + η) * N := by positivity
    linarith only [h4, h5]
  set A : ℝ := ((3 : ℝ) ^ ((η - γ) * N)) ^ q * 2 ^ (q - 1) with hA
  have hA0 : 0 ≤ A := by positivity
  have hcell (z : S N) : R N z ^ q ≤ A * o N z ^ (2 * q) + 0 * 0 + A * (3 : ℝ) ^ ((a + η) * N) := by
    have ho2 : (o N z ^ 2) ^ q = o N z ^ (2 * q) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (ho0 N z)]
      norm_num
    calc R N z ^ q ≤ ((3 : ℝ) ^ ((η - γ) * N) * (o N z ^ 2 + (3 : ℝ) ^ (-(b * N)))) ^ q :=
          Real.rpow_le_rpow (hR0 N z) (h1 z z.2) hq0.le
      _ = ((3 : ℝ) ^ ((η - γ) * N)) ^ q * (o N z ^ 2 + (3 : ℝ) ^ (-(b * N))) ^ q :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ ((3 : ℝ) ^ ((η - γ) * N)) ^ q *
        (2 ^ (q - 1) * ((o N z ^ 2) ^ q + ((3 : ℝ) ^ (-(b * N))) ^ q)) :=
          mul_le_mul_of_nonneg_left (rpow_add_le (by positivity) (by positivity) hq)
            (by positivity)
      _ ≤ ((3 : ℝ) ^ ((η - γ) * N)) ^ q *
        (2 ^ (q - 1) * (o N z ^ (2 * q) + (3 : ℝ) ^ ((a + η) * N))) := by
          rw [ho2]
          gcongr
      _ = _ := by rw [hA]; ring
  calc _ ≤ A * cellAvg (S N) (fun z ↦ o N z ^ (2 * q)) + 0 * cellAvg (S N) (fun _ ↦ (0 : ℝ)) +
        A * (3 : ℝ) ^ ((a + η) * N) := zdiss_cellAvg_le (hS N) hcell (by positivity)
    _ ≤ A * (3 : ℝ) ^ ((a + η) * N) + 0 + A * (3 : ℝ) ^ ((a + η) * N) := by
        rw [zero_mul]
        gcongr
    _ = 2 ^ (q - 1) * 2 * (3 : ℝ) ^ ((a - γ * q + ε / 2) * N) := by
        have e : ((3 : ℝ) ^ ((η - γ) * N)) ^ q * (3 : ℝ) ^ ((a + η) * N) =
          (3 : ℝ) ^ ((a - γ * q + ε / 2) * N) := by
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), ← hηq]
          exact congrArg _ (by ring)
        rw [← e, hA]
        ring
    _ ≤ (3 : ℝ) ^ (ε / 2 * N) * (3 : ℝ) ^ ((a - γ * q + ε / 2) * N) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by
        rw [three_rpow_mul]
        exact congrArg _ (by ring)

/-- **Lower rate**: `3^{-γN} G ≤ 3^{εN} (R + 3^{-(2-γ)N})`, and the moments of `G` of order `q` have
the lower rate `a ≥ 0`. -/
theorem lower_rate_of_bound (hS : ∀ N, (S N).Finite) {R G : ℕ → (Fin d → ℤ) → ℝ}
    (hR0 : ∀ N z, 0 ≤ R N z)
    (hG0 : ∀ N z, 0 ≤ G N z) {γ a q : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hγ : γ ≤ 1 / 2)
    (hR : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ z ∈ S N,
      (3 : ℝ) ^ (-(γ * N)) * G N z ≤ (3 : ℝ) ^ (ε * N) * (R N z + (3 : ℝ) ^ (-((2 - γ) * N))))
    (hG : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (3 : ℝ) ^ ((a - ε) * N) ≤
      cellAvg (S N) (fun z ↦ G N z ^ q)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (3 : ℝ) ^ ((a - γ * q - ε) * N) ≤ cellAvg (S N)
      (fun z ↦ R N z ^ q) := by
  intro ε hε
  have hq0 : 0 < q := by linarith only [hq]
  set η : ℝ := min ε 1 / (2 * (q + 1)) with hη
  have hm : 0 < min ε 1 := lt_min hε one_pos
  have hη0 : 0 < η := by positivity
  have hηq : η * (q + 1) = min ε 1 / 2 := by rw [hη]; field_simp
  have hδ : 0 < min ε 1 / 2 := half_pos hm
  filter_upwards [hR η hη0, hG η hη0, eventually_mul_pow_le_rpow (2 ^ (q - 1) * 2) 0 hδ]
    with N h1 h2 h3
  rw [pow_zero, mul_one] at h3
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set A : ℝ := ((3 : ℝ) ^ (η * N)) ^ q * 2 ^ (q - 1) with hA
  have hA0 : 0 < A := by positivity
  set y : ℝ := ((3 : ℝ) ^ (-((2 - γ) * N))) ^ q with hy
  set g : ℝ := ((3 : ℝ) ^ (-(γ * N))) ^ q with hg
  have hcell (z : S N) : g * G N z ^ q ≤ A * R N z ^ q + 0 * 0 + A * y := by
    calc g * G N z ^ q = ((3 : ℝ) ^ (-(γ * N)) * G N z) ^ q :=
           (Real.mul_rpow (by positivity) (hG0 N z)).symm
      _ ≤ ((3 : ℝ) ^ (η * N) * (R N z + (3 : ℝ) ^ (-((2 - γ) * N)))) ^ q :=
          Real.rpow_le_rpow (mul_nonneg (by positivity) (hG0 N z)) (h1 z z.2) hq0.le
      _ = ((3 : ℝ) ^ (η * N)) ^ q * (R N z + (3 : ℝ) ^ (-((2 - γ) * N))) ^ q :=
          Real.mul_rpow (by positivity) (add_nonneg (hR0 N z) (by positivity))
      _ ≤ ((3 : ℝ) ^ (η * N)) ^ q * (2 ^ (q - 1) * (R N z ^ q + y)) :=
          mul_le_mul_of_nonneg_left (rpow_add_le (hR0 N z) (by positivity) hq) (by positivity)
      _ = _ := by rw [hA]; ring
  have havg := zdiss_cellAvg_le (hS N) hcell (by positivity)
  rw [gndesc_cellAvg_const_mul (hS N), zero_mul, add_zero] at havg
  set T := cellAvg (S N) (fun z ↦ R N z ^ q)
  -- the main term and the error, divided by `A`
  set X : ℝ := (3 : ℝ) ^ ((a - γ * q - min ε 1) * N) with hX
  have hmain : 2 * X * A ≤ g * (3 : ℝ) ^ ((a - η) * N) := by
    have e : g * (3 : ℝ) ^ ((a - η) * N) = ((3 : ℝ) ^ (η * N)) ^ q *
      ((3 : ℝ) ^ (min ε 1 / 2 * N) * X) := by
      rw [hg, hX, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      refine congrArg _ ?_
      linear_combination -(N : ℝ) * hηq
    rw [e, hA]
    calc _ = ((3 : ℝ) ^ (η * N)) ^ q * (2 ^ (q - 1) * 2 * X) := by ring
      _ ≤ _ := by gcongr
  have herr : y ≤ X := by
    rw [hy, hX, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h4 : min ε 1 ≤ 1 := min_le_right _ _
    have h5 : 0 ≤ (a + 2 * (1 - γ) * q - min ε 1) * N := by
      refine mul_nonneg ?_ hN
      nlinarith only [h4, ha, hq, hγ, mul_nonneg (by linarith only [hγ] : 0 ≤ 1 / 2 - γ) hq0.le]
    linarith only [h5]
  have h6 : 2 * X ≤ T + y := by
    refine le_of_mul_le_mul_right ?_ hA0
    calc _ ≤ _ := hmain
      _ ≤ g * cellAvg (S N) (fun z ↦ G N z ^ q) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := havg
      _ = _ := by ring
  refine le_trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right ?_ hN))
    (by linarith only [h6, herr] : X ≤ T)
  linarith only [min_le_left ε 1]

/-- Upper and lower rates give the limit of the logarithms. -/
theorem tendsto_logb_of_rates {F : ℕ → ℝ} {b : ℝ}
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, F N ≤ (3 : ℝ) ^ ((b + ε) * N))
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (3 : ℝ) ^ ((b - ε) * N) ≤ F N) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.logb 3 (F N)) atTop (𝓝 b) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [hup (ε / 2) (half_pos hε), hlow (ε / 2) (half_pos hε), eventually_gt_atTop 0]
    with N h1 h2 hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hF : 0 < F N := lt_of_lt_of_le (by positivity) h2
  have h1' := (Real.logb_le_iff_le_rpow (by norm_num) hF).2 h1
  have h2' := (Real.le_logb_iff_rpow_le (by norm_num) hF).2 h2
  have e1 : (N : ℝ)⁻¹ * Real.logb 3 (F N) ≤ b + ε / 2 := by
    rw [inv_mul_le_iff₀ hN']
    linarith only [h1']
  have e2 : b - ε / 2 ≤ (N : ℝ)⁻¹ * Real.logb 3 (F N) := by
    rw [le_inv_mul_iff₀ hN']
    linarith only [h2']
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [e1, e2, hε]

end ScalarMultifractal.Forced
