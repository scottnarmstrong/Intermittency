module

public import AnomalousScaling.Frozen.Defs.tau
public import Mathlib.Data.Int.Interval
import AnomalousScaling.Step.Tau.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Comparing the shell variance with the clock

Both the nominal shell variance and the logarithmic clock lie between
their common first-order term and that term times
`exp (2 * log 3 * γ * g)`. The diffusivity approximation then gives the
error at 06-fresh.tex:193–196.
-/

public section

namespace AnomalousScaling.Fresh

private theorem abs_sq_sub_one_le {u r : ℝ} (hu : 0 ≤ u) (hr : r ≤ 1) (h : |u - 1| ≤ r) :
    |u ^ 2 - 1| ≤ 3 * r := by
  have hu3 : u + 1 ≤ 3 := by linarith only [(abs_le.1 h).2, hr]
  rw [show u ^ 2 - 1 = (u - 1) * (u + 1) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ u + 1)]
  exact (mul_le_mul h hu3 (by positivity) ((abs_nonneg _).trans h)).trans_eq (mul_comm _ _)

/-- The scalar error in (e.fr.shellcov) after summing and inserting the clock.
The relative error `r` is the one in (e.intro.sigma). -/
theorem abs_shellVariance_sub_tau_le {ν γ cstar σ r : ℝ} (hγ : 0 < γ) (hcstar : 0 < cstar)
    (hσ : 0 < σ) (hr : r ≤ 1) (L : ℤ) (g : ℕ) (hg : γ * g ≤ 1 / 4)
    (hσapprox : |σ - Real.sqrt (ν ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (L : ℝ)))| ≤
      r * σ) :
    |cstar * Real.log 3 / σ ^ 2 * (∑ k ∈ Finset.Ioc L (L + (g : ℤ)),
        (3 : ℝ) ^ (2 * γ * (k : ℝ))) - tau ν γ cstar L g| ≤
      20 * (γ * g) * (r + γ * g) := by
  let S := Finset.Ioc L (L + (g : ℤ))
  let ρ := molecularRatio ν γ cstar L
  let N := ν ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (L : ℝ))
  have hN : 0 < N := by dsimp [N]; positivity
  have hρ : 0 ≤ ρ := by dsimp [ρ, molecularRatio]; positivity
  have hden : 0 < 1 + ρ := by positivity
  let w := Real.log 3 * γ / (1 + ρ)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  let t := 2 * Real.log 3 * (γ * g)
  have hlog0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog : Real.log 3 ≤ 3 / 2 := by linarith only [Real.log_three_lt_d9]
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    nlinarith only [mul_le_mul hlog hg (by positivity : 0 ≤ γ * (g : ℝ))
      (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have he1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have he2 := Real.abs_exp_sub_one_le (abs_of_nonneg ht ▸ ht1)
  rw [abs_of_nonneg (sub_nonneg.mpr he1), abs_of_nonneg ht] at he2
  have he3 : Real.exp t ≤ 3 := by linarith only [he2, ht1]
  let V := w * ∑ k ∈ S, (3 : ℝ) ^ (2 * γ * ((k : ℝ) - L))
  have hcard : S.card = g := by
    dsimp [S]
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast]
  have hpow (k : ℤ) (hk : k ∈ S) :
      1 ≤ (3 : ℝ) ^ (2 * γ * ((k : ℝ) - L)) ∧
        (3 : ℝ) ^ (2 * γ * ((k : ℝ) - L)) ≤ Real.exp t := by
    have hk₁ : (L : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ioc.1 hk).1.le
    have hk₂ : (k : ℝ) ≤ (L : ℝ) + g := by exact_mod_cast (Finset.mem_Ioc.1 hk).2
    have hk₃ : (k : ℝ) - L ≤ g := by linarith only [hk₂]
    refine ⟨Real.one_le_rpow (by norm_num) (mul_nonneg (by positivity) (sub_nonneg.mpr hk₁)), ?_⟩
    rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
    dsimp [t]
    nlinarith only [mul_le_mul_of_nonneg_left hk₃ (show 0 ≤ 2 * γ * Real.log 3 by positivity)]
  have hlo : w * g ≤ V := by
    apply mul_le_mul_of_nonneg_left _ hw
    simpa [hcard] using Finset.sum_le_sum (s := S) (f := fun _ ↦ (1 : ℝ)) fun k hk ↦ (hpow k hk).1
  have hhi : V ≤ w * g * Real.exp t := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hw
    simpa only [Finset.sum_const, nsmul_eq_mul, hcard] using
      Finset.sum_le_sum (s := S) (g := fun _ ↦ Real.exp t) fun k hk ↦ (hpow k hk).2
  have hτlo : w * g ≤ tau ν γ cstar L g := by
    simpa only [w, ρ, div_mul_eq_mul_div] using
      (Tau.tau_bounds (ν := ν) (ϱ := molecularRatio ν γ cstar) (τ := tau ν γ cstar)
        hcstar hγ (fun _ ↦ rfl) (fun _ _ ↦ rfl) L g).1
  have hexp : (3 : ℝ) ^ (2 * γ * (g : ℝ)) = Real.exp t := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    dsimp [t]
    ring
  have hn : Real.exp t - 1 ≤ Real.exp t * t := by
    have h := Real.add_one_le_exp (-t)
    rw [Real.exp_neg] at h
    have h' := (le_div_iff₀ (Real.exp_pos t)).1 (show 1 - t ≤ 1 / Real.exp t by
      simpa only [one_div, sub_eq_add_neg, add_comm] using h)
    linarith only [h']
  have hτhi : tau ν γ cstar L g ≤ w * g * Real.exp t := by
    have h := Real.log_le_sub_one_of_pos (div_pos (show 0 < ρ + Real.exp t by positivity) hden)
    rw [show ((ρ + Real.exp t) / (1 + ρ) - 1) = (Real.exp t - 1) / (1 + ρ) by field_simp; ring] at h
    unfold tau
    rw [hexp]
    change 1 / 2 * Real.log ((ρ + Real.exp t) / (1 + ρ)) ≤ _
    have h' := div_le_div_of_nonneg_right hn hden.le
    dsimp [t, w] at h' ⊢
    linarith only [h, h', show Real.exp t * (2 * Real.log 3 * (γ * (g : ℝ))) / (1 + ρ) =
      2 * (Real.log 3 * γ / (1 + ρ) * (g : ℝ) * Real.exp t) by ring]
  have hwg : w * g ≤ (3 / 2) * (γ * g) := by
    have hwd : w ≤ Real.log 3 * γ := by
      dsimp [w]
      exact div_le_self (by positivity) (by linarith only [hρ])
    have h := mul_le_mul_of_nonneg_right hwd (Nat.cast_nonneg g)
    have h' := mul_le_mul_of_nonneg_right hlog (show 0 ≤ γ * (g : ℝ) by positivity)
    linarith only [h, h']
  have hV0 : 0 ≤ V := (mul_nonneg hw (Nat.cast_nonneg g)).trans hlo
  have hV : V ≤ (9 / 2) * (γ * g) :=
    hhi.trans ((mul_le_mul hwg he3 (Real.exp_nonneg _) (by positivity)).trans_eq (by ring))
  have herror : |V - tau ν γ cstar L g| ≤ 9 * (γ * g) ^ 2 := by
    have hgap := mul_le_mul hwg he2 (sub_nonneg.mpr he1) (by positivity)
    have htt : t ≤ 3 * (γ * g) := by
      dsimp [t]
      nlinarith only [mul_le_mul_of_nonneg_right hlog (show 0 ≤ γ * (g : ℝ) by positivity)]
    rw [abs_le]
    constructor <;> nlinarith only [hlo, hhi, hτlo, hτhi, hgap,
      mul_le_mul_of_nonneg_left htt (show 0 ≤ 3 * (γ * (g : ℝ)) by positivity)]
  have hwN : w = cstar * Real.log 3 * (3 : ℝ) ^ (2 * γ * (L : ℝ)) / N := by
    dsimp [w, ρ, N, molecularRatio]
    field_simp
    ring
  have hVeq : V * (N / σ ^ 2) = cstar * Real.log 3 / σ ^ 2 *
      ∑ k ∈ S, (3 : ℝ) ^ (2 * γ * (k : ℝ)) := by
    dsimp [V]
    rw [hwN, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow' : (3 : ℝ) ^ (2 * γ * (k : ℝ)) =
        (3 : ℝ) ^ (2 * γ * (L : ℝ)) * (3 : ℝ) ^ (2 * γ * ((k : ℝ) - L)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1
      ring
    rw [hpow']
    field_simp
  have happ : |Real.sqrt N / σ - 1| ≤ r := by
    rw [show Real.sqrt N / σ - 1 = (Real.sqrt N - σ) / σ by
      rw [sub_div, div_self hσ.ne'], abs_div, abs_of_pos hσ, div_le_iff₀ hσ, abs_sub_comm]
    exact hσapprox
  have hNσ := abs_sq_sub_one_le (div_nonneg (Real.sqrt_nonneg _) hσ.le) hr happ
  rw [div_pow, Real.sq_sqrt hN.le] at hNσ
  have hr0 : 0 ≤ r := (abs_nonneg _).trans happ
  change |cstar * Real.log 3 / σ ^ 2 * (∑ k ∈ S, _) - _| ≤ _
  rw [← hVeq, show V * (N / σ ^ 2) - tau ν γ cstar L g =
    V * (N / σ ^ 2 - 1) + (V - tau ν γ cstar L g) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg hV0]
  have hmul := mul_le_mul hV hNσ (abs_nonneg _) (by positivity : 0 ≤ 9 / 2 * (γ * (g : ℝ)))
  nlinarith only [hmul, herror, mul_nonneg (show 0 ≤ γ * (g : ℝ) by positivity) hr0,
    sq_nonneg (γ * (g : ℝ))]

end AnomalousScaling.Fresh
