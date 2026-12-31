module

public import IntermittentField.Exponents.Second.Pass2.Integrate
public import IntermittentField.Exponents.Second.Pass2.Arith

/-!
# Second order, Pass 2: the lower bound for `𝒟_q(N)` (08:260-262)

Integrating `extwo_avg_B` over the sphere and absorbing the error (`S ≥ (3/4)^{2q}`, `t = 4qN + L`) gives
`c (N+3)^{-12q} 3^{-γqN} 𝒮⁰_{2q}(N) ≤ 𝒟_q(N)` (`extwo_core_lower`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology IntermittentField.Dimension
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- Absorbing the error: `x S ≤ A D + b` with `b ≤ (x/2) S` and `S < ⊤` gives `(x/2A) S ≤ D`. -/
theorem extwo_absorb {S D : ℝ≥0∞} {x A b : ℝ} (hA : 0 < A) (hS : S < ⊤)
    (h : ENNReal.ofReal x * S ≤ ENNReal.ofReal A * D + ENNReal.ofReal b)
    (hb : ENNReal.ofReal b ≤ ENNReal.ofReal (x / 2) * S) (hx : 0 ≤ x) :
    ENNReal.ofReal (x / 2 / A) * S ≤ D := by
  have hy : ENNReal.ofReal (x / 2) * S ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS.ne
  have h2 : ENNReal.ofReal (x / 2) * S + ENNReal.ofReal (x / 2) * S ≤ ENNReal.ofReal A * D +
      ENNReal.ofReal (x / 2) * S := by
    refine le_trans (le_of_eq ?_) (h.trans (add_le_add_right hb _))
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 2; ring
  have h3 := (ENNReal.add_le_add_iff_right hy).1 h2
  have h4 : ENNReal.ofReal A * (ENNReal.ofReal (x / 2 / A) * S) = ENNReal.ofReal (x / 2) * S := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hA.le, mul_div_cancel₀ _ hA.ne']
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hA).ne' ENNReal.ofReal_ne_top, h4]
  exact h3

/-- **Lower bound.** `c (N+3)^{-12q} 3^{-γqN} 𝒮⁰_{2q}(N) ≤ 𝒟_q(N)`, given `𝒮⁰_{2q}(N) ∈ [(3/4)^{2q}, ⊤)`. -/
theorem extwo_core_lower (d : ℕ) [NeZero d]
    (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ q : ℝ, 1 ≤ q → ∃ c : ℝ, 0 < c ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ e' : Vec d, vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
        ENNReal.ofReal ((3 / 4 : ℝ) ^ (2 * q)) ≤ inviscidStructureFn M e' (2 * q) N hN ∧
          inviscidStructureFn M e' (2 * q) N hN < ⊤) →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
        ENNReal.ofReal (c * ((N : ℝ) + 3) ^ (-12 * q) * (3 : ℝ) ^ (-(γ * q * N))) *
          inviscidStructureFn M e' (2 * q) N hN ≤ dissipationMoment M μ q N hN := by
  obtain ⟨γa, Cf, X, ha, hCf, hX0, HB⟩ := extwo_avg_B d hd cstar hc
  obtain ⟨γi, hi, HIY⟩ := extwo_integ_Y d hd cstar hc
  obtain ⟨γj, hj, HIB⟩ := extwo_integ_B d hd cstar hc
  refine ⟨min (min γa γi) γj, lt_min (lt_min ha hi) hj, fun γ hγ hle q hq ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2⟩, hle3⟩ := hle
  have hq0 : 0 < q := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨dq, hdq⟩ : ∃ dq : ℝ, dq = (d : ℝ) ^ (-q) := ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, s0 = (3 / 4 : ℝ) ^ (2 * q) := ⟨_, rfl⟩
  have hdq0 : 0 < dq := hdq ▸ Real.rpow_pos_of_pos hd0 _
  have hs00 : 0 < s0 := hs0 ▸ Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℝ, 1 ≤ L ∧ Cf ^ (2 * q) * X ≤ (dq / 2 * s0) * Real.exp L := by
    have hp : 0 < dq / 2 * s0 := by positivity
    have hR : 0 ≤ Cf ^ (2 * q) * X / (dq / 2 * s0) := by positivity
    refine ⟨Cf ^ (2 * q) * X / (dq / 2 * s0) + 1, by linarith, ?_⟩
    have h1 := Real.add_one_le_exp (Cf ^ (2 * q) * X / (dq / 2 * s0) + 1)
    calc Cf ^ (2 * q) * X = (dq / 2 * s0) * (Cf ^ (2 * q) * X / (dq / 2 * s0)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hp.le
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 1 + L + 4 * q := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = 4 * X ^ 2 * Λ ^ (6 * 2) := ⟨_, rfl⟩
  have hK10 : 0 < K1 := by rw [hK1]; positivity
  refine ⟨dq / 2 / K1 ^ q, by positivity, fun M hM hrot hS μ hμ e' he N hN ↦ ?_⟩
  have hN0 : (0 : ℝ) ≤ N := by exact_mod_cast (by omega : 0 ≤ N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0 : ℝ) < (N : ℝ) + 3 := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 4 * q * N + L := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by rw [ht]; nlinarith
  have hu : 1 + t ≤ Λ * ((N : ℝ) + 3) := by rw [ht, hΛ]; nlinarith
  have hb : (Cf * (3 : ℝ) ^ N) ^ (2 * q) * (X * Real.exp (-t)) ≤ dq / 2 * s0 := by
    have e1 : Real.exp (4 * q * N) * Real.exp (-t) = Real.exp (-L) := by
      rw [← Real.exp_add]; congr 1; rw [ht]; ring
    calc (Cf * (3 : ℝ) ^ N) ^ (2 * q) * (X * Real.exp (-t))
        ≤ (Cf ^ (2 * q) * Real.exp (4 * q * N)) * (X * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_right (extwo_face_le hCf (by omega) hq0.le) (by positivity)
      _ = Cf ^ (2 * q) * X * (Real.exp (4 * q * N) * Real.exp (-t)) := by ring
      _ ≤ dq / 2 * s0 := by
          rw [e1, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          exact hL
  have hσ := isProbabilityMeasure_sphereProb (d := d) (by omega)
  obtain ⟨hS1, hS2⟩ := hS e' he N hN
  have hAB : 0 < (4 * (3 : ℝ) ^ (γ * N) * (X * (1 + t) ^ 6) ^ 2) ^ q := by positivity
  have hpt : ∀ ζ : USphere d, extwoAvgB M N q (WithLp.ofLp ζ.1) ≤
      ENNReal.ofReal ((4 * (3 : ℝ) ^ (γ * N) * (X * (1 + t) ^ 6) ^ 2) ^ q) *
        extwoAvgY M μ N q (WithLp.ofLp ζ.1) +
      ENNReal.ofReal ((Cf * (3 : ℝ) ^ N) ^ (2 * q) * (X * Real.exp (-t))) := fun ζ ↦ by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact HB γ hγ hle1 M hM hrot μ hμ (WithLp.ofLp ζ.1) (extwo_vecNorm_sphere ζ) N hN q hq t ht1
  have hmain : ENNReal.ofReal dq * inviscidStructureFn M e' (2 * q) N hN ≤
      ENNReal.ofReal ((4 * (3 : ℝ) ^ (γ * N) * (X * (1 + t) ^ 6) ^ 2) ^ q) * dissipationMoment M μ q N hN +
      ENNReal.ofReal ((Cf * (3 : ℝ) ^ N) ^ (2 * q) * (X * Real.exp (-t))) := by
    rw [HIY γ hγ hle2 M hM hrot μ hμ N hN q hq, hdq]
    refine (HIB γ hγ hle3 M hM hrot e' he N hN q hq).trans ((lintegral_mono hpt).trans (le_of_eq ?_))
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const,
      measure_univ, mul_one]
  have hbS : ENNReal.ofReal ((Cf * (3 : ℝ) ^ N) ^ (2 * q) * (X * Real.exp (-t))) ≤
      ENNReal.ofReal (dq / 2) * inviscidStructureFn M e' (2 * q) N hN :=
    (ENNReal.ofReal_le_ofReal hb).trans (by
      rw [ENNReal.ofReal_mul (by positivity), hs0]
      gcongr)
  have habs := extwo_absorb hAB hS2 hmain hbS hdq0.le
  refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) habs
  rw [le_div_iff₀ hAB]
  have hA := extwo_K_le (a := 4) (k := 2) (g := γ * N) (q := q) (by norm_num) hX0 (by linarith) hu hn hq0.le
  rw [← hK1] at hA
  calc dq / 2 / K1 ^ q * ((N : ℝ) + 3) ^ (-12 * q) * (3 : ℝ) ^ (-(γ * q * N)) *
        (4 * (3 : ℝ) ^ (γ * N) * (X * (1 + t) ^ 6) ^ 2) ^ q
      ≤ dq / 2 / K1 ^ q * ((N : ℝ) + 3) ^ (-12 * q) * (3 : ℝ) ^ (-(γ * q * N)) *
        (K1 ^ q * ((N : ℝ) + 3) ^ (6 * ((2 : ℕ) : ℝ) * q) * (3 : ℝ) ^ (γ * N * q)) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = dq / 2 := by
        have e1 : ((N : ℝ) + 3) ^ (-12 * q) * ((N : ℝ) + 3) ^ (6 * ((2 : ℕ) : ℝ) * q) = 1 := by
          rw [← Real.rpow_add hn, show (-12 * q + 6 * ((2 : ℕ) : ℝ) * q) = 0 by push_cast; ring, Real.rpow_zero]
        have e2 : (3 : ℝ) ^ (-(γ * q * N)) * (3 : ℝ) ^ (γ * N * q) = 1 := by
          rw [← Real.rpow_add (by norm_num), show (-(γ * q * N) + γ * N * q) = 0 by ring, Real.rpow_zero]
        calc _ = dq / 2 / K1 ^ q * K1 ^ q * (((N : ℝ) + 3) ^ (-12 * q) * ((N : ℝ) + 3) ^ (6 * ((2 : ℕ) : ℝ) * q)) *
              ((3 : ℝ) ^ (-(γ * q * N)) * (3 : ℝ) ^ (γ * N * q)) := by ring
          _ = dq / 2 := by rw [e1, e2, div_mul_cancel₀ _ (by positivity)]; ring

end IntermittentField
