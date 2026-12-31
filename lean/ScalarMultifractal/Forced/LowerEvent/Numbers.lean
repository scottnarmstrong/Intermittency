module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import QuenchedIntermittency.Lower.Cells.Scales
import AnomalousScaling.Root.Defs.Sigma
import IntermittentField.Inviscid.Bridge.Diffusivity
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Diffusivities and thresholds for the lower bound (Lemma 13.5(a))

Source: `sections/14-forced.tex:147`, the choice of `k₁`. The diffusivities `σ̄_r` lie between
powers of `3^{γ r}`, with constants which do not depend on the viscosity, and the bounds on the
discarded energy and on the load tend to zero as `k → ∞`. -/

public section

open Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency

namespace ScalarMultifractal.Forced

/-- The bounds on `σ̄` used in the lower bound: almost monotonicity, `σ̄_r⁻¹ ≤ K √γ 3^{-γ r}`, and
`σ̄_m ≤ K γ^{-1/2} 3^{γ m}` above a scale of molecular ratio at most one. -/
theorem sigmaBar_power_bounds (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ K γ₀ : ℝ, 0 < K ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar →
      (∀ l l' : ℤ, l ≤ l' → sigmaBar M l ≤ 2 * sigmaBar M l') ∧
      (∀ r : ℤ, (sigmaBar M r)⁻¹ ≤ K * Real.sqrt γ * (3 : ℝ) ^ (-(γ * (r : ℝ)))) ∧
      ∀ n m : ℤ, n ≤ m → molecularRatio M.nu γ cstar n ≤ 1 →
        sigmaBar M m ≤ K * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ)) := by
  obtain ⟨_, γ₁, -, hγ₁, H₁⟩ := Root.sigmaBar_root_bounds d hc
  obtain ⟨γ₂, hγ₂, H₂⟩ := ivbridge_sigmaBar_bounds d hd cstar hc
  have hs : 0 < Real.sqrt cstar := Real.sqrt_pos.2 hc
  refine ⟨max (2 * (Real.sqrt cstar)⁻¹) (2 * Real.sqrt (2 * cstar)), min γ₁ γ₂,
    lt_max_of_lt_left (by positivity),
    lt_min hγ₁ hγ₂, fun γ hγ hle M hM ↦ ?_⟩
  have hg := Real.sqrt_pos.2 hγ
  have H (l l' : ℤ) (h : l ≤ l') := H₁ M hM.2.1 (hM.1 ▸ hle.trans (min_le_left ..)) l l' h
  refine ⟨fun l l' h ↦ (H l l' h).2.1, fun r ↦ ?_, fun n m hnm hmol ↦ ?_⟩
  · have h := (H r r le_rfl).1
    rw [hM.1] at h
    rw [Real.rpow_neg zero_le_three]
    refine (le_mul_inv_iff₀ (by positivity)).2 (h.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left ..) hg.le
  · obtain ⟨_, -, H₂⟩ := H₂ γ hγ (hle.trans (min_le_right ..)) M hM
    have h := (H₂ m ⟨M.nu, M.nu_pos⟩).2.1.2
    change sigmaBar M m ≤ 2 * Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ))) at h
    have hν : M.nu ^ 2 ≤ cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ)) := by
      have h1 := (div_le_iff₀ (by positivity)).1 hmol
      have h2 : (3 : ℝ) ^ (2 * γ * (n : ℝ)) ≤ (3 : ℝ) ^ (2 * γ * (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left (Int.cast_le.2 hnm) (by positivity))
      have h3 := mul_le_mul_of_nonneg_left h2 hc.le
      rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hγ]
      linarith only [h1, h3]
    have he : 2 * cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ)) =
        2 * cstar * ((Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ))) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hγ.le, ← Real.rpow_mul_natCast zero_le_three]
      push_cast
      ring_nf
    calc sigmaBar M m ≤ 2 * Real.sqrt (2 * cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ))) :=
          h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hν]))
            zero_le_two)
      _ = 2 * Real.sqrt (2 * cstar) * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ)) := by
          rw [he, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          ring
      _ ≤ _ := by
          gcongr
          exact le_max_right ..

/-- The threshold `k₁`: the two discounts of the discarded energy and the decay of the load. -/
theorem exists_lowerBound_threshold (A B : ℝ) {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) {Δ : ℕ}
    (hΔ : 0 < Δ) :
    ∃ k₁ : ℕ, ∀ k : ℤ, (k₁ : ℤ) ≤ k →
      A * ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
        (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ ε ∧
      B * (3 : ℝ) ^ (-(β * (lowS k : ℝ))) ≤ ε := by
  have h3 : Tendsto (fun x : ℝ ↦ (3 : ℝ) ^ x) atBot (𝓝 0) :=
    tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)
  have hk : Tendsto (fun k : ℤ ↦ (k : ℝ)) atTop atTop := tendsto_intCast_atTop_atTop
  have hS : Tendsto (fun k : ℤ ↦ (lowS k : ℝ)) atTop atTop :=
    hk.comp (tendsto_atTop_atTop.2 fun n ↦ ⟨8 * n, fun k hk ↦ by unfold lowS; omega⟩)
  have hfl (k : ℤ) : ⌊(k : ℝ) / 8⌋ = lowS k := by
    simpa only [Nat.cast_ofNat, Int.floor_intCast, lowS] using Int.floor_div_natCast (k : ℝ) 8
  have hneg {c : ℝ} (hc : 0 < c) {g : ℤ → ℝ} (hg : Tendsto g atTop atTop) :
      Tendsto (fun k ↦ (3 : ℝ) ^ (-(c * g k))) atTop (𝓝 0) :=
    h3.comp (tendsto_neg_atTop_atBot.comp (hg.const_mul_atTop hc))
  have h1 := ((hneg (by norm_num : (0 : ℝ) < 3 / 4) hS).add
    (hneg (inv_pos.2 (by positivity : (0 : ℝ) < 10 * Δ)) hk)).const_mul A
  have h2 := (hneg hβ hS).const_mul B
  rw [add_zero, mul_zero] at h1
  rw [mul_zero] at h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h1.eventually_le_const hε).and (h2.eventually_le_const hε))
  refine ⟨N.toNat, fun k hk ↦ ?_⟩
  obtain ⟨h, h'⟩ := hN k (by omega)
  refine ⟨?_, h'⟩
  rw [hfl, neg_mul, div_eq_inv_mul (k : ℝ)]
  exact h

end ScalarMultifractal.Forced
