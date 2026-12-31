module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime

import IntermittentField.Inviscid.Scaling.Viscosity
import LagrangianIntermittency.Similarity.Share.Cells
import ScalarMultifractal.OrderOne.Clock.Viscosity

/-!
# The clock of the path in the inviscid regime

Steps 0 and 3 of the proof of Theorem 3.20 (`sections/12-paths.tex:19-20, 54-55`): if `ν_k ≤ σ̄_{m_k}(0)` and
`3^N (ν_k / σ̄_{m_k}(0))^a → 0` with `a ≤ 1`, the molecular ratio at the scale `n_k + 2` tends to zero, so that
`log (τ_{n_k} / τ_{m_k}) = -(2 - γ) N log 3 + O(1)`.
-/

public section

open Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency

namespace ScalarMultifractal.Paths.Fixed

/-- The molecular ratio depends on `ν` and `l` through `3^{-γ n} ν` and `l - n`. -/
private theorem molecularRatio_add (γ cstar : ℝ) (n : ℤ) (ν : {v : ℝ // 0 < v}) :
    molecularRatio ν.1 γ cstar (n + 2) = molecularRatio (ivscale_viscosity γ n ν).1 γ cstar 2 := by
  have e : (3 : ℝ) ^ (2 * γ * ((n + 2 : ℤ) : ℝ)) = ((3 : ℝ) ^ (γ * n)) ^ 2 * (3 : ℝ) ^ (2 * γ * ((2 : ℤ) : ℝ)) := by
    rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add (by norm_num)]
    push_cast
    ring_nf
  have e' : (3 : ℝ) ^ (-γ * n) = ((3 : ℝ) ^ (γ * n))⁻¹ := by rw [neg_mul, Real.rpow_neg (by norm_num)]
  simp only [molecularRatio, ivscale_viscosity]
  rw [e, e', mul_pow, inv_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- In the regime `ν_k / σ̄_{n_k}(0) → 0`, hence the molecular ratio at the scale `n_k + 2` tends to zero. -/
theorem tendsto_molecularRatio_of_regime {d : ℕ} {γ cstar : ℝ} (hγ : 0 < γ ∧ γ ≤ 1) (hc : 0 < cstar)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) {s₀ : ℤ → ℝ}
    (hs₀ : ∀ m, 0 < s₀ m ∧ Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 (s₀ m)))
    {a : ℝ} (ha : a ≤ 1) {ν : ℕ → ℝ} (hν : ∀ k, 0 < ν k) {m n : ℕ → ℤ}
    (hmn : Tendsto (fun k ↦ m k - n k) atTop atTop) (hνs : ∀ k, ν k ≤ s₀ (m k))
    (hreg : Tendsto (fun k ↦ (3 : ℝ) ^ (m k - n k) * (ν k / s₀ (m k)) ^ a) atTop (𝓝 0)) :
    Tendsto (fun k ↦ molecularRatio (ν k) γ cstar (n k + 2)) atTop (𝓝 0) := by
  have hsc := ivscale_eta M hM hc s₀ fun l ↦ (hs₀ l).2
  set v : ℕ → {v : ℝ // 0 < v} := fun k ↦ ivscale_viscosity γ (n k) ⟨ν k, hν k⟩ with hv
  -- `3^{-γ n} ν / σ̄_0(0) = ν / σ̄_n(0) = 3^{γ N} ν / σ̄_m(0)`
  have h1 : ∀ k, (v k).1 / s₀ 0 = (3 : ℝ) ^ (γ * ((m k - n k : ℤ) : ℝ)) * (ν k / s₀ (m k)) := by
    intro k
    have e1 := hsc 0 (n k) ⟨ν k, hν k⟩
    have e2 := hsc (n k) (m k - n k) ⟨ν k, hν k⟩
    rw [zero_add] at e1
    rw [add_sub_cancel] at e2
    simp only [ivscale_viscosity] at e2
    rw [← e1, e2, ← mul_div_assoc, ← mul_assoc, ← Real.rpow_add (by norm_num), neg_mul, add_neg_cancel,
      Real.rpow_zero, one_mul]
  have h2 : Tendsto (fun k ↦ (v k).1 / s₀ 0) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun k ↦ (div_pos (v k).2 (hs₀ 0).1).le) ?_ hreg
    filter_upwards [hmn.eventually_ge_atTop 0] with k hk
    have hr : 0 < ν k / s₀ (m k) := div_pos (hν k) (hs₀ _).1
    rw [h1, ← Real.rpow_intCast]
    have hk' : (0 : ℝ) ≤ ((m k - n k : ℤ) : ℝ) := by exact_mod_cast hk
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hk', hγ.2])) ?_ hr.le
      (by positivity)
    exact Real.self_le_rpow_of_le_one hr.le ((div_le_one (hs₀ _).1).2 (hνs k)) ha
  have h3 : Tendsto v atTop (comap Subtype.val (𝓝[>] 0)) := by
    refine tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k ↦ (v k).2⟩)
    have := h2.mul_const (s₀ 0)
    rw [zero_mul] at this
    exact this.congr fun k ↦ div_mul_cancel₀ _ (hs₀ 0).1.ne'
  exact ((OrderOne.Clock.tendsto_molecularRatio_nu γ cstar 2).comp h3).congr fun k ↦
    (molecularRatio_add γ cstar (n k) ⟨ν k, hν k⟩).symm

/-- **The clock** (Step 3): in the regime `log (τ_n / τ_m) = -(2 - γ) N log 3 + O(1)`. -/
theorem exists_abs_log_diffusiveTime_div_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ 1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ s₀ : ℤ → ℝ,
      (∀ m, 0 < s₀ m ∧ Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 (s₀ m))) →
      ∀ a : ℝ, a ≤ 1 → ∀ (ν : ℕ → ℝ) (hν : ∀ k, 0 < ν k) (m n : ℕ → ℤ),
        Tendsto (fun k ↦ m k - n k) atTop atTop → (∀ k, ν k ≤ s₀ (m k)) →
        Tendsto (fun k ↦ (3 : ℝ) ^ (m k - n k) * (ν k / s₀ (m k)) ^ a) atTop (𝓝 0) →
        ∀ᶠ k in atTop,
          |Real.log (diffusiveTime { M with nu := ν k, nu_pos := hν k } (n k) /
              diffusiveTime { M with nu := ν k, nu_pos := hν k } (m k)) +
            (2 - γ) * ((m k - n k : ℤ) : ℝ) * Real.log 3| ≤ B := by
  obtain ⟨γ₀, C, hγ₀, H⟩ := OrderOne.Clock.exists_log_sigmaBar_div_sub_depth_le d hd cstar hcstar
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨γ₀, hγ₀, fun γ hγ hle hγ1 ↦
    ⟨abs (C * Real.sqrt γ * |Real.log γ|) + 4 * Real.log 3 + 1 / 2 * Real.log 2, by positivity,
      fun M hM hRot s₀ hs₀ a ha ν hν m n hmn hνs hreg ↦ ?_⟩⟩
  have hϱ := tendsto_molecularRatio_of_regime ⟨hγ, hγ1⟩ hcstar.1 M hM hs₀ ha hν hmn hνs hreg
  filter_upwards [hmn.eventually_ge_atTop 2, hϱ.eventually (gt_mem_nhds one_pos)] with k hk hk1
  set Mk : ABKModel d := { M with nu := ν k, nu_pos := hν k } with hMk
  have hnm : n k + 2 ≤ m k := by omega
  have h := H γ hγ hle Mk hM hRot (n k) (m k) hnm
  have hr0 : 0 ≤ molecularRatio (ν k) γ cstar (n k + 2) := by
    have := hcstar.1
    unfold molecularRatio
    positivity
  have h2 : Real.log (1 + molecularRatio Mk.nu γ cstar (n k + 2)) ≤ Real.log 2 :=
    Real.log_le_log (by change 0 < 1 + molecularRatio (ν k) γ cstar (n k + 2); linarith)
      (by change 1 + molecularRatio (ν k) γ cstar (n k + 2) ≤ 2; linarith)
  have hσn : sigmaBar Mk (n k) ≠ 0 := (Share.sigmaBar_pos Mk (n k)).ne'
  have hσm : sigmaBar Mk (m k) ≠ 0 := (Share.sigmaBar_pos Mk (m k)).ne'
  have e : Real.log (diffusiveTime Mk (n k) / diffusiveTime Mk (m k)) =
      Real.log (sigmaBar Mk (m k) / sigmaBar Mk (n k)) - 2 * ((m k : ℝ) - n k) * Real.log 3 := by
    rw [diffusiveTime, diffusiveTime, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) hσn, Real.log_div (by positivity) hσm, Real.log_div hσm hσn,
      Real.log_zpow, Real.log_zpow]
    push_cast
    ring
  have h3 := le_abs_self (C * Real.sqrt γ * |Real.log γ|)
  have h4 : γ * Real.log 3 ≤ Real.log 3 := mul_le_of_le_one_left hl.le hγ1
  have h5 : 0 < γ * Real.log 3 := mul_pos hγ hl
  rw [e]
  push_cast
  rw [abs_le] at h ⊢
  constructor <;> nlinarith only [h.1, h.2, h2, h3, h4, h5]

end ScalarMultifractal.Paths.Fixed
