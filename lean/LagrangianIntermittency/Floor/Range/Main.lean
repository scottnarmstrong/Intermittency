module

public import LagrangianIntermittency.Floor.Range.Beyond

/-! # Theorem 3.15(b), deterministic form (`sections/06-floor.tex:63-70`)

`lirange_range`: if the upper bound of AZ Corollary 1.4 holds at order `p` (at the identity rotation, with
`e = ξ` and `e' = e_i` for every `i`), then `ζ_p ≥ p - B`. `lirange_beyond`: if it holds at `p_*` and
`s(n;ξ) ≥ a`, then `ζ_p ≥ a (p - p_*) + p_* - B` for `p ≥ p_*`. -/

public section

open Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

theorem lirange_range (M : ABKModel d) {p : ℝ} (hp : 2 ≤ p) {n : ℤ} (ξ : Vec d)
    (ω : ℤ → ShellField d) {B : ℝ} (hκ : 0 < kappa d p)
    (hS : ∀ i : Fin d, limsup (fun m : ℤ ↦ ENNReal.log (ENNReal.ofReal
      (rotStructure M n ξ (Pi.single i 1) p m 1 ω)) / (Real.log 3 * (m - n) : ℝ)) atTop ≤
        (B : EReal)) :
    ((p - B : ℝ) : EReal) ≤ quenchedExponent M p n ξ ω :=
  lirange_le_liminf n _ (p - B) fun ε hε ↦ lirange_bound M hp ξ ω hκ hS ε hε

theorem lirange_beyond (M : ABKModel d) {p ps : ℝ} (hps : 2 ≤ ps) (hp : ps ≤ p) {n : ℤ} (ξ : Vec d)
    (ω : ℤ → ShellField d) {a B : ℝ} (hκ : 0 < kappa d ps)
    (hS : ∀ i : Fin d, limsup (fun m : ℤ ↦ ENNReal.log (ENNReal.ofReal
      (rotStructure M n ξ (Pi.single i 1) ps m 1 ω)) / (Real.log 3 * (m - n) : ℝ)) atTop ≤
        (B : EReal))
    (hs : (a : EReal) ≤ lifaceGradExp M n ξ ω) :
    ((a * (p - ps) + ps - B : ℝ) : EReal) ≤ quenchedExponent M p n ξ ω := by
  refine lirange_le_liminf n _ _ fun ε hε ↦ ?_
  have hq : 0 ≤ p - ps := by linarith
  have hε1 : 0 < ε / (p - ps + 1) := by positivity
  obtain ⟨K, hK, hKev⟩ := lirange_bound M hps ξ ω hκ hS _ hε1
  refine ⟨K, hK, ?_⟩
  filter_upwards [hKev, lirange_gradMax_le M n ξ ω hs _ hε1, eventually_ge_atTop (n + 2)]
    with m h1 h2 h3
  have hg0 : 0 ≤ lifaceGradMax M m n ξ ω :=
    Real.iSup_nonneg fun _ ↦ mul_nonneg (by positivity) (vecNorm_nonneg _)
  have hR : 0 ≤ K * Real.exp (-(ps - B - ε / (p - ps + 1)) * ((m - n : ℤ) : ℝ) * Real.log 3) :=
    by positivity
  refine ENNReal.ofReal_le_ofReal ?_
  have h1' := (ENNReal.ofReal_le_ofReal_iff hR).1 h1
  refine (lirange_sum_le_max_pow M (by linarith) hp ξ ω).trans ?_
  have h4 := Real.rpow_le_rpow hg0 h2 hq
  rw [← Real.exp_mul] at h4
  refine (mul_le_mul h4 h1' (lirange_gradSum_nonneg M ξ ω) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  have : ε / (p - ps + 1) * (p - ps + 1) = ε := div_mul_cancel₀ _ (by linarith)
  push_cast
  linear_combination (((m : ℝ) - n) * Real.log 3) * this

end LagrangianIntermittency
