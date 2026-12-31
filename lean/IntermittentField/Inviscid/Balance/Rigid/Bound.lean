module

public import IntermittentField.Inviscid.Balance.Rigid.Avg
public import IntermittentField.Inviscid.Balance.Rigid.Smooth
import IntermittentField.Genealogy.Config.Cells

/-!
# The estimate (e.inv.rigid)

`sections/07-inviscid.tex:231-237` (proof of Lemma 7.4). For a weak solution `u` on `D`, a smooth compactly supported
`φ` with `{φ ≠ 0} ⊆ W = {cellOf n₀ ∈ T}` and `a < 2`,
`|∫_D ∂_i u φ| ≤ C K_{a,ν}^{1/2} B^{1/2}` with `C` depending only on `φ, a, n₀` and the local energy
`ν ∫_{D ∩ W} |∇u|² ≤ σ̄_0(ν) B`: the decomposition `∫F ψ = ∫(F - P_{n₀}F)ψ + ∫P_{n₀}F ψ`, with `F = 1_W ∂_i u`, the
local telescoping bound, the coarse bound on `W` and the cell Poincaré inequality for `φ`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Section4.Support
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ}

local notation "D" => cube (0 : Vec d) 0

/-- **(e.inv.rigid)** (07:236-237). -/
theorem ivbal_rigid_bound {a : ℝ} (ha : a < 2) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) {n₀ : ℤ} (hn₀ : n₀ ≤ 0) {T : Set (Fin d → ℤ)}
    (hT : ∀ x, φ x ≠ 0 → cellOf n₀ x ∈ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
      (u : H1Function (cube (0 : Vec d) 0)),
      IsDivFormWeakSolutionOn (coeffField ν.1 0 ω) (cube 0 0) u 0 → ivcoarse_K M a ν ω ≠ ⊤ → ∀ {B : ℝ},
      ν.1 * ∫ x in D ∩ cellOf n₀ ⁻¹' T, vecNormSq (u.grad x) ≤
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * B → ∀ i : Fin d,
      |∫ x in D, u.grad x i * φ x| ≤ C * Real.sqrt ((ivcoarse_K M a ν ω).toReal * B) := by
  obtain ⟨L, hL⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by simp)
  set ψ : Vec d → ℂ := fun y ↦ ((φ y : ℝ) : ℂ) with hψ
  have hψc : Continuous ψ := Complex.continuous_ofReal.comp hφ.continuous
  have hψm : MemLp ψ 2 (volume.restrict D) :=
    (hψc.memLp_of_hasCompactSupport (hc.comp_left Complex.ofReal_zero)).restrict _
  have hκ : 0 < 1 - a / 2 := by linarith
  have hr : (0 : ℝ) < 1 - ((3 : ℝ)⁻¹) ^ (1 - a / 2) := by
    have := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 3⁻¹) (by norm_num) hκ
    linarith
  set c₁ : ℝ := ((3 : ℝ)⁻¹) ^ (-a / 2) * (((3 : ℝ) ^ n₀) ^ (1 - a / 2) / (1 - ((3 : ℝ)⁻¹) ^ (1 - a / 2))) with hc₁
  refine ⟨L * Real.sqrt d * c₁ + ((3 : ℝ) ^ n₀) ^ (-a / 2) * Real.sqrt (ivneg_sq ψ), by positivity,
    fun M ν ω u hu hK B hE i ↦ ?_⟩
  set W := cellOf n₀ ⁻¹' T with hW
  have hWm : MeasurableSet W := gnsplit_measurable_cellOf n₀ (Set.to_countable T).measurableSet
  set F : Vec d → ℂ := W.indicator fun y ↦ ((u.grad y i : ℝ) : ℂ) with hF
  have hFm : MemLp F 2 (volume.restrict D) := ((u.gradMemL2 i).ofReal (K := ℂ)).indicator hWm
  set A := Real.sqrt ((ivcoarse_K M a ν ω).toReal * B) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hloc := fun n (hn : n ≤ n₀) ↦ ivbal_avg_local M a ν ω u hu hK T hE i hn hn₀
  have hQ := fun n (hn : n ≤ n₀) ↦ ivbal_proj_lipschitz hL hc (hn.trans hn₀)
  have ht := ivneg_telescope (F := F) (ψ := ψ) hFm hψm hA0 (B := L * Real.sqrt d) (by positivity)
    (s := 1) one_pos (by linarith) hn₀ (fun n hn ↦ (hloc n hn).1) (fun n hn ↦ (hQ n hn).1)
    (fun n hn ↦ (hloc n hn).2) (fun n hn ↦ by simpa [mul_assoc] using (hQ n hn).2)
  have hcs := ivneg_cs (ivbal_avg_local M a ν ω u hu hK T hE i le_rfl hn₀).1 hψm
  have hP := (hloc n₀ le_rfl).2
  have hint : ∫ x in D, F x * ψ x = ((∫ x in D, u.grad x i * φ x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hφx : φ x = 0
    · simp [hψ, hφx]
    · simp [hF, hψ, Set.indicator_of_mem (show x ∈ W from hT x hφx)]
  have hPm : MemLp (ivneg_avg n₀ F) 2 (volume.restrict D) := (hloc n₀ le_rfl).1
  have hsplit : ∫ x in D, F x * ψ x = (∫ x in D, (F x - ivneg_avg n₀ F x) * ψ x) +
      ∫ x in D, ivneg_avg n₀ F x * ψ x := by
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
      (integral_add (ivneg_integrable_mul (hFm.sub hPm) hψm) (ivneg_integrable_mul hPm hψm))
    show F x * ψ x = (F x - ivneg_avg n₀ F x) * ψ x + ivneg_avg n₀ F x * ψ x
    ring
  have h2 : ‖∫ x in D, ivneg_avg n₀ F x * ψ x‖ ≤ A * ((3 : ℝ) ^ n₀) ^ (-a / 2) * Real.sqrt (ivneg_sq ψ) :=
    hcs.trans (mul_le_mul_of_nonneg_right hP (Real.sqrt_nonneg _))
  have := (norm_add_le _ _).trans (add_le_add ht h2)
  rw [← hsplit, hint, Complex.norm_real, Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [hc₁]
  ring

end IntermittentField
