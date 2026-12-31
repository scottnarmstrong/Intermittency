module

public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.TwoLevel.WindowAB.ErrorExpansion
import AnomalousScaling.Ext.Roots.Profile

/-! # Local lattice comparison errors at orders from one -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.LocalStability

/-- At moment orders at least two, raising only the profile order to `max p 2` costs
at most `4 ^ 3` for the rate-zero cubic error expansion. -/
theorem exists_loc_window_error_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) {s₀ cT Ct : ℝ} (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
        ∀ {γ p : ℝ}, (0 < γ ∧ γ ≤ γ₀ ∧ 1 ≤ p ∧
        p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))) →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          let h := (blockLength κ γ).toNat
          let rs := rStar cT cstar γ h
          ∀ (V : Window d), (V.rot : Mat d) = 1 →
            ∀ (cV : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T →
              ∀ (x : Vec d) (i L : ℤ),
                (∃ j : Fin d → ℤ, x = (3 : ℝ) ^ (V.scale - 2) • fun a ↦ (j a : ℝ)) →
                V.scale ≤ i → i ≤ V.scale + (Nstar : ℤ) * h + 10 → i ≤ L →
                ∀ s ∈ Set.Icc s₀ (1 / 4), ∀ CX δcnt ε₀ : ℝ,
                  ∃ (ι : Type) (hι : Countable ι),
                    let : Countable ι := hι
                    ∃ E : RootExpansion M M.nu γ (fun l ↦ (Annealed.sigmaBar M l : ℝ)) CX δcnt ε₀ h T V cV s₀ rs ι
                        (fun ω ↦ ENNReal.ofReal (cubeError M s x i L ω)),
                      (∀ j, (E.index j).Admissible 3 0 ∧
                        ∃ n ≤ 3, (E.index j).factors = List.replicate n ((.plus, true), 0)) ∧
                      ∀ q ∈ Set.Icc 2 (c₀ / (γ * (h : ℝ) ^ 2)),
                        E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                          ENNReal.ofReal (C * Real.sqrt (max p q * γ)) := by
  obtain ⟨C, c₀, hC, hc₀, H⟩ := exists_two_window_error_expansion d hd hcstar hκ Nstar hs₀ hcT hCt
  refine ⟨4 ^ 3 * C, c₀, hC.trans (le_mul_of_one_le_left (zero_le_one.trans hC) (by norm_num)), hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_orderOne_threshold hκ.1 hcstar.1 hc.1
  refine ⟨min γ₀ γ₁, ⟨lt_min hγ₀.1 hγ₁, (min_le_left _ _).trans hγ₀.2⟩, ?_⟩
  intro γ p hr M hM hR h rs V hV cV T hroot x i L hx hVi hspan hiL s hs CX δcnt ε₀
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  obtain ⟨h₂, hprofile⟩ := H₁ γ p hr.1 (hr.2.1.trans (min_le_right _ _)) hr.2.2.1
  have hr' : (γ, max p 2) ∈ admissibleRange κ c γ₀ :=
    ⟨hr.1, hr.2.1.trans (min_le_left _ _), le_max_right _ _, max_le hr.2.2.2 h₂⟩
  obtain ⟨ι, hι, E, hE, hnorm⟩ := H hr' M hM hR V hV cV T hroot x i L hx hVi hspan hiL s hs CX δcnt ε₀
  let : Countable ι := hι
  refine ⟨ι, hι, E, hE, fun q hq ↦ ?_⟩
  have hn := hnorm q ⟨one_le_two.trans hq.1, hq.2⟩
  rw [max_assoc, max_eq_right hq.1] at hn
  refine (E.norm_le_pow_mul_norm_of_profile CX (K := 4) (N := 3) (by norm_num)
    (hprofile h hh cT hcT.1.le hcT.2 Ct hCt)
    (fun j ↦ ⟨Nat.eq_zero_of_le_zero (hE j).1.2.1, (hE j).1.1, (hE j).1.2.2⟩) _).trans ?_
  refine (mul_le_mul' le_rfl hn).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4),
    ← ENNReal.ofReal_mul (by positivity), mul_assoc]

end AnomalousScaling.LocalStability
