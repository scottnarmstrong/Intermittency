module

public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.latticePt
import AnomalousScaling.Root.ExpA.Estimate

/-!
# Error expansions above the cutoff

The shift in the root expansion vanishes above the cutoff (AZ 09:434).
The same summable gap weight works for both errors of Step 1.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem parentChain_cubeError_eq [NeZero d] (M : ABKModel d) (r : ℝ)
    (V : Window d) (hV : (V.rot : Mat d) = 1) (x : Vec d) {i L : ℤ} (hLi : L < i)
    (ω : ℤ → ShellField d) :
    cubeError M r x i L ω = homogErrorS r (V.rot : Mat d) x i
      (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu V.rot x i L ω)
      (Annealed.sigmaBar M (min i L)) := by
  simp only [cubeError, rootCutoffShift, hV, ite_eq_right (not_le_of_gt hLi), sub_zero, sigmaBar]

private theorem parentChain_error_weight_le {γ t δ δ' : ℝ} (ht : 0 ≤ t) (hδ : δ ≤ δ') :
    (1 + t) * (3 : ℝ) ^ (-δ' * t) + Real.sqrt γ ≤
      (1 + t) * (3 : ℝ) ^ (-δ * t) + Real.sqrt γ :=
  add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num)
      (mul_le_mul_of_nonneg_right (neg_le_neg hδ) ht)) (show 0 ≤ 1 + t by positivity)) le_rfl

private theorem parentChain_retarget {Ω Atom ι : Type*} {m : MeasurableSpace Ω}
    [Countable ι] {μ : @Measure Ω m} {outside : MeasurableSpace Ω} {cnt : Ω → ℝ≥0∞}
    {err : Atom × ℕ → Ω → ℝ≥0∞} {X Y : Ω → ℝ≥0∞}
    (E : Expansion ι μ outside cnt err X) (hXY : ∀ ω, Y ω ≤ X ω) :
    ∃ F : Expansion ι μ outside cnt err Y, F.index = E.index ∧
      ∀ CX rad q, F.norm CX rad q = E.norm CX rad q := by
  refine ⟨⟨E.coeff, E.measurable_coeff, E.index, ?_⟩, rfl, fun _ _ _ ↦ rfl⟩
  exact E.dominates.mono fun ω hω ↦ (hXY ω).trans hω

/-- The two comparison errors can use one gap weight, at every root of
either of the two relevant scales. -/
theorem exists_parentChain_error_expansion (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) {s s₀ cT Ct : ℝ} (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (hs : s / 8 ∈ Set.Icc s₀ (1 / 16)) (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct) :
    ∃ C c₀ δ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧ 0 < δ ∧
      ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      let h := (blockLength κ γ).toNat
      let rs := rStar cT cstar γ h
      ∀ (V : Window d), (V.rot : Mat d) = 1 →
      ∀ (cV : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T →
      ∀ (x : Vec d) (i L : ℤ), (∃ j : Fin d → ℤ, x = latticePt (V.scale - 2) j) →
        V.scale ≤ L → L < i → i ≤ V.scale + (Nstar : ℤ) * h + 10 →
        ∀ r ∈ Set.Icc (s / 8) (1 / 16), ∀ CX δcnt ε₀ : ℝ,
      ∃ (ι : Type) (hι : Countable ι),
        let : Countable ι := hι
        ∃ E : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι
            (fun ω ↦ ENNReal.ofReal (cubeError M r x i L ω)),
          (∀ a, (E.index a).Admissible 3 0) ∧
          ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
            let t : ℝ := ((i - L : ℤ) : ℝ)
            E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
              ENNReal.ofReal (C * Real.sqrt (max p q * γ) *
                ((1 + t) * (3 : ℝ) ^ (-δ * t) + Real.sqrt γ)) := by
  obtain ⟨Chom, hChom, HA⟩ := root_expansion_a d hd cstar κ hcstar hκ
  obtain ⟨C, c₀, hC, hc₀, HA⟩ := HA Chom le_rfl Nstar s₀ hs₀ cT hcT Ct hCt
  let δ := min (s / 8) (2 * Chom * Real.log 3)⁻¹
  have hh : 0 < (2 * Chom * Real.log 3)⁻¹ :=
    inv_pos.2 (mul_pos (by linarith) (Real.log_pos (by norm_num)))
  refine ⟨C, c₀, δ, hC, hc₀, lt_min (hs₀.1.trans_le hs.1) hh, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, HA⟩ := HA c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot h rs V hV cV T hroot x i L hx hVL hLi hspan r hr' CX δcnt ε₀
  have hVr : r ∈ Set.Icc s₀ (1 / 4) := ⟨hs.1.trans hr'.1, hr'.2.trans (by norm_num)⟩
  obtain ⟨ι, hi, E, hE, -, hEn⟩ := HA γ p hr M hM hrot V cV T hroot x i L hx
    (hVL.trans hLi.le) hspan hVL r hVr CX δcnt ε₀ 3 0 le_rfl
  let : Countable ι := hi
  let Y := fun ω ↦ ENNReal.ofReal (cubeError M r x i L ω)
  obtain ⟨F, hindex, hnorm⟩ := parentChain_retarget (Y := Y) E
    (fun ω ↦ ENNReal.ofReal_le_ofReal (parentChain_cubeError_eq M r V hV x hLi ω).le)
  refine ⟨ι, hi, F, fun a ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hindex]
    exact (hE a).1
  have ht : 0 ≤ (i : ℝ) - L := sub_nonneg.2 (by exact_mod_cast hLi.le)
  have heq : max (0 : ℝ) ((i : ℝ) - L) = ((i - L : ℤ) : ℝ) := by
    rw [max_eq_right ht, Int.cast_sub]
  have hδ : δ ≤ min r (2 * Chom * Real.log 3)⁻¹ := min_le_min hr'.1 le_rfl
  have hweight := hEn q hq
  dsimp only at hweight
  rw [heq] at hweight
  have ht' : 0 ≤ ((i - L : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hLi.le
  have hc' : 0 ≤ C * Real.sqrt (max p q * γ) := by positivity
  exact (hnorm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q)).le.trans (hweight.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (parentChain_error_weight_le (γ := γ) ht' hδ) hc')))

end AnomalousScaling.TwoLevel
