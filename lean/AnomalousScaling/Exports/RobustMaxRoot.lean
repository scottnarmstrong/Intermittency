module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Weighted.Defs.ShellSums
import AnomalousScaling.Discharge.Weighted
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Weighted.Moments.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The robust maximum below an almost monotone scale

The first paragraph of the proof of Theorem 8.2 (`sections/08-weighted.tex:700`), combined with
`𝓗_K(b)` as at `:706`: `𝖬_{b-1} ≤ C^p 𝒮_p(m_b)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Exports

open AnomalousScaling.Weighted

/-- **AZ, proof of Theorem 8.2**: under `𝓗_K(b)`, `K ≤ 2`, the robust maximum `𝖬_{b-1}` is at
most `C^p 𝒮_p(m_b)`, with `C` depending only on the data. -/
theorem robustMax_pred_le_structureFunction (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ C ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∀ cT ∈ Set.Ioc 0 cb,
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (K : ℝ) (b : ℕ), K ≤ 2 →
      AlmostMonotone M n e e' p κ r K b →
      let h := (blockLength κ M.gamma).toNat
      robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) ≤
        ENNReal.ofReal (C ^ p) *
          structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r b) := by
  obtain ⟨Csl, hCsl, cb, hcb, hroot⟩ := robustMax_root_le (d := d) hd hcstar hκ
  obtain ⟨-, γi, Ci, hγi, hγi₂, -, hinner⟩ := inner_smallest_scale d hd cstar hcstar
  let A := chiConstant d * Csl
  have hA : 0 ≤ A := mul_nonneg
    (add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    (zero_le_one.trans hCsl)
  let L : ℝ := 8 / 3 + 2 * A
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨2 * L, by dsimp only [L]; linarith only [hA], cb, hcb, fun cT hcT ↦ ?_⟩
  obtain ⟨c₀, hc₀, hroot⟩ := hroot cT hcT
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γl, hγl, hroot⟩ := hroot c hc
  refine ⟨min γi γl, ⟨lt_min hγi hγl.1, (min_le_left ..).trans hγi₂⟩, ?_⟩
  intro γ p hr M hM hrot n e e' he he' r K b hK hmon h
  have hp : 2 ≤ p := hr.2.2.1
  have hp₀ : 0 < p := zero_lt_two.trans_le hp
  have hhM : (h : ℤ) = blockLength κ M.gamma := by
    have : (r : ℕ) < h := r.isLt
    dsimp only [h] at this ⊢
    omega
  have hl := hroot ⟨hr.1, hr.2.1.trans (min_le_right ..), hr.2.2⟩ M hM hrot h
    (hhM.trans (congrArg (blockLength κ) hM.1)) n r r.isLt e e' he he' b ((b : ℤ) - 1) (by omega)
  obtain ⟨hi, -⟩ := (hinner γ hr.1 (hr.2.1.trans (min_le_left ..)) M hM hrot).2 n e e' he he'
  have hsc (a : ℤ) : residueScale n (blockLength κ M.gamma) (r : ℕ) a =
      residueScale n h (r : ℕ) a := congrArg (fun z ↦ residueScale n z (r : ℕ) a) hhM.symm
  have hmax := residue_max_le_of_almostMonotone M hK hmon
  simp only [hsc] at hmax ⊢
  have hS := (ENNReal.ofReal_le_ofReal (hi (n + 2) le_rfl p hp).2.1).trans
    ((hi (n + 2) le_rfl p hp).2.2.trans (le_max_left _ ((Finset.range b).sup fun a ↦
      structureFunction M n e e' p (residueScale n h r a))))
  refine (robustMax_le_structure_max hp₀ hA hS hl).trans ((mul_le_mul_right hmax _).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ p) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal ((Real.rpow_one 2).ge.trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (one_le_two.trans hp)))
  refine (mul_le_mul_right h2 _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hL _), Real.mul_rpow zero_le_two hL, mul_comm]

end AnomalousScaling.Exports
