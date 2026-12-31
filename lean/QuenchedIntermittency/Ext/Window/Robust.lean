module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
import AnomalousScaling.Ext.Tree.StructureFloor
import AnomalousScaling.Weighted.Moments.Bounds
import AnomalousScaling.Weighted.Moments.Robust

/-! # Normalizing the robust maximum in the pressure range -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace QuenchedIntermittency

/-- The robust maximum is controlled by the current structure function along a residue
satisfying the growth condition with constant two. -/
theorem qwindow_robust_max_of_growth (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ C ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e : Vec d), vecNorm e = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ),
      AlmostMonotone M n e e p κ r 2 b →
      robustMax M M.nu γ (thetaOne cT cstar γ (blockLength κ γ).toNat) n
        (blockLength κ γ).toNat r e p ((b : ℤ) - 1) ≤
        ENNReal.ofReal (C ^ p) *
          structureFunction M n e e p (residueScale n (blockLength κ M.gamma) r b) := by
  obtain ⟨Csl, hCsl, cb, hcb, HR⟩ := robustMax_root_le_of_one_le hd hcstar hκ
  obtain ⟨γs, hγs, HS⟩ := Fresh.exists_structureFunction_floor_of_one_le d hd hcstar
  let A := chiConstant d * Csl
  have hA : 0 ≤ A := mul_nonneg
    (add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    (zero_le_one.trans hCsl)
  let L : ℝ := 8 / 3 + 2 * A
  have hL : 1 ≤ L := by dsimp [L]; linarith only [hA]
  refine ⟨L * 2, one_le_mul_of_one_le_of_one_le hL (by norm_num),
    cb, hcb, fun cT hcT ↦ ?_⟩
  obtain ⟨c₀, hc₀, HR⟩ := HR cT hcT
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γr, hγr, HR⟩ := HR c hc
  refine ⟨min γr γs, ⟨lt_min hγr.1 hγs.1, (min_le_left ..).trans hγr.2⟩, ?_⟩
  intro γ p hr M hM hR n e he r b hmono
  obtain rfl : M.gamma = γ := hM.1
  have hp := hr.2.2.1
  let h := (blockLength κ M.gamma).toNat
  have hh : (h : ℤ) = blockLength κ M.gamma :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hrob := HR ⟨hr.1, hr.2.1.trans (min_le_left ..), hr.2.2⟩ M hM hR h hh n r r.isLt
    e e he he b ((b : ℤ) - 1) (by omega)
  have hfloor := HS hr.1 (hr.2.1.trans (min_le_right ..)) M hM hR
    (n := n) (l := n + 2) le_rfl he he hp
  have hmax := residue_max_le_of_almostMonotone M (by norm_num : (2 : ℝ) ≤ 2) hmono
  have hrob' := (robustMax_le_structure_max (zero_lt_one.trans_le hp) hA
    (hfloor.trans (le_max_left ..)) hrob).trans
    (mul_le_mul' le_rfl (by simpa only [hh] using hmax))
  have htwo : (2 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ p) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal ((Real.rpow_one 2).ge.trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two hp))
  refine hrob'.trans ((mul_le_mul' le_rfl (mul_le_mul' htwo le_rfl)).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow (zero_le_one.trans hL) (by norm_num)]

end QuenchedIntermittency
