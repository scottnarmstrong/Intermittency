module

public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Prelim.Pullback.Haar
import IntermittentField.Block.Objects.Scales

/-! # Comparison of ordered scales in the same residue -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- The AZ growth condition compares the structure functions at ordered scales
whose difference is a multiple of the block length. -/
theorem qwindow_same_residue_le_of_growth {d : ℕ} (M : ABKModel d)
    (hrot : IsRotationInvariant M) {κ p K : ℝ} (hp : 0 < p) (hh : 0 < blockLength κ M.gamma)
    {n : ℤ} {e : Vec d} (he : vecNorm e = 1)
    (hGrowth : ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ),
      AlmostMonotone M n e e p κ r K b)
    {s t : ℤ} (hs : n + 2 ≤ s) (hst : s ≤ t) (hdvd : blockLength κ M.gamma ∣ t - s) :
    structureFn M e p s n hs ≤ ENNReal.ofReal K * structureFn M e p t n (hs.trans hst) := by
  obtain ⟨r, a, -, hra, _, _⟩ := bkobj_residue (j₀ := 0) (j₁ := 0) hh
    (by simpa using hs)
  obtain ⟨k, hk⟩ := hdvd
  have hk₀ : 0 ≤ k := nonneg_of_mul_nonneg_right (hk ▸ sub_nonneg.mpr hst) hh
  have hcast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk₀
  have hrt : t = residueScale n (blockLength κ M.gamma) r (a + k.toNat : ℕ) := by
    rw [Int.natCast_add, hcast, ← sub_add_cancel t s, hk]
    nth_rw 1 [hra]
    unfold residueScale
    ring
  have h := (hGrowth r (a + k.toNat) a (a + k.toNat) (Nat.le_add_right ..) le_rfl).2.2.1
  change structureFunction M n e e p (residueScale n (blockLength κ M.gamma) r a) ≤
    ENNReal.ofReal K * structureFunction M n e e p (residueScale n (blockLength κ M.gamma) r (a + k.toNat : ℕ)) at h
  rw [← hra, ← hrt, structureFunction_eq_cellAvg_of_pos M hrot hs he he hp,
    structureFunction_eq_cellAvg_of_pos M hrot (hs.trans hst) he he hp] at h
  exact h

end QuenchedIntermittency
