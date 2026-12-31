module

public import AZCondensed.Frozen.Defs.sizeDelta
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.FreshShellL8

/-!
The forcing size is invariant under spatial almost-everywhere equality and
absolutely homogeneous.
Adapted from `AnomalousScaling/Prelim/RegAB/Size.lean` and
`AnomalousScaling/TwoLevel/A2/LocalizedDrift.lean`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section3 Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open scoped ENNReal

namespace AZCondensed.Local.Response

variable {d : ℕ}

/-- The Hölder forcing size depends only on the spatial almost-everywhere class. -/
theorem sizeDelta_congr_ae (M : ABKModel d) (l : ℤ) {U : Set (Vec d)}
    {u v : Vec d → Vec d} (h : u =ᵐ[volume.restrict U] v) :
    sizeDelta M l U u = sizeDelta M l U v := by
  unfold sizeDelta holderHalfSeminorm
  congr 1
  refine iInf_congr fun f ↦ ?_
  rw [propext (show (f =ᵐ[volume.restrict U] u) ↔ (f =ᵐ[volume.restrict U] v)
    from ⟨fun ha ↦ ha.trans h, fun ha ↦ ha.trans h.symm⟩)]

private theorem holderHalfSeminorm_smul_le' (U : Set (Vec d)) {c : ℝ} (hc : 0 < c)
    (g : Vec d → Vec d) :
    holderHalfSeminorm U (c • g) ≤ ENNReal.ofReal c * holderHalfSeminorm U g := by
  conv_rhs => rw [holderHalfSeminorm]
  simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun g' hg ↦ ?_
  have h : (c • g' : Vec d → Vec d) =ᵐ[volume.restrict U] c • g :=
    hg.mono fun x hx ↦ by simp only [Pi.smul_apply, hx]
  unfold holderHalfSeminorm
  refine (iInf_le _ (c • g')).trans ((iInf_le _ h).trans_eq ?_)
  simp only [ENNReal.mul_iSup]
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ iSup_congr fun y ↦ iSup_congr fun _ ↦
    iSup_congr fun _ ↦ ?_
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, vecNorm_smul, abs_of_pos hc, mul_div_assoc,
    ENNReal.ofReal_mul hc.le]

/-- The Hölder forcing size scales linearly under nonnegative scalar multiplication. -/
theorem sizeDelta_nonneg_smul (M : ABKModel d) (l : ℤ) (U : Set (Vec d))
    {c : ℝ} (hc : 0 ≤ c) (g : Vec d → Vec d) :
    sizeDelta M l U (c • g) = ENNReal.ofReal c * sizeDelta M l U g := by
  have he : holderHalfSeminorm U (c • g) = ENNReal.ofReal c * holderHalfSeminorm U g := by
    rcases hc.eq_or_lt with h | hp
    · subst c
      simp only [zero_smul, ENNReal.ofReal_zero, zero_mul]
      unfold holderHalfSeminorm
      refine le_antisymm ((iInf_le _ 0).trans ((iInf_le _ Filter.EventuallyEq.rfl).trans ?_)) bot_le
      simp [Book.Ch02.vecNorm]
    · refine le_antisymm (holderHalfSeminorm_smul_le' U hp g) ?_
      have h := holderHalfSeminorm_smul_le' U (inv_pos.mpr hp) (c • g)
      rw [inv_smul_smul₀ hp.ne'] at h
      refine (mul_le_mul' le_rfl h).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hp.le, mul_inv_cancel₀ hp.ne',
        ENNReal.ofReal_one, one_mul]
  rw [sizeDelta, sizeDelta, he, mul_left_comm]

end AZCondensed.Local.Response
