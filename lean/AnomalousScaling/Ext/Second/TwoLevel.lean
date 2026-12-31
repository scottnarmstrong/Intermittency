module

public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Ext.Second.Range
import AnomalousScaling.Ext.Two.Main

/-!
# The parts of Theorem 9.2 at orders from one

`two_level_of_one_le` states the parts (a), (b), (c) of AZ Theorem 9.2 for the same constants; the
three theorems below are its parts in the shape of `TwoLevelAStmt`, `TwoLevelBStmt`, `TwoLevelCStmt`
(`Interfaces/TwoLevel.lean`) for the range `𝓡₁` of *The multifractal structure* (`pressureRange`, `orderRange 1`). The
second-order estimates of AZ Section 11 use them one at a time.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling.Root AnomalousScaling.TwoLevel
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.TwoLevel

private theorem two_level_parts_of_one_le :
    Interfaces.TwoLevelAFrom 1 ∧ Interfaces.TwoLevelBFrom 1 ∧ Interfaces.TwoLevelCFrom 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Interfaces.TwoLevelAFrom
    intro d _ hd cstar κ hcstar hκ
    obtain ⟨Chom₀, hChom₀, H⟩ := two_level_of_one_le d hd cstar κ hcstar hκ
    intro Cδ hCδ cT hcT ε₀ δcnt CX hε hδ hCX hreg J0 Nstar aStar sf s₀ ha hsf hsfN hs₀ hs₀f
    obtain ⟨E₀, H⟩ := H Chom₀ le_rfl Cδ hCδ cT hcT ε₀ δcnt CX hε hδ hCX hreg J0 Nstar aStar sf s₀ ha
      hsf hsfN hs₀ hs₀f
    refine ⟨E₀, fun Estar N D hE h1 h2 h3 ↦ ?_⟩
    obtain ⟨Ct₀, hCt₀, H⟩ := H Estar N D hE h1 h2 h3
    refine ⟨Ct₀, hCt₀, fun Ct hCt ↦ ?_⟩
    obtain ⟨C, c₀, hC, hc₀, H⟩ := H Ct hCt
    refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
    obtain ⟨γ₀, hγ₀, H⟩ := H c hc
    refine ⟨γ₀, hγ₀, fun γ p hr M hM hrot ↦ ?_⟩
    intro h rs qs Ms inOrders B n h3 L' L m hs i v hv
    exact ((H γ p hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 M hM hrot n h3 L' L m hs i).2 v hv).1
  · unfold Interfaces.TwoLevelBFrom
    intro d _ hd cstar κ hcstar hκ
    obtain ⟨Chom₀, hChom₀, H⟩ := two_level_of_one_le d hd cstar κ hcstar hκ
    refine ⟨Chom₀, hChom₀, fun Chom hChom cT hcT ε₀ δcnt CX hε hδ hCX hreg J0 Nstar aStar sf s₀ ha hsf
      hsfN hs₀ hs₀f ↦ ?_⟩
    obtain ⟨E₀, H⟩ := H Chom hChom 1 le_rfl cT hcT ε₀ δcnt CX hε hδ hCX hreg J0 Nstar aStar sf s₀ ha
      hsf hsfN hs₀ hs₀f
    refine ⟨E₀, fun Estar N D hE h1 h2 h3 ↦ ?_⟩
    obtain ⟨Ct₀, hCt₀, H⟩ := H Estar N D hE h1 h2 h3
    refine ⟨Ct₀, hCt₀, fun Ct hCt ↦ ?_⟩
    obtain ⟨C, c₀, hC, hc₀, H⟩ := H Ct hCt
    refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
    obtain ⟨γ₀, hγ₀, H⟩ := H c hc
    refine ⟨γ₀, hγ₀, fun γ p hr M hM hrot ↦ ?_⟩
    intro h rs qs Ms inOrders B cH n h3 L' L m hs i v hv
    exact ((H γ p hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 M hM hrot n h3 L' L m hs i).2 v hv).2
  · unfold Interfaces.TwoLevelCFrom
    intro d _ hd cstar κ hcstar hκ
    obtain ⟨Chom₀, hChom₀, H⟩ := two_level_of_one_le d hd cstar κ hcstar hκ
    intro Cδ hCδ cT hcT ε₀ δcnt CX hε hδ hCX hreg J0 Nstar aStar sf s₀ ha hsf hsfN hs₀ hs₀f
    obtain ⟨E₀, H⟩ := H Chom₀ le_rfl Cδ hCδ cT hcT ε₀ δcnt CX hε hδ hCX hreg J0 Nstar aStar sf s₀ ha
      hsf hsfN hs₀ hs₀f
    refine ⟨E₀, fun Estar N D hE h1 h2 h3 ↦ ?_⟩
    obtain ⟨Ct₀, hCt₀, H⟩ := H Estar N D hE h1 h2 h3
    refine ⟨Ct₀, hCt₀, fun Ct hCt ↦ ?_⟩
    obtain ⟨C, c₀, hC, hc₀, H⟩ := H Ct hCt
    refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
    obtain ⟨γ₀, hγ₀, H⟩ := H c hc
    refine ⟨γ₀, hγ₀, fun γ p hr M hM hrot ↦ ?_⟩
    intro h rs qs n h3 L' L m hs i
    exact (H γ p hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 M hM hrot n h3 L' L m hs i).1

/-- Theorem 9.2(a) from order one. -/
theorem two_level_a_of_one_le : Interfaces.TwoLevelAFrom 1 := two_level_parts_of_one_le.1

/-- Theorem 9.2(b) from order one. -/
theorem two_level_b_of_one_le : Interfaces.TwoLevelBFrom 1 := two_level_parts_of_one_le.2.1

/-- Theorem 9.2(c) from order one. -/
theorem two_level_c_of_one_le : Interfaces.TwoLevelCFrom 1 := two_level_parts_of_one_le.2.2

end AnomalousScaling.TwoLevel
