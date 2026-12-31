module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.PointRangeDependence
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.structureFn
import QuenchedIntermittency.Lower.Main.Residue
import QuenchedIntermittency.Moments.Scales.Near.Main
import AnomalousScaling.Common.Range.Arithmetic

/-! # The within-block comparison at the selected residue

*The multifractal structure*, `sections/06-pressure.tex:160`, chooses the last scale at or below the
window that has the same residue as the original outer scale.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- Lemma 5.5(b) compares the window's structure function with that of the
last scale in the residue of the original outer scale. -/
theorem qgood_selected_residue_comparison_of_growth (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ → p < 2 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    (∀ (u : Vec d), vecNorm u = 1 →
      ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), AlmostMonotone M n u u p κ r 2 b) →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ {m l kin : ℤ}, ∀ (hl : n + 2 ≤ l + 2),
      l + 2 ≤ m → n + kin ≤ l → blockLength κ γ < kin →
      let h := blockLength κ γ
      let m₂ := m - ⌈((m - l - 2 : ℤ) : ℝ) / (h : ℝ)⌉ * h
      h ∣ m - m₂ ∧ 0 ≤ l + 2 - m₂ ∧ l + 2 - m₂ < h ∧
        ∃ hm₂ : n + 2 ≤ m₂,
          ENNReal.ofReal (C ^ (-p)) * structureFn M e p m₂ n hm₂ ≤ structureFn M e p (l + 2) n hl ∧
          structureFn M e p (l + 2) n hl ≤ ENNReal.ofReal (C ^ p) * structureFn M e p m₂ n hm₂ := by
  obtain ⟨c, C, hc, hc₁, hC, H⟩ := Moments.qiscaleB_near_of_growth d hd hcstar hκ
  refine ⟨c, C, hc, hc₁, hC, fun R hR ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H R hR
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr _ M hM hrot hrd n hmol hGrowth e he m l kin hl hml hln hkin h m₂
  have hhcast : (h.toNat : ℤ) = h :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hh₄ := Range.four_le_block_length hr.1 (hr.2.1.trans hγ₀.2) hκ.1 hhcast
  have hh : 0 < h := by omega
  obtain ⟨hdvd, hlo, hhi, _, hm₂, _⟩ := qilowC_residue_start hh hml hln hkin
  exact ⟨hdvd, hlo, hhi, hm₂.le, H hr M hM hrot hrd n hmol (fun _ ↦ hGrowth) e he (l + 2) m₂
    hl hm₂.le (by rw [abs_of_nonneg hlo]; exact hhi.le)⟩

end QuenchedIntermittency
