module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
import IntermittentField.Genealogy.Split.Main.Scales
import ScalarMultifractal.OrderOne.Clock.Growth
import ScalarMultifractal.OrderOne.Inviscid.Transfer
import ScalarMultifractal.OrderOne.Validity.Main

/-!
# Theorem 3.5 of *The multifractal structure*: moments down to the order one

Source: `sections/02-results.tex:67-73`; proof `sections/06-pressure.tex:9-57`. The estimates at positive viscosity are
`Clock.exists_structureFn_growth`, the validity clauses `Validity.exists_structureFn_valid`. The clause at `ν = 0` is the
limit `ν ↓ 0` (`Inviscid.exists_abs_log_inviscidStructureFn_sub_le`) of the growth with `R = 1` at the scales
`m = 0`, `n = -N`. With `C₀` the constant of the growth estimate, `C = 4 C₀` serves every clause.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- The growth relative to the first scale, with `R = 1`, gives the growth of `log x` itself. -/
private theorem abs_log_sub_le_of_ratio {x x₀ A H s B m : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀) (hB : 0 ≤ B)
    (h₀ : |Real.log x₀| ≤ s) (hg : |Real.log (x / x₀) - A * H| ≤ s + B * min ((1 + 1) * H) m) :
    |Real.log x - A * H| ≤ 2 * s + 2 * B * H := by
  rw [Real.log_div hx.ne' hx₀.ne'] at hg
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left ((1 + 1) * H) m) hB
  rw [abs_le] at h₀ hg ⊢
  constructor <;> linarith only [h₀.1, h₀.2, hg.1, hg.2, h₁]

/-- Theorem 3.5 of *The multifractal structure* (moments down to the order one). -/
theorem moments_order_one (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ c C Hstar γ0 : ℝ, 0 < c ∧ 0 < C ∧ 0 < Hstar ∧ 0 < γ0 ∧ γ0 ≤ 1 / 256 ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
        let h : ℝ := blockLength κ γ
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        let X : (m n : ℤ) → n + 2 ≤ m → (ℤ → ShellField d) → ℝ≥0∞ := fun m n hl ω ↦
          ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω)) e') ^ p)
        let X0 : ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun N ω ↦
          ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p)
        (∀ R : ℝ, 0 ≤ R → Hstar * (1 + R) ≤ h → ∀ n : ℤ,
          molecularRatio M.nu γ cstar (n + 2) ≤ R →
          (∀ (m : ℤ) (hm : n + 2 ≤ m), AEMeasurable (X m n hm) M.P.toMeasure ∧
            0 < structureFn M e' p m n hm ∧ structureFn M e' p m n hm < ⊤) ∧
          |Real.log (structureFn M e' p (n + 2) n le_rfl).toReal| ≤ C * p * Real.sqrt γ ∧
          ∀ (m : ℤ) (hm : n + 2 ≤ m),
            |Real.log ((structureFn M e' p m n hm).toReal /
                (structureFn M e' p (n + 2) n le_rfl).toReal) -
              growthExponent d p * height M.nu γ cstar m n| ≤
              C * p * Real.sqrt γ + C * growthExponent d p / h *
                min ((1 + R) * height M.nu γ cstar m n)
                  (height M.nu γ cstar m n + Real.log (1 + R) / 2)) ∧
        ∀ (N : ℤ) (hN : 2 ≤ N),
          AEMeasurable (X0 N) M.P.toMeasure ∧
          0 < inviscidStructureFn M e' p N hN ∧ inviscidStructureFn M e' p N hN < ⊤ ∧
          |Real.log (inviscidStructureFn M e' p N hN).toReal -
              γ * growthExponent d p * (N - 2) * Real.log 3| ≤
            C * p * Real.sqrt γ + C * h⁻¹ * γ * growthExponent d p * (N - 2)) ∧
      ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ0' : ℝ, 0 < γ0' ∧ γ0' ≤ γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0' →
        let h : ℝ := blockLength κ γ
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        let X : (m n : ℤ) → n + 2 ≤ m → (ℤ → ShellField d) → ℝ≥0∞ := fun m n hl ω ↦
          ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω)) e') ^ p)
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
        ∀ (m : ℤ) (hm : n + 2 ≤ m),
          AEMeasurable (X m n hm) M.P.toMeasure ∧
          0 < structureFn M e' p m n hm ∧ structureFn M e' p m n hm < ⊤ ∧
          0 < structureFn M e' p (n + 2) n le_rfl ∧ structureFn M e' p (n + 2) n le_rfl < ⊤ ∧
          |Real.log ((structureFn M e' p m n hm).toReal /
              (structureFn M e' p (n + 2) n le_rfl).toReal) -
            growthExponent d p * height M.nu γ cstar m n| ≤
            C * p * Real.sqrt γ + C * growthExponent d p * height M.nu γ cstar m n / h := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, C, Hstar, γ₁, hc, hC, hHstar, hγ₁, hγ₁', hG, hmol⟩ :=
    OrderOne.Clock.exists_structureFn_growth d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, hV⟩ := OrderOne.Validity.exists_structureFn_valid d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, hI⟩ := OrderOne.Inviscid.exists_abs_log_inviscidStructureFn_sub_le d hd cstar hcstar
  have hC4 : C ≤ 4 * C := by linarith only [hC]
  have hA (p : ℝ) (hp : 1 ≤ p) : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  refine ⟨c, 4 * C, Hstar, min γ₁ (min γ₂ γ₃), hc, by positivity, by positivity,
    lt_min hγ₁ (lt_min hγ₂ hγ₃), (min_le_left _ _).trans hγ₁', ?_, fun Cmol hCmol ↦ ?_⟩
  · intro γ hγ hle h M hM hrot p hp hpc e' he X X0
    obtain ⟨hle₁, hle₂, hle₃⟩ : γ ≤ γ₁ ∧ γ ≤ γ₂ ∧ γ ≤ γ₃ := by simpa only [le_min_iff] using hle
    obtain ⟨hh, -, hG⟩ := hG γ hγ hle₁
    have hh₀ : (0 : ℝ) < blockLength κ γ := by linarith only [hh, hHstar]
    have hp₀ : 0 < p := zero_lt_one.trans_le hp
    have hA := hA p hp
    obtain ⟨hV, hV0⟩ := hV γ hγ hle₂ M hM hrot e' he p hp₀
    refine ⟨fun R hR hRh n hρ ↦ ?_, fun N hN ↦ ⟨(hV0 N hN).1, (hV0 N hN).2.1, (hV0 N hN).2.2, ?_⟩⟩
    · obtain ⟨h₀, hg⟩ := (hG M hM hrot p hp hpc e' he).1 R hR hRh n hρ
      refine ⟨fun m hm ↦ hV m n hm, h₀.trans (by gcongr), fun m hm ↦ (hg m hm).2.2.trans ?_⟩
      have hH := gnsplit_height_nonneg (ν := M.nu) hγ hcstar.1 (show n ≤ m - 2 by omega)
      have hlog : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith only [hR])
      gcongr
    · have hN' : (0 : ℝ) ≤ N - 2 := by exact_mod_cast sub_nonneg.2 hN
      have hlim := hI γ hγ hle₃ M hM hrot e' he p hp₀ N hN (growthExponent d p) (2 * (C * p * Real.sqrt γ))
        (2 * (C * growthExponent d p / blockLength κ γ)) 1 one_pos fun ν hν hρ ↦ by
          obtain ⟨h₀, hg⟩ := (hG { M with nu := ν, nu_pos := hν } hM hrot p hp hpc e' he).1 1 zero_le_one
            (by linarith only [hh]) (-N) hρ
          obtain ⟨hpos₀, hfin₀, -⟩ := hg (-N + 2) le_rfl
          obtain ⟨hpos, hfin, hg⟩ := hg 0 (by omega)
          exact abs_log_sub_le_of_ratio (ENNReal.toReal_pos hpos.ne' hfin.ne)
            (ENNReal.toReal_pos hpos₀.ne' hfin₀.ne) (by positivity) h₀ hg
      have hlog3 : Real.log 3 ≤ 2 := by
        linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
      have hT : 0 ≤ C * (blockLength κ γ : ℝ)⁻¹ * γ * growthExponent d p * (N - 2) := by positivity
      have hT := mul_le_mul_of_nonneg_left hlog3 hT
      have hs : 0 ≤ C * p * Real.sqrt γ := by positivity
      rw [show γ * growthExponent d p * ((N : ℝ) - 2) * Real.log 3 =
        growthExponent d p * (γ * (N - 2) * Real.log 3) by ring]
      refine hlim.trans ?_
      rw [div_eq_mul_inv]
      linarith only [hT, hs]
  · obtain ⟨γ₄, hγ₄, -, hmol⟩ := hmol Cmol hCmol
    refine ⟨min γ₄ (min γ₁ (min γ₂ γ₃)), lt_min hγ₄ (lt_min hγ₁ (lt_min hγ₂ hγ₃)), min_le_right _ _, ?_⟩
    intro γ hγ hle h M hM hrot p hp hpc e' he X n hρ m hm
    obtain ⟨hle₄, hle₁, hle₂, -⟩ : γ ≤ γ₄ ∧ γ ≤ γ₁ ∧ γ ≤ γ₂ ∧ γ ≤ γ₃ := by
      simpa only [le_min_iff] using hle
    have hV := (hV γ hγ hle₂ M hM hrot e' he p (zero_lt_one.trans_le hp)).1
    refine ⟨(hV m n hm).1, (hV m n hm).2.1, (hV m n hm).2.2, (hV _ n le_rfl).2.1, (hV _ n le_rfl).2.2,
      ((hmol γ hγ hle₄).2 M hM hrot p hp hpc e' he n hρ m hm).trans ?_⟩
    have hA := hA p hp
    have hH := gnsplit_height_nonneg (ν := M.nu) hγ hcstar.1 (show n ≤ m - 2 by omega)
    have hh₀ : (0 : ℝ) < blockLength κ γ := by linarith only [(hG γ hγ hle₁).1, hHstar]
    gcongr

end

end ScalarMultifractal.Provider
