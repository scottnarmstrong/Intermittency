module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.Defs.matInner
public import IntermittentField.Block.Objects.Basic
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Frozen.second_order
import AnomalousScaling.Frozen.neZero_of_model
import IntermittentField.Block.Factors.Scales
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Block.Objects.Scales
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Block.Remainders.Sum
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.structureFn_eq_structureFunction

/-! # The remainders of the block (Theorem 4.3(4)) on AZ's objects

Both bounds of (4) for the objects `bkobjT`, `bkobjP`, `bkobjSig` (`sections/03-block.tex:72`): AZ's Theorem
3.14 at `p = q = 2` and `e' = e_α`, summed over `α` (`bkrem_sum_bounds`), with the directional structure
functions compared by Lemma 6.1(3).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `𝒮_2(m;n)` in the direction `e_α` is at most `d` times its value in any unit direction `e'`
(Lemma 6.1(3) at `p = 2`). -/
theorem bkrem_structureFn_single_le (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hR : IsRotationInvariant M) {n l : ℤ} (hl : n + 2 ≤ l) (e' : Vec d) (he' : vecNorm e' = 1)
    (α : Fin d) :
    structureFn M (Pi.single α 1) 2 l n hl ≤ ENNReal.ofReal d * structureFn M e' 2 l n hl := by
  have h1 := (columns_signedPerm_moment_bounds hd hcstar M hM hR hl (p := 2) le_rfl
    (Pi.single α 1) (bkrem_vecNorm_single α)).2.2.2
  have h2 := (columns_signedPerm_moment_bounds hd hcstar M hM hR hl (p := 2) le_rfl e' he').2.2.1
  refine h1.trans ?_
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hinv : ENNReal.ofReal d * ENNReal.ofReal ((d : ℝ) ^ (-(2 : ℝ) / 2)) = 1 := by
    rw [← ENNReal.ofReal_mul hd0.le, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
      mul_inv_cancel₀ hd0.ne', ENNReal.ofReal_one]
  calc _ = ENNReal.ofReal d * (ENNReal.ofReal ((d : ℝ) ^ (-(2 : ℝ) / 2)) * _) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ _ := by gcongr


/-- Theorem 4.3(4) on the AZ objects: both remainder bounds, with `T`, `P`, `Σ` the objects
`bkobjT`, `bkobjP`, `bkobjSig` (same constants pattern as `block_decomposition`). -/
theorem bkrem_remainders (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 →
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ nflat : ℤ, molecularRatio M.nu γ cstar (nflat + 2) ≤ R →
    ∀ m : ℤ, nflat + 2 + j₁ * blockLength κ γ ≤ m →
      haveI := neZero_of_model M
      let h := blockLength κ γ
      let L := m - h
      let L' := L - j₀ * h
      ∀ e' : Vec d, vecNorm e' = 1 →
        ∀ n : ℤ, nflat ≤ n → n + 2 + j₁ * h ≤ m → ∀ hn : n + 2 ≤ L',
          ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := n) (L' := L') (L := L) (m := m) fun i y ↦
              matInner (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω *
                    (1 + bkobjT M m L (latticePt n i.1.1) ω) -
                  cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                    bkobjP M m L L' (latticePt n i.1.1, latticePt n i.1.2) ω)
                (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω *
                    (1 + bkobjT M m L (latticePt n i.1.1) ω) -
                  cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                    bkobjP M m L L' (latticePt n i.1.1, latticePt n i.1.2) ω) +
              matInner (cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                    bkobjSig M m L L' (latticePt n i.1.1, latticePt n i.1.2) ω)
                (cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                    bkobjSig M m L L' (latticePt n i.1.1, latticePt n i.1.2) ω)) ∂M.P.toMeasure ≤
            ENNReal.ofReal (C * γ) * structureFn M e' 2 L' n hn ∧
          ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := n) (L' := L') (L := L) (m := m) fun i y ↦
              matInner (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
                  cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω *
                    (1 + bkobjT M m L (latticePt n i.1.1) ω) -
                  cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                    bkobjSig M m L L' (latticePt n i.1.1, latticePt n i.1.2) ω)
                (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
                  cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω *
                    (1 + bkobjT M m L (latticePt n i.1.1) ω) -
                  cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                    bkobjSig M m L L' (latticePt n i.1.1, latticePt n i.1.2) ω)) ∂M.P.toMeasure ≤
            ENNReal.ofReal (C * γ ^ 2) * structureFn M e' 2 L' n hn := by
  obtain ⟨cA, γhat, Hstar, hcA, hcA1, hγhat, hγhat1, hHstar, hAM⟩ :=
    bkobj_almostMonotone d hd cstar hcstar κ hκ
  obtain ⟨J₁, hso⟩ := second_order d hd cstar hcstar κ hκ
  refine ⟨Hstar, hHstar, J₁, fun J j₀ j₁ hJ₁ _ hj₀ hj₁ ↦ ?_⟩
  obtain ⟨C₀, c₀, hC₀, hc₀, hc₀1, hso⟩ := hso J j₀ j₁ hJ₁ hj₀ hj₁
  obtain ⟨γ₀, hγ₀, hγ₀1, hso⟩ := hso (min c₀ cA) (lt_min hc₀ hcA) (min_le_left _ _)
  obtain ⟨γ₁, hγ₁, hthr⟩ := bkfac_window hκ.1 (lt_min hc₀ hcA)
  refine ⟨4 * d ^ 2 * C₀ ^ 2, min (min γ₀ γhat) γ₁, lt_min (lt_min hγ₀ hγhat) hγ₁, ?_⟩
  intro R hR γ hγ hγle hH M hM hrot nflat hflat m hm
  have hγ₀le : γ ≤ γ₀ := hγle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγhatle : γ ≤ γhat := hγle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ₁le : γ ≤ γ₁ := hγle.trans (min_le_right _ _)
  have hh1 : 1 ≤ blockLength κ γ := by
    have : 1 ≤ Hstar * (1 + R) := by nlinarith
    exact_mod_cast this.trans hH
  have hrange := hthr γ hγ hγ₁le
  have hEq : blockLength κ M.gamma = blockLength κ γ := by rw [hM.1]
  have := neZero_of_model M
  intro h L L' e' he' n hnf hnm hn
  have hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m := by
    refine ⟨hn, ?_, by omega⟩
    have : 0 ≤ (j₀ : ℤ) * h := mul_nonneg (by positivity) (by omega)
    omega
  obtain ⟨r, b, hjb, hmb, hLb, hL'b⟩ := bkobj_residue (h := blockLength κ M.gamma) (j₀ := j₀)
    (by omega) (n := n) (m := m) (by rw [hEq]; exact hnm)
  have hLb' : L = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) := by
    rw [← hLb, hEq]
  have hL'b' : L' = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j₀) := by
    rw [← hL'b, hEq]
  have hp : 2 ≤ cA * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    hrange.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.rpow_nonneg (mul_nonneg hγ.le (by positivity)) _))
  have hbd (α : Fin d) := hso γ 2 ⟨hγ, hγ₀le, le_rfl, hrange⟩ M hM hrot n (Pi.single α 1)
    (Pi.single α 1) (bkrem_vecNorm_single α) (bkrem_vecNorm_single α) r b hjb
    (hAM R hR γ hγ hγhatle hH M hM hrot nflat hflat hp n hnf _ _ (bkrem_vecNorm_single α)
      (bkrem_vecNorm_single α) r (b - 1)) m L L' hmb hLb' hL'b' hs
  have hstruct (α : Fin d) : structureFunction M n (Pi.single α 1) (Pi.single α 1) 2 L' ≤
      ENNReal.ofReal d * structureFn M e' 2 L' n hn := by
    rw [← structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hγ₀le.trans hγ₀1⟩ M hM hrot n
      (Pi.single α 1) (Pi.single α 1) (bkrem_vecNorm_single α) (bkrem_vecNorm_single α) 2 le_rfl L' hn]
    exact bkrem_structureFn_single_le hd hcstar M hM hrot hn e' he' α
  obtain ⟨hb1, hb2⟩ := bkrem_sum_bounds M hs
    (Y := fun _ ↦ ENNReal.ofReal ((C₀ * Real.sqrt (2 * γ)) ^ (2 : ℝ)) *
      (ENNReal.ofReal d * structureFn M e' 2 L' n hn))
    (Y' := fun _ ↦ ENNReal.ofReal ((C₀ * 2 * γ) ^ (2 : ℝ)) *
      (ENNReal.ofReal d * structureFn M e' 2 L' n hn))
    (fun α ↦ ((hbd α).1 2 le_rfl le_rfl).trans (by gcongr; exact hstruct α))
    (fun α ↦ by
      refine ((hbd α).2).trans ?_
      gcongr
      exact hstruct α)
  have hT (i : pairIndex d n L' L m) : bkobjT M m L (latticePt n i.1.1) = blockFresh M hs i :=
    bkobj_eq_blockFresh M hs i
  have hP (i : pairIndex d n L' L m) :
      bkobjP M m L L' (latticePt n i.1.1, latticePt n i.1.2) = laggedFactor M hs i :=
    bkobj_eq_laggedFactor M hs i
  have hS (i : pairIndex d n L' L m) :
      bkobjSig M m L L' (latticePt n i.1.1, latticePt n i.1.2) = coarseSlope M hs i :=
    bkobj_eq_coarseSlope M hs i
  have hC (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :
      cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω = childCell M hs y ω := by
    unfold childCell
    exact cubeMatrix_eq_cellMatrix _ _ _ ω
  have hG (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :
      cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω = grandCell M hs y ω := by
    unfold grandCell
    exact cubeMatrix_eq_cellMatrix _ _ _ ω
  have hQ (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :
      cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω = parentCell M hs y ω := by
    unfold parentCell
    rw [← TwoLevel.latticePt_zero n]
    exact cubeMatrix_eq_cellMatrix _ _ _ ω
  simp only [hT, hP, hS, hC, hG, hQ]
  have hsum (K : ℝ) (hK : 0 ≤ K) : ∑ _α : Fin d, ENNReal.ofReal K *
      (ENNReal.ofReal d * structureFn M e' 2 L' n hn) =
      ENNReal.ofReal (d * K * d) * structureFn M e' 2 L' n hn := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    ring
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdd : (0 : ℝ) ≤ d ^ 2 * C₀ ^ 2 * γ := by positivity
  refine ⟨hb1.trans ?_, hb2.trans ?_⟩
  · rw [hsum _ (by positivity)]
    gcongr ENNReal.ofReal ?_ * _
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  · rw [hsum _ (by positivity)]
    gcongr ENNReal.ofReal ?_ * _
    rw [Real.rpow_two]
    nlinarith [mul_nonneg hdd hγ.le]
end IntermittentField
