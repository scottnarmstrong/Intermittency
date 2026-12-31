module

import AnomalousScaling.Weighted.Moments.Bounds
public import AnomalousScaling.Ext.Second.Range
public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Weighted.Defs.Window
import AnomalousScaling.SecondOrder.Chain1.Grandchild
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.Weighted.Discharge.Main
import AnomalousScaling.Weighted.Moments.Normalization
import AnomalousScaling.Prelim.RegAB.Triple

/-!
# Weighted (p)-moment of the chain defect on a grandchild

The single-window estimate in Step 1, AZ `sections/11-second-order.tex:205-207`.
Theorem 9.2(c) supplies the expansion of the product with the higher-shell weight.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- Step 1 at the exponent (p) on a grandchild, for a weight from shells above it. -/
theorem so_grandchild_p_moment_of_order (a : ℝ) (ha : 1 ≤ a) (hC : Interfaces.TwoLevelCFrom a)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (J₀ Nstar : ℕ) (hNstar : 1 ≤ Nstar) :
    ∃ (D : ℕ) (C c₀ : ℝ), 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ Second.orderRange a κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), AlmostMonotone M n e e' p κ r 2 b →
    ∀ (k₀ k l : ℤ) (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ Nstar 0 k₀ k l),
    k₀ = residueScale n (blockLength κ M.gamma) r b →
    ∀ (i : pairIndex d n k₀ k l)
      (V : Window d), V.scale = k₀ → (V.rot : Mat d) = 1 → V.centre = latticePt n i.1.2 →
    ∀ (T : Finset ℤ), IsAdapted n (blockLength κ M.gamma).toNat r b T →
      IsRoot (blockLength κ M.gamma).toNat Nstar V k T →
    ∀ (X : (ℤ → ShellField d) → ℝ≥0∞), Measurable[sigmaGT M k₀] X →
      (∫⁻ ω, X ω ^ p * ENNReal.ofReal ((∑ᶠ y : pairCells d n k₀ i.1,
        vecNorm (matVecMul (matTranspose (remainderW M hs.order y ω)) e') ^ p) /
          Nat.card (pairCells d n k₀ i.1)) ∂completedLaw M) ≤
        (ENNReal.ofReal (C * p * γ) *
          eLpNorm X (ENNReal.ofReal (2 * (16 * ((D : ℝ) + 3)) * p)) (completedLaw M)) ^ p *
            structureFunction M n e e' p k₀ := by
  obtain ⟨Cδ, cb, hCδ, hcb, hB⟩ := t_wt_moments_b_of_one_le d hd cstar κ hcstar hκ
  let sf : ℝ := (128 * (Nstar : ℝ))⁻¹
  let s₀ : ℝ := min (1 / 32) (sf / 8) / 2
  have hsf : 0 < sf := by
    have : (0 : ℝ) < Nstar := Nat.cast_pos.2 (by omega)
    dsimp [sf]
    positivity
  have hmin : 0 < min (1 / 32) (sf / 8) := lt_min (by norm_num) (by linarith only [hsf])
  have hs₀ : 0 < s₀ := half_pos hmin
  have hs₀' : s₀ < min (1 / 32) (sf / 8) := half_lt_self hmin
  obtain ⟨ε₀, δcnt, CX, hε, hδ, hCX, hreg⟩ := Prelim.exists_isRegularityTriple d hd hcstar.1
  obtain ⟨EB, HB⟩ := hB Cδ le_rfl cb ⟨hcb.1, le_rfl⟩ ε₀ δcnt CX hε hδ hCX
    Nstar 32 s₀ hNstar ⟨hs₀, hs₀'.le.trans (min_le_left _ _)⟩
  obtain ⟨EC, HC⟩ := hC d hd cstar κ hcstar hκ Cδ hCδ cb hcb ε₀ δcnt CX hε hδ hCX hreg
    J₀ Nstar 32 sf s₀ le_rfl hsf le_rfl hs₀ hs₀'
  let Estar := max EB EC
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((Estar + max 1 (20 * Real.log 3 / κ)) / (s₀ * Real.log 3))
    (4 * max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2)))
  have hN₁ : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 := by
    rw [mul_assoc, ← div_lt_iff₀ (mul_pos hs₀ hlog)]
    exact (le_max_left _ _).trans_lt hN
  have hN₂ : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 := by
    linarith only [(le_max_right _ _).trans_lt hN]
  let D := 2 ^ 12 * N
  obtain ⟨CtB, _, HB⟩ := HB Estar N D (le_max_left _ _) hN₁ hN₂ le_rfl
  obtain ⟨CtC, _, HC⟩ := HC Estar N D (le_max_right _ _) hN₁ hN₂ le_rfl
  let Ct := max CtB CtC
  obtain ⟨CB, cB, hCB, hcB, HB⟩ := HB Ct (le_max_left _ _)
  obtain ⟨CC, cC, hCC, hcC, HC⟩ := HC Ct (le_max_right _ _)
  let C := (d : ℝ) ^ (2 : ℕ) * CB ^ (2 : ℕ) * CC
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hC₁ : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd₁) (one_le_pow₀ hCB)) hCC
  refine ⟨D, C, min cB cC, hC₁, ⟨lt_min hcB.1 hcC.1, (min_le_left _ _).trans hcB.2⟩, ?_⟩
  intro c hc
  obtain ⟨gB, hgB, HB⟩ := HB c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨gC, hgC, HC⟩ := HC c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩
  refine ⟨min gB gC, ⟨lt_min hgB.1 hgC.1, (min_le_left _ _).trans hgB.2⟩, ?_⟩
  intro γ p hr M hM hrot n e e' he he' r b hmono k₀ k l hs hk₀ i V hV hrotV hcentre T hT hroot X hX
  have hp1 : 1 ≤ p := ha.trans hr.2.2.1
  have hrB : (γ, p) ∈ pressureRange κ c gB := ⟨hr.1, hr.2.1.trans (min_le_left _ _), hp1, hr.2.2.2⟩
  have hrC : (γ, p) ∈ Second.orderRange a κ c gC := ⟨hr.1, hr.2.1.trans (min_le_right _ _), hr.2.2⟩
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have he₀ : e' ≠ 0 := by
    intro hz
    rw [hz, show vecNorm (0 : Vec d) = 0 from norm_zero] at he'
    exact zero_ne_one he'
  let q := ENNReal.ofReal (16 * ((D : ℝ) + 3) * p)
  let q₂ := ENNReal.ofReal (2 * (16 * ((D : ℝ) + 3)) * p)
  let S ω := maximalObservable (sigmaBar M) Cδ n e' p V (coeffField M.nu V.scale ω)
  obtain ⟨-, Y, hY, hsize⟩ := HC γ p hrC M hM hrot n 0 k₀ k l hs i
  have hXV : Measurable[sigmaGT M k₀] X := hX
  obtain ⟨-, ι, _, E, hEa, -, hEn⟩ := (hY V T hrotV hcentre hV hroot).2 X hXV
  have hEn' := hEn q
  dsimp only at hEn'
  rw [ite_eq_left (show q = ENNReal.ofReal (16 * ((D : ℝ) + 3) * p) from rfl)] at hEn'
  change E.norm CX _ q ≤ ENNReal.ofReal (CC * p * γ) * eLpNorm X q₂ (completedLaw M) at hEn'
  obtain ⟨⟨-, hS⟩, hweighted⟩ := HB γ p hrB M hM hrot n e e' he he' r b 2
    (by constructor <;> norm_num) hmono V (hV.trans hk₀)
  obtain ⟨_, _, hnorm⟩ := exists_normalization_bounds d
  have hS' : (∫⁻ ω, S ω ∂M.P.toMeasure) ≤
      ENNReal.ofReal CB ^ p * structureFunction M n e e' p k₀ := by
    rw [← hV]
    refine hS.trans (mul_le_mul' ?_ le_rfl)
    rw [ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hCB) hp.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
      (hnorm he' hp1).2)
  have hD₁ : (1 : ℝ≥0∞) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdPow : (d : ℝ≥0∞) ^ (p + 1) ≤ ((d : ℝ≥0∞) ^ (2 : ℕ)) ^ p := by
    rw [← ENNReal.rpow_natCast_mul]
    exact ENNReal.rpow_le_rpow_of_exponent_le hD₁ (by push_cast; linarith only [hp1])
  have hdt : (d : ℝ≥0∞) ^ (p + 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top _)
  calc
    _ ≤ ∫⁻ ω, (d : ℝ≥0∞) ^ (p + 1) * ((X ω * Y ω) ^ p * S ω) ∂completedLaw M := by
      refine lintegral_mono_ae ?_
      filter_upwards [so_ae_completedLaw M hsize] with ω hw
      calc
        _ ≤ X ω ^ p * ((d : ℝ≥0∞) ^ (p + 1) * (Y ω ^ p * S ω)) :=
          mul_le_mul' le_rfl (so_grandchild_cellMoment_le M hs.order i V hrotV hcentre hV e' he₀ hp Cδ ω (Y ω) hw)
        _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]; ac_rfl
    _ ≤ ((d : ℝ≥0∞) ^ (2 : ℕ)) ^ p *
          ((ENNReal.ofReal CB * (ENNReal.ofReal (CC * p * γ) * eLpNorm X q₂ (completedLaw M))) ^ p *
            (ENNReal.ofReal CB ^ p * structureFunction M n e e' p k₀)) := by
      rw [lintegral_const_mul' _ _ hdt]
      refine mul_le_mul' hdPow ((hweighted T k hT hroot ι _ E hEa).trans ?_)
      exact mul_le_mul' (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hEn') hp.le) hS'
    _ = _ := by
      change _ = (ENNReal.ofReal (C * p * γ) * eLpNorm X q₂ (completedLaw M)) ^ p *
        structureFunction M n e e' p k₀
      have hCB₀ := zero_le_one.trans hCB
      have hCC₀ := zero_le_one.trans hCC
      have hcoef : ENNReal.ofReal (C * p * γ) =
          (d : ℝ≥0∞) ^ (2 : ℕ) * ENNReal.ofReal CB ^ (2 : ℕ) * ENNReal.ofReal (CC * p * γ) := by
        dsimp only [C]
        rw [show (d : ℝ) ^ (2 : ℕ) * CB ^ (2 : ℕ) * CC * p * γ =
          (d : ℝ) ^ (2 : ℕ) * CB ^ (2 : ℕ) * (CC * p * γ) by ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow hCB₀, ENNReal.ofReal_natCast]
      rw [hcoef]
      simp only [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hp.le, pow_two]
      ac_rfl

/-- Step 1 at the exponent (p) on a grandchild, for a weight from shells above it. -/
theorem so_grandchild_p_moment_of_if (hC : AnomalousScaling.Interfaces.TwoLevelCStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (J₀ Nstar : ℕ) (hNstar : 1 ≤ Nstar) :
    ∃ (D : ℕ) (C c₀ : ℝ), 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), AlmostMonotone M n e e' p κ r 2 b →
    ∀ (k₀ k l : ℤ) (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ Nstar 0 k₀ k l),
    k₀ = residueScale n (blockLength κ M.gamma) r b →
    ∀ (i : pairIndex d n k₀ k l)
      (V : Window d), V.scale = k₀ → (V.rot : Mat d) = 1 → V.centre = latticePt n i.1.2 →
    ∀ (T : Finset ℤ), IsAdapted n (blockLength κ M.gamma).toNat r b T →
      IsRoot (blockLength κ M.gamma).toNat Nstar V k T →
    ∀ (X : (ℤ → ShellField d) → ℝ≥0∞), Measurable[sigmaGT M k₀] X →
      (∫⁻ ω, X ω ^ p * ENNReal.ofReal ((∑ᶠ y : pairCells d n k₀ i.1,
        vecNorm (matVecMul (matTranspose (remainderW M hs.order y ω)) e') ^ p) /
          Nat.card (pairCells d n k₀ i.1)) ∂completedLaw M) ≤
        (ENNReal.ofReal (C * p * γ) *
          eLpNorm X (ENNReal.ofReal (2 * (16 * ((D : ℝ) + 3)) * p)) (completedLaw M)) ^ p *
            structureFunction M n e e' p k₀ := by
  exact so_grandchild_p_moment_of_order 2 (by norm_num) hC d hd cstar κ hcstar hκ J₀ Nstar hNstar


end AnomalousScaling.SecondOrder
