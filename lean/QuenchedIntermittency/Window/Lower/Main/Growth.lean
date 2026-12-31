module

public import QuenchedIntermittency.Window.Lower.Main.Law
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Weighted.Defs.Observables
public import IntermittentField.Frozen.Defs.structureFn
public import Mathlib.MeasureTheory.Function.L2Space
import IntermittentField.Exponents.Second.Step
import QuenchedIntermittency.Ext.Window.Growth
import QuenchedIntermittency.Window.Lower.Main.Maximal
import QuenchedIntermittency.Window.Lower.Main.Moments

/-! # The moments of the local observables in Proposition 6.3, from the order one

The growth premises of the estimates in `Moments` and `Maximal` are discharged by
`qwindow_almostMonotone`. The loss `d^{-2p}` of the mean covers the losses `d^{-p/2}` at `p ≥ 2`
and `d^{-2}` below two (*The multifractal structure*, `06-pressure.tex:158` (iii)). -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Window

/-- The common mean, the second moment and the Chebyshev bound of the local averages `Z_v`, at every order `p ≥ 1`
of the range. -/
theorem qiwinlowB_local_moments_of_one_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
        IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ (lp : ℤ) (hn : n ≤ lp) (e' ζ : Vec d), Book.Ch02.vecNorm e' = 1 → Book.Ch02.vecNorm ζ = 1 →
      let S := (structureFn M e' p (lp + 2) n (by omega)).toReal
      let a := ∫ ω, spatialAvg M p (lp + 2) n (by omega) ζ ω ∂M.P.toMeasure
      let Z := fun z ω ↦ lowCellMoment M.nu_pos (lp + 2) (latticePt lp z) n p
        (cube (latticePt lp z) lp) ω ζ
      0 < S ∧ (d : ℝ) ^ (-(2 * p)) * S ≤ a ∧
      (∀ z : Fin d → ℤ, MemLp (Z z) 2 M.P.toMeasure ∧
        (∫ ω, Z z ω ∂M.P.toMeasure) = a ∧
        (∫ ω, (Z z ω) ^ 2 ∂M.P.toMeasure) ≤ C ^ p * S ^ 2) ∧
      ∀ l : ℤ, lp ≤ l - 5 → 40 * qiwinlowA_radius d ≤ 3 ^ (l - 5 - lp).toNat →
        ∀ zQ uJ : Fin d → ℤ,
          let V := qiwinlowA_points l lp zQ uJ
          M.P.toMeasure {ω | cellAvg V (fun z ↦ Z z ω) < a / 2} ≤
            ENNReal.ofReal (4 * ((d : ℝ) * ((d : ℝ) ^ 3 * C)) ^ p / V.ncard) := by
  obtain ⟨C, c, hC, hc, -, H⟩ := qiwinlowB_local_moments_of_growth d hd cstar hcstar κ hκ
  obtain ⟨c', hc', hc'₁, H⟩ := qwindow_discharge_growth d hd hcstar hκ hc H
    fun hG _ u hu r b ↦ qwindow_almostMonotone_mono (by norm_num) (hG u hu r b)
  refine ⟨C, c', hC, hc', hc'₁, fun R hR ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hγ₀', H⟩ := H R hR
  refine ⟨γ₀, hγ₀, hγ₀', ?_⟩
  intro γ hγ hle M hM hrot p hp hpc n hmol lp hn e' ζ he' hζ
  have G := H γ hγ hle M hM hrot p hp hpc n hmol lp hn e' ζ he' hζ
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd₀ : (0 : ℝ) ≤ d := zero_le_one.trans hd₁
  have hq : (if p < 2 then 2 else p / 2) ≤ 2 * p := by split_ifs <;> linarith only [hp]
  generalize (if p < 2 then 2 else p / 2) = q at G hq
  obtain ⟨hS, hmean, hmom, htail⟩ := G
  refine ⟨hS, (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hd₁
    (neg_le_neg hq)) hS.le).trans hmean, hmom, fun l hl hbig zQ uJ ↦ (htail l hl hbig zQ uJ).trans ?_⟩
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [show (d : ℝ) * ((d : ℝ) ^ 3 * C) = (d : ℝ) ^ (4 : ℝ) * C by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hd₀]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hd₁ (by linarith only [hq])) (by positivity)) (by norm_num)

/-- The coordinate maximal sum at one scale and its Markov bound, at every order `p ≥ 1` of the range. -/
theorem qiwinlowB_maximal_sum_of_one_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ Cδ c C : ℝ, 1 ≤ Cδ ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
        IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ (s : ℤ) (hs : n + 2 ≤ s) (top : ℤ), s ≤ top →
      let B := (d : ℝ≥0∞) * ENNReal.ofReal (C ^ p) * structureFn M e' p s n hs
      let F (v : Window d) (ω : ℤ → ShellField d) :=
        ∑ i : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p top v ω
      (∀ v : Window d, v.scale = s → (∫⁻ ω, F v ω ∂M.P.toMeasure) ≤ B) ∧
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Window d), (∀ j, (v j).scale = s) →
        ∀ {η : ℝ≥0∞}, η ≠ 0 → η ≠ ⊤ →
          M.P.toMeasure {ω | B / η < (∑ j, F (v j) ω) / Fintype.card ι} ≤ η := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨Cδ, c, C, hCδ, hc, -, hC, H⟩ := qiwinlowB_maximal_sum_of_growth d hd cstar hcstar κ hκ
  obtain ⟨c', hc', hc'₁, H⟩ := qwindow_discharge_growth d hd hcstar hκ hc H fun hG i ↦ hG _ (extwo_vecNorm_single i)
  exact ⟨Cδ, c', C, hCδ, hc', hc'₁, hC, H⟩

end QuenchedIntermittency.Window
