module

public import AnomalousScaling.Ext.Second.Range
public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Interfaces.WeightedMoments
public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
public import AnomalousScaling.SecondOrder.Chain1.Geometry
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.SecondOrder.Slopes.Joint.Bounds
import AnomalousScaling.SecondOrder.Slopes.Lemma
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.SecondOrder.Chain1.Weight

/-!
# The coarse-slope moments on a chain grandchild

Use Lemma (l.so.slopes) on the unrotated parent window in Step 2 and
Step 3 of AZ `sections/11-second-order.tex:198-247`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.TwoLevel AnomalousScaling.FirstOrder
open AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- On the cells of the grandchild `i`, the chain slope is the slope of one pair `i₀` in the parent
window translated by `3^n w`, and the grandchild of `i₀` is centred at `3^n (i.2 - w)`. -/
theorem so_chain_slope_window {d : ℕ} (M : ABKModel d) {n k₀ k l m : ℤ}
    (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (i : pairIndex d n k₀ k m) :
    let w := soCentre n l i.1.2
    let i₀ := so_chain_pair n k₀ k l hs i.1.2
    w + i₀.1.2 = i.1.2 ∧
      ∀ y : pairCells d n k₀ i.1, so_chain_slope M hs y.1 = windowSlope M hs 1 (latticePt n w) i₀ := by
  intro w i₀
  let y₀ : pairCells d n k₀ i.1 := ⟨i.1.2, by
    change i.1.2 - i.1.2 ∈ cellIndex d n (k₀ - 2)
    simpa only [sub_self] using so_zero_mem_cellIndex (d := d) n (k₀ - 2)⟩
  have H₀ := so_chain_grandchild_centres hs i y₀
  refine ⟨?_, fun y ↦ ?_⟩
  · change w + (soCentre n k₀ y₀ - w) = i.1.2
    rw [add_sub_cancel, H₀.1]
  · have H := so_chain_grandchild_centres hs i y
    have hi : so_chain_pair n k₀ k l hs y.1 = i₀ := by
      apply Subtype.ext
      change (soCentre n k y.1 - soCentre n l y.1, soCentre n k₀ y.1 - soCentre n l y.1) =
        (soCentre n k y₀ - w, soCentre n k₀ y₀ - w)
      rw [H.1, H.2.1, H.2.2, H₀.1, H₀.2.1]
    funext ω
    rw [so_chain_slope, H.2.2, hi]

/-- Apply the coarse-slope lemma to each grandchild after translating the parent centre. -/
theorem so_chain_slope_moments_of_order (a : ℝ) (ha : 1 ≤ a) (hB : Interfaces.TwoLevelBFrom a)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ Second.orderRange a κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (a : ℕ), AlmostMonotone M n e e' p κ r 2 a →
    ∀ {k₀ k l m : ℤ} (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ (j + 3 * J + 3) 0 k₀ k l),
    k₀ = residueScale n (blockLength κ M.gamma) r a →
    k₀ + J * blockLength κ M.gamma ≤ k →
    ∀ i : pairIndex d n k₀ k m,
    ∃ Z : (ℤ → ShellField d) → ℝ≥0∞,
      Measurable[sigmaLE M k₀ Set.univ] Z ∧
      (∀ ω, 1 ≤ Z ω) ∧ (∀ᵐ ω ∂completedLaw M, Z ω < ⊤) ∧
      (∀ y : pairCells d n k₀ i.1, ∀ q : ℝ, 1 ≤ q → q ≤ p → ∀ᵐ ω ∂completedLaw M,
        @foCondNorm _ (completedSigma M) (sigmaLE M k₀ Set.univ) (completedLaw M) (4 * q)
          (fun η ↦ ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs.order y.1 η))) ω ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ)) * Z ω) ∧
      (∫⁻ ω, Z ω ^ (2 * p) * ENNReal.ofReal
        (cellAvg _ (fun y : pairCells d n k₀ i.1 ↦ vecNorm (soEta M hs.order.1 e' y.1 ω) ^ p))
          ∂completedLaw M) ≤ ENNReal.ofReal (C ^ (2 * p)) * structureFunction M n e e' p k₀ := by
  obtain ⟨J₁, H⟩ := so_slopes_of_order a ha hB d hd cstar κ hcstar hκ
  refine ⟨J₁, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, H⟩ := H J j J₀ hJ hj hJ₀
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot n e e' he he' r a hH k₀ k l m hs hres hgap i
  obtain ⟨hcentre, hslope⟩ := so_chain_slope_window M hs.order i
  obtain ⟨Z, hZm, hZ₁, hZfin, hcond, hw⟩ :=
    H γ p hr M hM hrot n e e' he he' r a hH k₀ k l hs hres hgap
      (so_chain_pair n k₀ k l hs.order i.1.2) (soCentre n l i.1.2)
  refine ⟨Z, hZm, hZ₁, hZfin, fun y q hq hqp ↦ ?_, ?_⟩
  · simpa only [hslope y] using hcond q hq hqp
  · rw [hcentre] at hw
    have hi : ∀ j, (3 : ℤ) ^ (k₀ - 2 - n).toNat ∣ i.1.2 j :=
      so_dvd_grandCentre hs.order.2.1 i
    change (∫⁻ ω, Z ω ^ (2 * p) * ENNReal.ofReal
      (cellAvg (pairCells d n k₀ (i.1.2, i.1.2))
        (fun y ↦ vecNorm (soEta M hs.order.1 e' y.1 ω) ^ p)) ∂completedLaw M) ≤ _
    simp_rw [so_eta_window_average M hs.order.1 i.1.2 hi e' p]
    exact hw

/-- Apply the coarse-slope lemma to each grandchild after translating the parent centre. -/
theorem so_chain_slope_moments_of_if (hB : Interfaces.TwoLevelBStmt)
    (hMb : Interfaces.WeightedMomentsBStmt) (hMc : Interfaces.WeightedMomentsCStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (a : ℕ), AlmostMonotone M n e e' p κ r 2 a →
    ∀ {k₀ k l m : ℤ} (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ (j + 3 * J + 3) 0 k₀ k l),
    k₀ = residueScale n (blockLength κ M.gamma) r a →
    k₀ + J * blockLength κ M.gamma ≤ k →
    ∀ i : pairIndex d n k₀ k m,
    ∃ Z : (ℤ → ShellField d) → ℝ≥0∞,
      Measurable[sigmaLE M k₀ Set.univ] Z ∧
      (∀ ω, 1 ≤ Z ω) ∧ (∀ᵐ ω ∂completedLaw M, Z ω < ⊤) ∧
      (∀ y : pairCells d n k₀ i.1, ∀ q : ℝ, 1 ≤ q → q ≤ p → ∀ᵐ ω ∂completedLaw M,
        @foCondNorm _ (completedSigma M) (sigmaLE M k₀ Set.univ) (completedLaw M) (4 * q)
          (fun η ↦ ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs.order y.1 η))) ω ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ)) * Z ω) ∧
      (∫⁻ ω, Z ω ^ (2 * p) * ENNReal.ofReal
        (cellAvg _ (fun y : pairCells d n k₀ i.1 ↦ vecNorm (soEta M hs.order.1 e' y.1 ω) ^ p))
          ∂completedLaw M) ≤ ENNReal.ofReal (C ^ (2 * p)) * structureFunction M n e e' p k₀ := by
  have _ := And.intro hMb hMc
  exact so_chain_slope_moments_of_order 2 (by norm_num) hB d hd cstar κ hcstar hκ


end AnomalousScaling.SecondOrder
