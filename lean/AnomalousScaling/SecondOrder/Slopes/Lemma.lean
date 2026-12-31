module

public import AnomalousScaling.Ext.Second.Range
public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Interfaces.WeightedMoments
public import AnomalousScaling.TwoLevel.Window.Objects
public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
import AnomalousScaling.SecondOrder.Slopes.Joint.Bounds

/-!
# The coarse slope: AZ Lemma 11.2

The cell-moment estimate is the corresponding clause of the joint weighted
estimate in `Slopes.Joint.Bounds`. The order-two case recovers the admissible
range of Lemma 11.2.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.Weighted AnomalousScaling.FirstOrder
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.SecondOrder

/-- **`l.so.slopes`** (`11:53-62`), with (e.so.cond) and (e.so.weight). The grandchild of the
pair `i` has scale `L' = l = m_a`, the child scale `L ≥ l + J h`; `w = 0` is the configuration
itself, and a general `w` replaces its parent by the unrotated window of the same scale centred
at `3^n w`. -/
theorem so_slopes_of_order (a : ℝ) (ha : 1 ≤ a) (hB : AnomalousScaling.Interfaces.TwoLevelBFrom a) :
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ Second.orderRange a κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (a : ℕ), AlmostMonotone M n e e' p κ r 2 a →
    ∀ (L' L m : ℤ)
      (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ (j + 3 * J + 3) 0 L' L m),
      L' = residueScale n (blockLength κ M.gamma) r a →
      L' + J * blockLength κ M.gamma ≤ L →
    ∀ (i : pairIndex d n L' L m) (w : Fin d → ℤ),
    ∃ Z : (ℤ → ShellField d) → ℝ≥0∞,
      Measurable[sigmaLE M L' Set.univ] Z ∧ (∀ ω, 1 ≤ Z ω) ∧
      (∀ᵐ ω ∂completedLaw M, Z ω < ⊤) ∧
      (∀ q : ℝ, 1 ≤ q → q ≤ p → ∀ᵐ ω ∂completedLaw M,
        @foCondNorm _ (completedSigma M) (sigmaLE M L' Set.univ) (completedLaw M) (4 * q)
            (fun η ↦ ENNReal.ofReal
              (matrixOperatorNorm (windowSlope M hs.order 1 (latticePt n w) i η))) ω ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ)) * Z ω) ∧
      ∫⁻ ω, Z ω ^ (2 * p) *
          ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hs.order.1 (w + i.1.2) e' p ω)
          ∂completedLaw M ≤
        ENNReal.ofReal (C ^ (2 * p)) * structureFunction M n e e' p L' := by
  intro d _ hd cstar κ hcstar hκ
  obtain ⟨Cδ₀, -, J₁, hJ₁⟩ := so_slopes_joint_of_order a ha hB d hd cstar κ hcstar hκ
  refine ⟨J₁, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, H⟩ := hJ₁ Cδ₀ le_rfl J j J₀ hJ hj hJ₀
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hp M hM hrot n e e' he he' r a hmono L' L m hs hL' hJL i w
  obtain ⟨Z, hZm, hZ1, hZfin, hcond, hcell, -, -⟩ :=
    H γ p hp M hM hrot n e e' he he' r a hmono L' L m hs hL' hJL i w
  exact ⟨Z, hZm, hZ1, hZfin, hcond, hcell⟩

/-- **`l.so.slopes`** (`11:53-62`), with (e.so.cond) and (e.so.weight). The grandchild of the
pair `i` has scale `L' = l = m_a`, the child scale `L ≥ l + J h`; `w = 0` is the configuration
itself, and a general `w` replaces its parent by the unrotated window of the same scale centred
at `3^n w`. -/
theorem so_slopes_of_if (hB : AnomalousScaling.Interfaces.TwoLevelBStmt)
    (hMb : AnomalousScaling.Interfaces.WeightedMomentsBStmt) (hMc : AnomalousScaling.Interfaces.WeightedMomentsCStmt) :
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (a : ℕ), AlmostMonotone M n e e' p κ r 2 a →
    ∀ (L' L m : ℤ)
      (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ (j + 3 * J + 3) 0 L' L m),
      L' = residueScale n (blockLength κ M.gamma) r a →
      L' + J * blockLength κ M.gamma ≤ L →
    ∀ (i : pairIndex d n L' L m) (w : Fin d → ℤ),
    ∃ Z : (ℤ → ShellField d) → ℝ≥0∞,
      Measurable[sigmaLE M L' Set.univ] Z ∧ (∀ ω, 1 ≤ Z ω) ∧
      (∀ᵐ ω ∂completedLaw M, Z ω < ⊤) ∧
      (∀ q : ℝ, 1 ≤ q → q ≤ p → ∀ᵐ ω ∂completedLaw M,
        @foCondNorm _ (completedSigma M) (sigmaLE M L' Set.univ) (completedLaw M) (4 * q)
            (fun η ↦ ENNReal.ofReal
              (matrixOperatorNorm (windowSlope M hs.order 1 (latticePt n w) i η))) ω ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ)) * Z ω) ∧
      ∫⁻ ω, Z ω ^ (2 * p) *
          ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hs.order.1 (w + i.1.2) e' p ω)
          ∂completedLaw M ≤
        ENNReal.ofReal (C ^ (2 * p)) * structureFunction M n e e' p L' := by
  have _ := And.intro hMb hMc
  exact so_slopes_of_order 2 (by norm_num) hB


end AnomalousScaling.SecondOrder
