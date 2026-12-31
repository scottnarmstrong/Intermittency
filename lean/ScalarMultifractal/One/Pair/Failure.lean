module

public import ScalarMultifractal.One.Pair.FailCount
public import ScalarMultifractal.One.Pair.Passage
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Inviscid.Cells.Mean
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import ScalarMultifractal.One.Pair.Partition

/-! # A failure at zero viscosity is a failure at small viscosities (Section 14.1, Step 2)

Source: `sections/14b-one.tex:103-137`. On the event `Ω_0` a block of a chain in `A_*` which is inner, is not
light and has its normalized measure outside `F_S` is not successful at `ν_n` for all large `n`. -/

public section

open MeasureTheory Filter Topology Set Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Pair

open Blocks

variable {d : ℕ}

/-- A block which is not light satisfies the density condition. -/
theorem density_of_not_isLight {τ : Measure (Vec d)} [IsFiniteMeasure τ]
    (hτ : ∀ (n : ℤ) (z : Fin d → ℤ), τ (frontier (cube (latticePt n z) n)) = 0) {A : ℝ} (hA : 0 ≤ A)
    {n m : ℤ} {x : Vec d} (h : ¬ IsLight (ENNReal.ofReal A) τ n m x) :
    τ.real (cube (latticePt n (cellOf n x)) n) * (volume (cube (latticePt m (cellOf m x)) m)).toReal ≤
      A * (volume (cube (latticePt n (cellOf n x)) n)).toReal *
        τ.real (cube (latticePt m (cellOf m x)) m) := by
  rw [IsLight, not_lt, measure_halfCell hτ, measure_halfCell hτ, measure_halfCell volume_frontier_cube,
    measure_halfCell volume_frontier_cube] at h
  have hv (k : ℤ) (z : Fin d → ℤ) : volume (cube (latticePt k z : Vec d) k) ≠ ⊤ := by
    rw [← measure_halfCell volume_frontier_cube, volume_halfCell]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hv _ _))
    (measure_ne_top _ _)) h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA, measureReal_def] using h'

/-- Almost every point has cells of positive mass at all scales. -/
theorem ae_measure_cube_ne_zero {τ : Measure (Vec d)}
    (hτ : ∀ (n : ℤ) (z : Fin d → ℤ), τ (frontier (cube (latticePt n z) n)) = 0) :
    ∀ᵐ x ∂τ, ∀ m : ℤ, τ (cube (latticePt m (cellOf m x)) m) ≠ 0 := by
  have h : ∀ᵐ x ∂τ, ∀ (m : ℤ) (z : Fin d → ℤ), τ (halfCell m z) = 0 → x ∉ halfCell m z :=
    ae_all_iff.2 fun m ↦ ae_all_iff.2 fun z ↦ by
      by_cases h : τ (halfCell m z) = 0
      · exact (measure_eq_zero_iff_ae_notMem.1 h).mono fun _ hx _ ↦ hx
      · exact .of_forall fun _ h' ↦ absurd h' h
  filter_upwards [h] with x hx m h0
  exact hx m _ ((measure_halfCell hτ m _).trans h0) (mem_halfCell_self m x)

theorem cube_subset_central {n : ℤ} (hn : n ≤ -2) {x : Vec d} (hx : x ∈ cube (0 : Vec d) (-2)) :
    cube (latticePt n (cellOf n x)) n ⊆ cube 0 0 := by
  have h0 : (latticePt (-2) (0 : Fin d → ℤ) : Vec d) = 0 := TwoLevel.latticePt_zero _
  have h1 := cube_cellOf_subset hn x
  rw [cellOf_eq_of_mem (n := -2) (z := 0) (by rwa [h0]), h0] at h1
  exact h1.trans ivcells_cube_two_subset

variable [NeZero d]

/-- **Step 2e along a chain**, for the cells of `x` of the scales `r` and `u = r + 2 + b + g`. `hcmp` is the comparison
of Step 2d with the constants of the block. -/
theorem eventually_not_isSuccessful (M : ABKModel d) {ν : ℕ → {v : ℝ // 0 < v}} {ω : ℤ → ShellField d}
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef)
    (hsupp : ∀ ω E, MeasurableSet E → μ ω E = μ ω (E ∩ closure (cube 0 0)))
    {S : Set (EReal × EReal)} (hS : MeasurableSet S) {Z : Set (VectorMeasure (Vec d) (Mat d))}
    {s₀ J b g : ℕ} (hJ : 0 < J) (hs : 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀)
    (hconv : ∀ χ : Vec d → ℝ, Continuous χ →
      Tendsto (fun n ↦ ivmeasC_A M (ν n) ω χ) atTop (𝓝 (∫ᵛ x, χ x ∂•μ ω)))
    (hwin : ∀ (r : ℤ) (z z' : Fin d → ℤ) (i : ℕ),
      let x := windowCentre s₀ r (latticePt r z) (latticePt (r - 1) z') i
      (∀ χ : Vec d → ℝ, Continuous χ →
        Tendsto (fun n ↦ ivmeasC_A M (ivscale_viscosity M.gamma (r - s₀) (ν n))
          (freshEnv M.gamma x (r - s₀) ω) χ) atTop (𝓝 (∫ᵛ y, χ y ∂•μ (freshEnv M.gamma x (r - s₀) ω)))) ∧
      ∀ (v : {v : ℝ // 0 < v}) (χ : Vec d → ℝ), Continuous χ → ∀ ζ : Vec d,
        v.1 * ∫ y in cube x (r - s₀), χ ((3 : ℝ) ^ (-(r - s₀)) • (y - x)) * vecNormSq
          (solutionGrad (cube x (r - s₀)) (cube_isDomain x (r - s₀)) (coeffField v.1 (r - s₀) ω)
            (coeffField_isUniformlyElliptic v.2 (r - s₀) ω (cube_isDomain x (r - s₀)).2.1) ζ 0 y) =
        sigmaBar { M with nu := v.1, nu_pos := v.2 } (r - s₀) *
          (volume (cube x (r - s₀))).toReal *
          vecDot ζ (matVecMul (ivmeasC_A M (ivscale_viscosity M.gamma (r - s₀) v)
            (freshEnv M.gamma x (r - s₀) ω) χ) ζ))
    (hface : ∀ (n : ℤ) (z : Fin d → ℤ),
      traceMeasure (μ ω) (hμ ω) (frontier (cube (latticePt n z) n)) = 0)
    {Kσ cz β η ε₂ : ℝ} (hcz : 0 < cz) (hβ : 0 < β)
    (hratio : ∀ (v : {v : ℝ // 0 < v}) (r : ℤ), sigmaBar { M with nu := v.1, nu_pos := v.2 } (r + 2) ≤
      Kσ * sigmaBar { M with nu := v.1, nu_pos := v.2 } (r - s₀))
    (hcmp : ∀ (v : {v : ℝ // 0 < v}) (r : ℤ), r ≤ -2 - b → ∀ q ρ z : Vec d,
      cube q (r + 2 + b) ⊆ cube z (r + 2 + b + g) → cube z (r + 2 + b + g) ⊆ cube 0 0 →
      IsSuccessful { M with nu := v.1, nu_pos := v.2 } S μ hμ Z β η ε₂ J s₀ b r q ρ ω →
      0 < Matrix.trace (energyTensor { M with nu := v.1, nu_pos := v.2 } 0 (cube q r) ω) →
      Matrix.trace (energyTensor { M with nu := v.1, nu_pos := v.2 } 0 (cube z (r + 2 + b + g)) ω) ≤
        2 * 2 ^ 32 * Matrix.trace (energyTensor { M with nu := v.1, nu_pos := v.2 } 0 (cube q r) ω) →
      ∃ (a : Fin d) (ζ : Vec d),
      cz * Real.sqrt (sigmaBar { M with nu := v.1, nu_pos := v.2 } 0 *
        Matrix.trace (energyTensor { M with nu := v.1, nu_pos := v.2 } 0 (cube q r) ω) /
          sigmaBar { M with nu := v.1, nu_pos := v.2 } (r + 2)) ≤ vecNorm ζ ∧
      ∀ i < J, (sigmaBar { M with nu := v.1, nu_pos := v.2 } (r - s₀) *
          (volume (cube (windowCentre s₀ r q ρ i) (r - s₀))).toReal)⁻¹ *
          ∫ p in cube (windowCentre s₀ r q ρ i) (r - s₀ - 2), v.1 * vecNormSq (
            solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField v.1 0 ω)
              (coeffField_isUniformlyElliptic v.2 0 ω (cube_isDomain 0 0).2.1) (Pi.single a 1) 0 p -
            solutionGrad (cube (windowCentre s₀ r q ρ i) (r - s₀))
              (cube_isDomain (windowCentre s₀ r q ρ i) (r - s₀)) (coeffField v.1 (r - s₀) ω)
              (coeffField_isUniformlyElliptic v.2 (r - s₀) ω
                (cube_isDomain (windowCentre s₀ r q ρ i) (r - s₀)).2.1) ζ 0 p) ≤
        β / 16 * vecNorm ζ ^ 2)
    {K : ℝ} (hK : 2 * Kσ * (3 ^ s₀) ^ d / cz ^ 2 ≤ K) {x : Vec d} (hx : x ∈ cube 0 (-2)) {r u : ℤ}
    (hu : r + 2 + b + g = u) (hu2 : u ≤ -2)
    (hin : cube (latticePt r (cellOf r x)) (r + 2 + b) ⊆ cube (latticePt u (cellOf u x)) u)
    (hpos : traceMeasure (μ ω) (hμ ω) (cube (latticePt r (cellOf r x)) r) ≠ 0)
    (hlight : ¬ IsLight (2 ^ 32) (traceMeasure (μ ω) (hμ ω)) u r x)
    (hF : cellLaw (traceMeasure (μ ω) (hμ ω)) r (cellOf r x) ∉ commonSet Z s₀ J K (J * β)) :
    ∀ᶠ n in atTop, ¬ IsSuccessful { M with nu := (ν n).1, nu_pos := (ν n).2 } S μ hμ Z β η ε₂ J s₀ b
      r (latticePt r (cellOf r x)) (latticePt (r - 1) (cellOf (r - 1) x)) ω := by
  subst hu
  by_contra hfr
  refine hF ?_
  have hU := cube_subset_central hu2 hx
  have hdens := density_of_not_isLight hface (A := 2 ^ 32) (by positivity)
    (by rwa [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat])
  exact cellLaw_mem_commonSet_of_frequently M hμ hsupp hS hJ hs
    (cube_subset_central (by omega) hx) hU hconv
    (fun i _ ↦ (hwin _ _ _ i).1) (fun i _ ↦ (hwin _ _ _ i).2) hcz hβ (by positivity)
    (fun n ↦ hratio (ν n) _) (hface _ _) (hface _ _) (ENNReal.toReal_pos hpos (measure_ne_top _ _)) hdens
    (fun n ↦ hcmp (ν n) r (by omega) _ _ _ hin hU) hK (not_eventually.1 hfr |>.mono fun n hn ↦ not_not.1 hn)

end ScalarMultifractal.One.Pair
