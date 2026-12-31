module

public import ScalarMultifractal.One.Pair.BlockLimit
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes

/-! # A block which is successful along a subsequence (Section 14.1, Step 2e)

Source: `sections/14b-one.tex:103-126`. The density condition at zero viscosity, with the constant `A_0`,
gives the density condition of Step 2d, with `2 A_0`, for all small viscosities of the sequence. -/

public section

open MeasureTheory Filter Topology Set Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Pair

open Blocks

variable {d : ℕ} [NeZero d]

/-- The densities of the energy of two cubes along the sequence. -/
theorem eventually_trace_le (M : ABKModel d) {ν : ℕ → {v : ℝ // 0 < v}} {ω : ℤ → ShellField d}
    {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (hs : ∀ E, MeasurableSet E → A E = A (E ∩ closure (cube (0 : Vec d) 0)))
    (hconv : ∀ χ : Vec d → ℝ, Continuous χ →
      Tendsto (fun n ↦ ivmeasC_A M (ν n) ω χ) atTop (𝓝 (∫ᵛ x, χ x ∂•A)))
    {q z : Vec d} {r u : ℤ} (hQ : cube q r ⊆ cube 0 0) (hU : cube z u ⊆ cube 0 0)
    (hq : traceMeasure A hA (frontier (cube q r)) = 0) (hz : traceMeasure A hA (frontier (cube z u)) = 0)
    (hpos : 0 < (traceMeasure A hA).real (cube q r)) {A₀ : ℝ} (hA₀ : 0 < A₀)
    (hdens : (traceMeasure A hA).real (cube z u) * (volume (cube q r)).toReal ≤
      A₀ * (volume (cube z u)).toReal * (traceMeasure A hA).real (cube q r)) :
    ∀ᶠ n in atTop,
      0 < Matrix.trace (energyTensor { M with nu := (ν n).1, nu_pos := (ν n).2 } 0 (cube q r) ω) ∧
      Matrix.trace (energyTensor { M with nu := (ν n).1, nu_pos := (ν n).2 } 0 (cube z u) ω) ≤
        2 * A₀ * Matrix.trace
          (energyTensor { M with nu := (ν n).1, nu_pos := (ν n).2 } 0 (cube q r) ω) := by
  have hvq : 0 < (volume (cube q r)).toReal := by rw [TwoLevel.chain_volume_cube]; positivity
  have hvz : 0 < (volume (cube z u)).toReal := by rw [TwoLevel.chain_volume_cube]; positivity
  have h1 := tendsto_viscousMeasure_cube M hA hs hconv (measurableSet_cube q r) hq
  have h2 := tendsto_viscousMeasure_cube M hA hs hconv (measurableSet_cube z u) hz
  have hlt : (traceMeasure A hA).real (cube z u) * (volume (cube q r)).toReal <
      2 * A₀ * (volume (cube z u)).toReal * (traceMeasure A hA).real (cube q r) := by
    have : 0 < A₀ * (volume (cube z u)).toReal * (traceMeasure A hA).real (cube q r) := by positivity
    linarith
  filter_upwards [h1.eventually_const_lt hpos,
    (h2.mul_const _).eventually_lt (h1.const_mul _) hlt] with n h3 h4
  rw [viscousMeasure_none_cube _ _ hQ] at h3 h4
  rw [viscousMeasure_none_cube _ _ hU] at h4
  refine ⟨pos_of_mul_pos_right h3 hvq.le, le_of_mul_le_mul_left ?_ (mul_pos hvz hvq)⟩
  linarith

/-- **Step 2e for one block.** If a block with the density condition at zero viscosity is successful at
infinitely many viscosities of the sequence, then its normalized measure is in `F_S`. The hypothesis
`hcmp` is the comparison of Step 2d. -/
theorem cellLaw_mem_commonSet_of_frequently (M : ABKModel d) {ν : ℕ → {v : ℝ // 0 < v}}
    {ω : ℤ → ShellField d} {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef)
    (hsupp : ∀ ω E, MeasurableSet E → μ ω E = μ ω (E ∩ closure (cube 0 0)))
    {S : Set (EReal × EReal)} (hS : MeasurableSet S) {Z : Set (VectorMeasure (Vec d) (Mat d))}
    {s₀ J b : ℕ} {r u : ℤ} {z : Fin d → ℤ} {ρ p : Vec d} (hJ : 0 < J)
    (hs : 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀) (hQ : cube (latticePt r z) r ⊆ cube 0 0)
    (hU : cube p u ⊆ cube 0 0)
    (hconv : ∀ χ : Vec d → ℝ, Continuous χ →
      Tendsto (fun n ↦ ivmeasC_A M (ν n) ω χ) atTop (𝓝 (∫ᵛ x, χ x ∂•μ ω)))
    (hwin : ∀ i < J, ∀ χ : Vec d → ℝ, Continuous χ →
      Tendsto (fun n ↦ ivmeasC_A M (ivscale_viscosity M.gamma (r - s₀) (ν n))
        (freshEnv M.gamma (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀) ω) χ) atTop
        (𝓝 (∫ᵛ x, χ x ∂•μ (freshEnv M.gamma (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀) ω))))
    (hunits : ∀ i < J, ∀ (ν : {v : ℝ // 0 < v}) (χ : Vec d → ℝ), Continuous χ → ∀ ζ : Vec d,
      ν.1 * ∫ y in cube (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀),
          χ ((3 : ℝ) ^ (-(r - s₀)) • (y - windowCentre s₀ r (latticePt r z) ρ i)) * vecNormSq
          (solutionGrad (cube (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀))
            (cube_isDomain (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀)) (coeffField ν.1 (r - s₀) ω)
            (coeffField_isUniformlyElliptic ν.2 (r - s₀) ω
              (cube_isDomain (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀)).2.1) ζ 0 y) =
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } (r - s₀) *
          (volume (cube (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀))).toReal *
          vecDot ζ (matVecMul (ivmeasC_A M (ivscale_viscosity M.gamma (r - s₀) ν)
            (freshEnv M.gamma (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀) ω) χ) ζ))
    {Kσ cz β η ε₂ A₀ : ℝ} (hcz : 0 < cz) (hβ : 0 < β) (hA₀ : 0 < A₀)
    (hratio : ∀ n, sigmaBar { M with nu := (ν n).1, nu_pos := (ν n).2 } (r + 2) ≤
      Kσ * sigmaBar { M with nu := (ν n).1, nu_pos := (ν n).2 } (r - s₀))
    (hface : traceMeasure (μ ω) (hμ ω) (frontier (cube (latticePt r z) r)) = 0)
    (hfaceU : traceMeasure (μ ω) (hμ ω) (frontier (cube p u)) = 0)
    (hpos : 0 < (traceMeasure (μ ω) (hμ ω)).real (cube (latticePt r z) r))
    (hdens : (traceMeasure (μ ω) (hμ ω)).real (cube p u) * (volume (cube (latticePt r z) r)).toReal ≤
      A₀ * (volume (cube p u)).toReal * (traceMeasure (μ ω) (hμ ω)).real (cube (latticePt r z) r))
    (hcmp : ∀ n, IsSuccessful { M with nu := (ν n).1, nu_pos := (ν n).2 } S μ hμ Z β η ε₂ J s₀ b r
        (latticePt r z) ρ ω →
      0 < Matrix.trace (energyTensor { M with nu := (ν n).1, nu_pos := (ν n).2 } 0
        (cube (latticePt r z) r) ω) →
      Matrix.trace (energyTensor { M with nu := (ν n).1, nu_pos := (ν n).2 } 0 (cube p u) ω) ≤
        2 * A₀ * Matrix.trace (energyTensor { M with nu := (ν n).1, nu_pos := (ν n).2 } 0
          (cube (latticePt r z) r) ω) →
      ∃ (a : Fin d) (ζ : Vec d),
      cz * Real.sqrt (sigmaBar { M with nu := (ν n).1, nu_pos := (ν n).2 } 0 *
        Matrix.trace (energyTensor { M with nu := (ν n).1, nu_pos := (ν n).2 } 0
          (cube (latticePt r z) r) ω) /
          sigmaBar { M with nu := (ν n).1, nu_pos := (ν n).2 } (r + 2)) ≤ vecNorm ζ ∧
      ∀ i < J, (sigmaBar { M with nu := (ν n).1, nu_pos := (ν n).2 } (r - s₀) *
          (volume (cube (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀))).toReal)⁻¹ *
          ∫ p in cube (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀ - 2), (ν n).1 * vecNormSq (
            solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField (ν n).1 0 ω)
              (coeffField_isUniformlyElliptic (ν n).2 0 ω (cube_isDomain 0 0).2.1)
              (Pi.single a 1) 0 p -
            solutionGrad (cube (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀))
              (cube_isDomain (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀))
              (coeffField (ν n).1 (r - s₀) ω)
              (coeffField_isUniformlyElliptic (ν n).2 (r - s₀) ω
                (cube_isDomain (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀)).2.1) ζ 0 p) ≤
        β / 16 * vecNorm ζ ^ 2)
    {K : ℝ} (hK : 2 * Kσ * (3 ^ s₀) ^ d / cz ^ 2 ≤ K)
    (hfr : ∃ᶠ n in atTop, IsSuccessful { M with nu := (ν n).1, nu_pos := (ν n).2 } S μ hμ Z β η ε₂ J s₀ b
      r (latticePt r z) ρ ω) :
    cellLaw (traceMeasure (μ ω) (hμ ω)) r z ∈ commonSet Z s₀ J K (J * β) := by
  obtain ⟨n₀, hn₀⟩ := hfr.exists
  have hs1 : FreshTest _ S μ hμ Z β η J s₀ r (latticePt r z) ρ ω := hn₀.1
  have hev := eventually_trace_le M (hμ ω) (hsupp ω) hconv hQ hU hface hfaceU hpos hA₀ hdens
  refine cellLaw_mem_commonSet M hμ hsupp hS hJ hs hQ hconv hwin hunits hcz hβ hratio hface hpos ?_
    (fun i hi ↦ (hs1.1 i hi).1) hs1.2 hK
  refine (hfr.and_eventually hev).mono fun n ⟨hsn, h1, h2⟩ ↦ ?_
  obtain ⟨a, ζ, h3, h4⟩ := hcmp n hsn h1 h2
  exact ⟨a, ζ, h1, h3, h4⟩

end ScalarMultifractal.One.Pair
