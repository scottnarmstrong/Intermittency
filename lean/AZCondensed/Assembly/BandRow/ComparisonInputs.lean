module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
import AZCondensed.Prelim.DeGiorgi.AtomPartition
import AZCondensed.Prelim.DeGiorgi.DirichletMap
import AZCondensed.Prelim.Necas32.DescendantError
import AZCondensed.Prelim.Necas3.Pairing
import AZCondensed.Prelim.Necas3.DualOsc
import AZCondensed.Local.OneCube.RotatedChain
import AZCondensed.Local.OneCube.Caccioppoli
import AZCondensed.Local.Iteration.Assembly
import AZCondensed.Local.OneCube.PartitionComparison
import AZCondensed.Maximal.Elementary2.Restriction
import AZCondensed.Maximal.Elementary2.Affine
import AZCondensed.Maximal.Elementary2.AffineInputs
import AZCondensed.Maximal.Elementary.Maximum
import AZCondensed.Maximal.FunctionB2.AffineConsequences
import AZCondensed.Frozen.homogenization_inputs
import AZCondensed.Slopes.Conditional.Density

/-! Inputs for the affine cell comparison in Proposition 8.4. -/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form DivergenceFormProcess.Decay
open scoped ENNReal Pointwise

namespace AZCondensed.Assembly

private theorem band_row_partition_comparison (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
    ∀ a : CoeffField d,
    (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
    (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
    ∀ (u v : H1Function (cube y n)) (g g' : VectorL2 (cube y n)) (c : ℤ) (hc : c ≤ n),
      Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
      IsDivFormWeakSolutionOn a (cube y n) u g →
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube y n) v g' →
      HasZeroTraceDifferenceOn (cube y n) u v →
      let B := partitionErrorMax y n c hc a σ
      (3 : ℝ) ^ (-n) * normalizedL2On (cube y n) (fun x ↦ u x - v x) ≤
        C * homogenizationError y n (1 / 16) a σ *
          Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n) u.grad +
        C * σ⁻¹ * (B * (1 + B) *
          (Prelim.fracFullNorm c (cube y n) (fun x ↦ g x - volumeAverageVec (cube y n) g)).toReal +
          vectorNormalizedL2On (cube y n) (fun x ↦ g x - g' x)) :=
  forced_partition_comparison_of_inputs
      (fun z n ↦ Maximal.affine_flux_response_bound
        (⟨cube z n, Maximal.affine_cube_domain z n, (Model.cube_isDomain z n).2.2⟩ :
          Book.Ch02.Domain d))
      Maximal.affine_homogenization_error_hasSum (Necas.exists_abs_poisson_pairing_le d)
      (fun z n a ha ν σ hν hσ hsym I _ P hP hdisj hcover ↦
        (Prelim.homogenizationAtom_partition_le z n a ha ν σ hν hσ hsym I P hP hdisj hcover).1)
      homogenizationError_subcube_bounds (Necas.exists_poisson_l2_le_besov d)

private theorem band_row_normalized_errors (d : ℕ) (hd : 2 ≤ d) :
      ∃ J : ℕ, 64 ≤ J ∧
      ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m L : ℤ) (q : ℝ), 1 ≤ q → q ≤ 3 * γ⁻¹ →
        AEMeasurable (fun ω ↦ homogenizationError z m (1 / 16)
          (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
          (sigmaBar M (min m L))) M.P.toMeasure ∧
        (∫⁻ ω, (ENNReal.ofReal
          (homogenizationError z m (1 / 16)
            (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
            (sigmaBar M (min m L)))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ) *
            ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)) := by
    obtain ⟨J', hJ', h⟩ := homogenization_inputs d hd
    refine ⟨J', hJ', ?_⟩
    intro c hc hc₂
    obtain ⟨C, γ₀, hC, hγ₀, hγ₄, h⟩ := h c ⟨hc, hc₂⟩
    exact ⟨C, γ₀, hC, hγ₀, hγ₄, fun γ hγ hsmall M hM hR z m L q hq hq' ↦
      let hm := h γ hγ hsmall M hM hR z m L q hq hq'
      ⟨hm.2.2.1, hm.2.2.2.1⟩⟩


/-- The affine oscillation estimate used on each comparison cell. -/
theorem band_row_affine_oscillation (d J : ℕ) (hd : 2 ≤ d) (hJ : 64 ≤ J)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ x : Vec d) (m₀ j : ℤ), 0 ≤ m₀ - j →
    ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    (x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀) →
    ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
      AEMeasurable (fun ω ↦ Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled j (cube x j)
        (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y - vecDot (η ω) y)) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled j (cube x j)
          (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y - vecDot (η ω) y))) ^ q
        ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (C * (1 + ((m₀ - j : ℤ) : ℝ)) * Real.sqrt (q * γ)) *
        (∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm (η ω)) ^ (2 * q)
          ∂M.P.toMeasure) ^ (1 / (2 * q)) := by
  let : NeZero d := ⟨by omega⟩
  have oscillationIteration (dim : ℕ) [NeZero dim] :=
    oscillation_iteration_le_of_inputs dim (forced_caccioppoli_on_cube dim)
      homogenizationError_subcube_bounds (band_row_partition_comparison dim)
      (nested_rotCube_oscillation_excess_le dim)
  exact Maximal.local_affine_oscillation_defect_le_of_inputs d hd J hJ cstar hcstar
    oscillationIteration
    (affine_data_bounds_of_inputs d homogenizationError_subcube_bounds cstar
      dirichlet_map_linear_measurable)
    band_row_normalized_errors

/-- The forcing component of the restriction witness, using the completed measure. -/
theorem band_row_restriction_witness (d : ℕ) (cstar : ℝ) :
    ∀ A : ℝ, 1 ≤ A → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ δ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p q : ℝ, 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      1 ≤ q → q ≤ A * p →
      ∀ (y z : Vec d) (i j : ℤ), z ∈ cube y (j - 2) → blockLength γ ≤ j - i →
      ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ, Measurable D ∧
        (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ q ∂M.P.toMeasure.completion) ^ (1 / q) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i))) ∧
        ∀ᵐ ω ∂M.P.toMeasure.completion, 1 ≤ D ω ∧
          ∀ (u : H1Function (cube y j)) (g : VectorL2 (cube y j)),
            IsNormalizedPair M j (cube y j) (coeffField M.nu j ω) u g →
            let V := cube z i
            let K := fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x
            let g' := fun x ↦ g x + (u x - volumeAverage V u.toFun) • skewFieldDiv K x
            sizeDelta M i V (fun x ↦ g' x - g x) ≤ ENNReal.ofReal (Real.sqrt (q * γ) * D ω) := by
  have restriction := exists_restriction_affine_approximation_of_inputs d cstar
    homogenizationError_subcube_bounds dirichlet_map_linear_measurable
    band_row_partition_comparison (band_row_normalized_errors d)
  intro A hA
  obtain ⟨C, hC, h⟩ := restriction
  obtain ⟨δ, hδ, h⟩ := h A hA
  refine ⟨C, δ, hC, hδ, ?_⟩
  intro γ hγ hsmall M hM hR p q hp hpmax hq hqmax y z i j hz hi
  obtain ⟨D, hDm, hD, hmoment, hpairs⟩ :=
    h γ M hM hR hγ hsmall p hp hpmax q hq hqmax y z j i hz hi
  refine ⟨D, fun _ hs ↦ (hDm hs).nullMeasurableSet, ?_, ?_⟩
  · rw [Slopes.conditional_lintegral_completion _ _ (hDm.ennreal_ofReal.pow_const q).aemeasurable]
    exact hmoment
  · rw [Measure.ae_completion]
    filter_upwards [hD, hpairs] with ω hω hpair
    refine ⟨hω, fun u g hu ↦ ?_⟩
    exact (hpair u g hu).1

end AZCondensed.Assembly
