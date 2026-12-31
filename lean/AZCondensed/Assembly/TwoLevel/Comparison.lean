module

public import AZCondensed.TwoLevel.Comparison.Assembly
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.coarseShellAverage

import AZCondensed.Assembly.TwoLevel.FreshShells
import AZCondensed.Defs.Interface.RestrictionForcing
import AZCondensed.Fresh.AppShell.FreshAverage
import AZCondensed.Fresh.AppShell.FreshIncrement
import AZCondensed.Homogenization.Inputs.Diffusivity
import AZCondensed.Local.Iteration.Assembly
import AZCondensed.Local.OneCube.Caccioppoli
import AZCondensed.Local.OneCube.PartitionComparison
import AZCondensed.Local.OneCube.RotatedChain
import AZCondensed.Local.Response.Drift
import AZCondensed.Maximal.Elementary.Maximum
import AZCondensed.Maximal.Elementary2.Affine
import AZCondensed.Maximal.Elementary2.AffineInputs
import AZCondensed.Maximal.Elementary2.Restriction
import AZCondensed.Maximal.FunctionB.Sigma
import AZCondensed.Maximal.FunctionB2.AffineConsequences
import AZCondensed.Prelim.DeGiorgi.AtomPartition
import AZCondensed.Prelim.DeGiorgi.DirichletMap
import AZCondensed.Prelim.Necas3.DualOsc
import AZCondensed.Prelim.Necas3.Pairing
import AZCondensed.Prelim.Necas32.DescendantError
import AZCondensed.Slopes.SecondRemainder.Expectation
import AZCondensed.Slopes.SecondRemainder.PairAlgebra

/-! Conditional assembly of the two-level comparison. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Assembly

private theorem twoLevel_partition_comparison (d : ℕ) [NeZero d] :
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
          vectorNormalizedL2On (cube y n) (fun x ↦ g x - g' x)) := by
  let Q (z : Vec d) (n : ℤ) : Book.Ch02.Domain d :=
    ⟨cube z n, Maximal.affine_cube_domain z n, (Model.cube_isDomain z n).2.2⟩
  exact forced_partition_comparison_of_inputs
    (fun z n ↦ Maximal.affine_flux_response_bound (Q z n))
    Maximal.affine_homogenization_error_hasSum
    (Necas.exists_abs_poisson_pairing_le d)
    (fun z n a ha ν σ hν hσ hs I _ P hgeom hdisj hcover ↦
      (Prelim.homogenizationAtom_partition_le z n a ha ν σ hν hσ hs I P hgeom hdisj hcover).1)
    homogenizationError_subcube_bounds
    (Necas.exists_poisson_l2_le_besov d)


private theorem twoLevel_affine_defect (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (y : Vec d) (j : ℤ) (ξ : Vec d),
        let U := cube y j
        let F := harmonicCubeFun M y j ω ξ
        ∀ u : H1Function U, u.toFun =ᵐ[volume.restrict U] F →
          normalizedSize M j U u 0 ≤ ENNReal.ofReal (Real.sqrt d * Book.Ch02.vecNorm ξ) ∧
          oscillationScaled j U (fun x ↦ u x - vecDot ξ x) ≤
            C * Book.Ch02.vecNorm ξ *
              min 1 (homogenizationError y j (1 / 16) (coeffField M.nu j ω) (sigmaBar M j)) := by
  obtain ⟨C, hC, HC⟩ := affine_solution_small_error_defect_of_inputs d
    homogenizationError_subcube_bounds (fun U hU ↦ dirichlet_map_linear_measurable U hU)
  refine ⟨max C (Real.sqrt d), hC.trans_le (le_max_left ..), ?_⟩
  intro M ω y j ξ U F u hu
  obtain ⟨hB, HB⟩ := Maximal.affine_solution_maximum M ω y j ξ
  have hh := max_le_iff.1 ((HB u hu).trans (ENNReal.ofReal_le_ofReal hB))
  refine ⟨hh.1, ?_⟩
  let E := homogenizationError y j (1 / 16) (coeffField M.nu j ω) (sigmaBar M j)
  change _ ≤ _ * _ * min 1 E
  by_cases he : E ≤ 1
  · rw [min_eq_right he,
      Slopes.pair_oscillationScaled_congr j (hu.mono fun x hx ↦ congrArg (· - vecDot ξ x) hx)]
    exact (HC M ω y j ξ he).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left ..) (Book.Ch02.vecNorm_nonneg _))
        (Real.sqrt_nonneg _))
  · rw [min_eq_left (le_of_not_ge he), mul_one]
    exact ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) (Book.Ch02.vecNorm_nonneg _))).1 hh.2).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Book.Ch02.vecNorm_nonneg _))

private theorem twoLevel_normalized_error (d : ℕ)
    (homogenization_inputs :
    ∃ J : ℕ, 64 ≤ J ∧
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m L : ℤ) (q : ℝ), 1 ≤ q → q ≤ 3 * γ⁻¹ →
      AEMeasurable (fun ω ↦ homogenizationError z m (1 / (J : ℝ)) (coeffField M.nu m ω)
        (sigmaBar M m)) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (homogenizationError z m (1 / (J : ℝ)) (coeffField M.nu m ω)
          (sigmaBar M m))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ)) ∧
      AEMeasurable (fun ω ↦ homogenizationError z m (1 / 16)
        (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
        (sigmaBar M (min m L))) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (homogenizationError z m (1 / 16)
          (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
          (sigmaBar M (min m L)))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ) *
          ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)) ∧
      |1 - Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ))) /
        sigmaBar M m| ≤ C * Real.sqrt γ * |Real.log γ| ∧
      C * Real.sqrt γ * |Real.log γ| ≤ 1 / 4 ∧
      (sigmaBar M m)⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ)) ≤
        (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ) :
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
  obtain ⟨J, hJ, H⟩ := homogenization_inputs
  refine ⟨J, hJ, fun cstar hc hc' ↦ ?_⟩
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀', H⟩ := H cstar ⟨hc, hc'⟩
  refine ⟨C, γ₀, hC, hγ₀, hγ₀', fun γ hγ hγ' M hs hr z m L q hq hq' ↦ ?_⟩
  have h := H γ hγ hγ' M hs hr z m L q hq hq'
  exact ⟨h.2.2.1, h.2.2.2.1⟩

variable (d J₀ : ℕ)

variable (homogenization_inputs : ∀ (d : ℕ) (_hd : 2 ≤ d),
    ∃ J : ℕ, 64 ≤ J ∧
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m L : ℤ) (q : ℝ), 1 ≤ q → q ≤ 3 * γ⁻¹ →
      AEMeasurable (fun ω ↦ homogenizationError z m (1 / (J : ℝ)) (coeffField M.nu m ω)
        (sigmaBar M m)) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (homogenizationError z m (1 / (J : ℝ)) (coeffField M.nu m ω)
          (sigmaBar M m))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ)) ∧
      AEMeasurable (fun ω ↦ homogenizationError z m (1 / 16)
        (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
        (sigmaBar M (min m L))) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (homogenizationError z m (1 / 16)
          (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
          (sigmaBar M (min m L)))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ) *
          ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)) ∧
      |1 - Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ))) /
        sigmaBar M m| ≤ C * Real.sqrt γ * |Real.log γ| ∧
      C * Real.sqrt γ * |Real.log γ| ≤ 1 / 4 ∧
      (sigmaBar M m)⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ)) ≤
        (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ)

variable (fresh_sum : ∀ J : ℕ, J₀ ≤ J → ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ (A Cη Cζ : ℝ), 1 ≤ A → 1 ≤ Cη → 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (L : ℤ) (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
    let μ := M.P.toMeasure.completion
    ∀ ζ : (ℤ → ShellField d) → ℝ, (∀ᵐ ω ∂μ, 0 ≤ ζ ω) →
      Measurable[sigmaLE M L] ζ → (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂μ) = 1 →
      (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ t) →
    ∀ (z x : Vec d) (m j : ℤ), 1 ≤ m - L → m - L ≤ 3 * (J : ℤ) * blockLength γ →
      3 * (J : ℝ) * blockLength γ ≤ γ ^ (-(1 / 2 : ℝ)) →
      ((x ∈ cube z (m - 2) ∧ L ≤ j ∧ j < m) ∨ (x = z ∧ j = m)) →
    ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
      (∫⁻ ω, (ENNReal.ofReal (vecNorm (η ω - ξ))) ^ (32 * t) ∂M.P.toMeasure) ^
        (1 / (32 * t)) ≤ ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) →
    let w := fun ω y ↦ harmonicCubeFun M z m ω (η ω) y -
      freshSolutionFun M z m (m - L).toNat ω ξ y - vecDot (η ω - ξ) y
    let Y := fun ω ↦ ENNReal.ofReal (oscillationScaled j (cube x j) (w ω))
    AEMeasurable Y μ ∧
    (∫⁻ ω, ENNReal.ofReal (ζ ω) * (Y ω) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (C * Real.sqrt (t * γ) * (3 : ℝ) ^ (-((j - L : ℤ) : ℝ) / J) +
        C * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (t * q)))

include homogenization_inputs fresh_sum in
private theorem twoLevel_drift_of_inputs (hd : 2 ≤ d) (hJ₀ : 64 ≤ J₀) :
    ∀ J : ℕ, J₀ ≤ J → ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n m L₁ c : ℤ), n + 2 ≤ c →
    ∀ (_hML : blockLength γ ≤ m - L₁) (_hLc : (J : ℤ) * blockLength γ ≤ L₁ - c),
    m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ k k' : Fin d → ℤ,
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun i ↦ (k i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (k' i : ℝ)
    ∀ (_hz : z ∈ cube 0 (m - 2)), z' - z ∈ cube 0 (L₁ - 2) →
    ∀ (_hS : cube z L₁ ⊆ cube 0 m) (_hD : cube z' c ⊆ cube z L₁),
    ∀ (ξ : Vec d) (q : ℝ), 1 ≤ q → q ≤ A * p →
      (∫⁻ ω,
        let u := harmonicCubeFun M 0 m ω ξ
        let w_pc := twoLevelDifference M m L₁ z ω ξ
        let g_b : Vec d → Vec d := fun x ↦
          (u x - volumeAverage (cube z L₁) u) •
            DivergenceFormProcess.Decay.skewFieldDiv
              (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L₁ ω y) x
        (ENNReal.ofReal (Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled
          L₁ (cube z L₁) w_pc) + sizeDelta M L₁ (cube z L₁) g_b) ^ q
        ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (C * Book.Ch02.vecNorm ξ * Real.sqrt (q * γ)) := by
  let : NeZero d := ⟨by omega⟩
  have herror (n : ℕ) (hn : 2 ≤ n) :=
    twoLevel_normalized_error n (homogenization_inputs n hn)
  have hdir (n : ℕ) [NeZero n] (U : Set (Vec n)) (hU : IsOpen U ∧ Bornology.IsBounded U) :=
    dirichlet_map_linear_measurable U hU
  have hiter (n : ℕ) [NeZero n] :=
    oscillation_iteration_le_of_inputs n (forced_caccioppoli_on_cube n)
      homogenizationError_subcube_bounds
      (by simpa only [partitionErrorMax] using twoLevel_partition_comparison n)
      (nested_rotCube_oscillation_excess_le n)
  intro J hJ cstar hcstar
  have hJ' := hJ₀.trans hJ
  have ha := affine_data_bounds_of_inputs d homogenizationError_subcube_bounds cstar (hdir d)
  have ho := Maximal.local_affine_oscillation_defect_le_of_inputs d hd J hJ' cstar hcstar
    hiter ha herror
  have hrest := exists_restriction_affine_approximation_of_inputs d cstar
    (fun {_} ↦ homogenizationError_subcube_bounds) (hdir d) twoLevel_partition_comparison (herror d)
  have hmoment := eLpNorm_average_fresh_tensor_le_of_inputs
    (TwoLevel.fresh_tensor_eq_sum_one_shell_tensor (d := d)) cstar hcstar
  have hinc := eLpNorm_fresh_tensor_sub_le_of_inputs
    (TwoLevel.fresh_tensor_eq_sum_one_shell_tensor (d := d)) cstar hcstar
  obtain ⟨C₀, hC₀, H⟩ := Local.Response.two_level_difference_size_moment_le_of_inputs
    d hd J hJ' cstar hcstar ho (by
      obtain ⟨C₀, hC₀, H⟩ := fresh_sum J hJ cstar hcstar
      refine ⟨C₀, hC₀, fun A Cζ Cη hA hCζ hCη ↦ ?_⟩
      obtain ⟨C, γ₀, hC, hγ₀, hγ₀', H⟩ := H A Cη Cζ hA hCη hCζ
      refine ⟨C, γ₀, hC, hγ₀, hγ₀', ?_⟩
      intro γ hγ hγ' p hp hpγ M hs hr z x m L j hm hgap hshort hLj hx q t hq hqt htA
        ζ hζ hζm hnorm hmoment η hη ξ hξ hslope
      rw [← Slopes.remainder_lintegral_completion_eq] at hnorm hmoment
      rw [← Slopes.remainder_lintegral_completion_eq]
      exact (H γ hγ hγ' p hp hpγ M hs hr L q t hq hqt htA ζ
        (Filter.Eventually.of_forall hζ) hζm hnorm hmoment z x m j hm hgap hshort
        (hx.elim (fun h ↦ Or.inl ⟨h.1, hLj, h.2⟩) Or.inr) η hη ξ hξ hslope).2)
    hinc hmoment (herror d hd) (twoLevel_affine_defect d) (by
      intro A hA
      obtain ⟨C, hC, Hr⟩ := hrest
      obtain ⟨δ, hδ, Hr⟩ := Hr A hA
      refine ⟨C, hC, δ, hδ, ?_⟩
      intro γ M hs hr hγ hγ' p hp hpγ q hq hqA y z j i hz hji W V
      obtain ⟨D, hDm, hD, hDq, H⟩ := Hr γ M hs hr hγ hγ' p hp hpγ q hq hqA y z j i hz hji
      refine ⟨D, hDm.aemeasurable, hD, hDq, ?_⟩
      filter_upwards [H] with ω hω
      intro u g hu
      have h := (hω u g hu).1
      exact h)
  refine ⟨C₀, hC₀, fun A hA ↦ ?_⟩
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀', H⟩ := H A hA
  refine ⟨C, γ₀, hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγ' p hp hpγ M hs hr n m L c hc hmL hLc hmc k k' z z' hz hz' hS hD ξ
  exact (H γ hγ hγ' p hp hpγ M hs hr n m L c hc hmL hLc hmc k k' hz hz' hS hD ξ).2

include homogenization_inputs fresh_sum in
/-- Proposition 7.3 from the homogenization section and three local estimates. -/
theorem two_level_of_inputs (hd : 2 ≤ d) (hJ₀ : 64 ≤ J₀)
    (forced_energy : ∀ J : ℕ, J₀ ≤ J → ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z x : Vec d) (m j : ℤ), x ∈ cube z (m - 2) →
    3 ≤ m - j → ((m - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    ∀ (U : (ℤ → ShellField d) → H1Function (cube z m)) (g : (ℤ → ShellField d) → VectorL2 (cube z m)),
    (∀ᵐ ω ∂M.P.toMeasure, IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) (U ω) (g ω)) →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M j)) *
        (∫⁻ ω, (ENNReal.ofReal (vectorNormalizedL2On (cube x j) (U ω).grad)) ^ (4 * q / 3)
          ∂M.P.toMeasure) ^ (3 / (4 * q)) ≤
      ENNReal.ofReal C *
        (∫⁻ ω, (normalizedSize M m (cube z m) (U ω) (g ω)) ^ (2 * q) ∂M.P.toMeasure) ^ (1 / (2 * q)))
    (local_shell_difference : ∀ J : ℕ, J₀ ≤ J → ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ (A Cη Cζ : ℝ), 1 ≤ A → 1 ≤ Cη → 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (L : ℤ) (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
    let μ := M.P.toMeasure.completion
    ∀ ζ : (ℤ → ShellField d) → ℝ, (∀ᵐ ω ∂μ, 0 ≤ ζ ω) →
      Measurable[sigmaLE M L] ζ → (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂μ) = 1 →
      (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ t) →
    ∀ (x : Vec d) (i : ℤ) (z : Fin 2 → Vec d) (m : Fin 2 → ℤ),
      3 * (J : ℝ) * blockLength γ ≤ γ ^ (-(1 / 2 : ℝ)) →
      (∀ a, 1 ≤ m a - L ∧ m a - L ≤ 3 * (J : ℤ) * blockLength γ) →
      (∀ a, L < i ∧ i ≤ m a ∧ x ∈ cube (z a) (m a - 2)) →
    ∀ (hsub : ∀ a, cube x i ⊆ cube (z a) (m a)),
    ∀ (η : Fin 2 → (ℤ → ShellField d) → Vec d), (∀ a, AEMeasurable (η a) M.P.toMeasure) →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    (∀ a, eLpNorm (fun ω ↦ vecNorm (η a ω - ξ)) (ENNReal.ofReal (32 * t)) M.P.toMeasure ≤
      ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ))) →
    haveI := neZero_of_model M
    let hU : IsOpen (cube x i) := (Model.cube_isDomain x i).1
    let w := fun a ω ↦ (AZCondensed.TwoLevel.freshComparisonH1 M (z a) (m a) L ω (η a ω) ξ).restrict hU (hsub a)
    let R := fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On (cube x i)
      (AZCondensed.TwoLevel.cubeHarmonicCorrection x i (w 0 ω - w 1 ω)))
    let G := fun ω ↦ harmonicCubeGrad M (z 0) (m 0) ω (η 0 ω) -
      harmonicCubeGrad M (z 1) (m 1) ω (η 1 ω)
    AEMeasurable R μ ∧
      (∫⁻ ω, ENNReal.ofReal (ζ ω) * R ω ^ q ∂μ) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (t * γ) * ((3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / J) + Real.sqrt γ)) *
          (ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L)) *
            (∫⁻ ω, (ENNReal.ofReal (vectorNormalizedL2On (cube x i) (G ω))) ^ (4 * t)
              ∂M.P.toMeasure) ^ (1 / (4 * t))) +
        ENNReal.ofReal (C * (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q))) :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ Cζ : ℝ, 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m L₁ c : ℤ, n + 2 ≤ c → blockLength γ ≤ m - L₁ →
      (J : ℤ) * blockLength γ ≤ L₁ - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ k ∈ cellIndex d (L₁ - 2) (m - 2), ∀ k' ∈ cellIndex d (c - 2) (L₁ - 2),
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun i ↦ (k i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (k' i : ℝ)
    let μ := M.P.toMeasure.completion
    let D := fun ω : ℤ → ShellField d ↦
      twoLevelSigma M m L₁ c z z' ω - twoLevelSigmaLin M m L₁ c z z' ω
    AEMeasurable D M.P.toMeasure ∧
    ∀ ζ : (ℤ → ShellField d) → ℝ, (∀ᵐ ω ∂μ, 0 ≤ ζ ω) → Measurable[sigmaLE M c] ζ →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂μ) = 1 →
      (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ (4 * p)) →
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) *
        (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (D ω))) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * q))) := by
  let : NeZero d := ⟨by omega⟩
  have hfresh := eLpNorm_average_fresh_tensor_le_of_inputs
    (TwoLevel.fresh_tensor_eq_sum_one_shell_tensor (d := d))
  have hsigma J hJ cstar hcstar :=
    sigmaBar_comparison_of_local_gap_of_inputs d hd J (hJ₀.trans hJ) cstar hcstar
      (sigmaBar_scale_bounds d)
  exact AZCondensed.two_level_of_inputs d hd J₀ hJ₀ hfresh fresh_sum hsigma forced_energy
    (twoLevel_drift_of_inputs d J₀ homogenization_inputs fresh_sum hd hJ₀)
    local_shell_difference (nested_rotCube_oscillation_excess_le d)

end AZCondensed.Assembly
