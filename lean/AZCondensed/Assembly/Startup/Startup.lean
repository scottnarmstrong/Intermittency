module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.growthExponent
public import AZCondensed.Frozen.Defs.freshTensor
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.sigmaLE
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.freshSolutionFun
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import AZCondensed.Local.Response.Response
import AZCondensed.Assembly.Startup.Iteration
import AZCondensed.Assembly.Startup.FreshTensor
import AZCondensed.TwoLevel.StartupA.Startup
import AZCondensed.TwoLevel.StartupA.Moment
import AZCondensed.TwoLevel.StartupB.Base
import AZCondensed.TwoLevel.StartupB.Multiplier
import AZCondensed.TwoLevel.StartupB.Positive
import AZCondensed.Local.Iteration.Assembly
import AZCondensed.Local.OneCube.Caccioppoli
import AZCondensed.Local.OneCube.RotatedChain
import AZCondensed.Prelim.Necas32.DescendantError
import AZCondensed.Maximal.Elementary2.Affine
import AZCondensed.Maximal.FunctionB2.AffineConsequences
import AZCondensed.Prelim.DeGiorgi.DirichletMap
import AZCondensed.Fresh.AppShell.FreshAverage
import AZCondensed.Fresh.AppShell.FreshIncrement
import AZCondensed.Homogenization.Inputs.Diffusivity
import AZCondensed.Model.Obs.Moments
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Model.Meas.Observation

/-! Startup assembled from the observation comparison and logarithmic clock proofs. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Assembly

/-- Lemma 7.4 conditional on three section statements and the fresh oscillation propagation estimate
(7.27). -/
theorem startup_of_inputs (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (homogenization_inputs : ∀ (d : ℕ) (_hd : 2 ≤ d),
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
    (localized_regularity : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (K : ℤ),
    let W := cube z (K + 1)
    ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
      Measurable D ∧
      (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ)) ∂M.P.toMeasure.completion) ≤ 2 ∧
      ∀ᵐ ω ∂M.P.toMeasure.completion,
        1 ≤ D ω ∧
        ∀ L : ℤ, K ≤ L →
        ∀ (u : H1Function W) (g : VectorL2 W),
          IsNormalizedPair M (K + 1) W (coeffField M.nu L ω) u g →
          let uCont := shrinkingAverageLimit u.toFun
          ContinuousOn uCont W ∧ uCont =ᵐ[volume.restrict W] u.toFun ∧
          ∀ x ∈ cube z K, ∀ y ∈ cube z K, ∀ i : ℤ, i ≤ K →
            oscillationScaled i (cube x i) u.toFun ≤
              C * (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) * D ω ∧
            (‖x - y‖ ≤ (3 : ℝ) ^ i →
              (3 : ℝ) ^ (-(i : ℝ) / 2) * |uCont x - uCont y| ≤
                C * ‖x - y‖ ^ (1 / 2 : ℝ) *
                  (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) * D ω))
    (fresh_multiplier : ∀ (d : ℕ) (_hd : 2 ≤ d) (J : ℕ) (_hJ : 64 ≤ J)
    (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * (g : ℝ) ≤ 1 →
    let L : ℤ := m - g
    molecularRatio M.nu γ cstar L ≤ lam / (blockLength γ : ℝ) →
    ∀ U : Set (Vec d), NullMeasurableSet U volume → U ⊆ cube 0 m → 0 < volume U →
    (∀ x ∈ U, ∀ y ∈ U, Book.Ch02.vecNorm (x - y) ≤ Real.sqrt d * (3 : ℝ) ^ L) →
    (∀ x ∈ U, ∀ y ∈ frontier (cube 0 m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - y)) →
    ∀ η : (ℤ → ShellField d) → Vec d, Measurable[sigmaLE M L] η →
    let X := condLExp (sigmaLE M L) M.P.toMeasure.completion
      (fun ω ↦ ENNReal.ofReal
        (Book.Ch02.vecNorm (matVecMul (matTranspose
          (1 + volumeAverageMat U (freshTensor M 0 m g ω))) (η ω)) ^ p))
    ∀ᵐ ω ∂M.P.toMeasure.completion,
      X ω < ⊤ ∧
      |(X ω).toReal - (3 : ℝ) ^ (growthExponent d p * γ * (g : ℝ)) * Book.Ch02.vecNorm (η ω) ^ p| ≤
        C * (1 + lam) * p ^ 2 * γ * Book.Ch02.vecNorm (η ω) ^ p)
    (e_local_fresh_sum :
      ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
      ∀ A Cζ Cη : ℝ, 1 ≤ A → 1 ≤ Cζ → 1 ≤ Cη →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z₀ x : Vec d) (m₀ L j : ℤ), 1 ≤ m₀ - L →
      m₀ - L ≤ 3 * (J : ℤ) * blockLength γ →
      (3 * (J : ℝ) * blockLength γ) ≤ γ ^ (-(1 / 2 : ℝ)) →
      L ≤ j → (x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀) →
      ∀ (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
      ∀ (ζ : (ℤ → ShellField d) → ℝ), (∀ ω, 0 ≤ ζ ω) →
      @Measurable _ _ (sigmaLE M L) _ ζ →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂M.P.toMeasure) = 1 →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) ^ (2 : ℝ) ∂M.P.toMeasure) ≤ ENNReal.ofReal (Cζ ^ t) →
      ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
      ∀ ξ : Vec d, vecNorm ξ = 1 →
      (∫⁻ ω, ENNReal.ofReal (vecNorm (η ω - ξ)) ^ (32 * t) ∂M.P.toMeasure) ^ (1 / (32 * t)) ≤
        ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) * (ENNReal.ofReal
        (oscillationScaled j (cube x j) (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y -
          freshSolutionFun M z₀ m₀ (m₀ - L).toNat ω ξ y - vecDot (η ω - ξ) y))) ^ q
        ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (t * γ) * (3 : ℝ) ^ (-((j - L : ℤ) : ℝ) / J) +
          C * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (t * q))) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      let m : ℤ := n + 2 + g
      (∀ k ∈ cellIndex d n (m - 2),
        let y : Vec d := (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)
        let D := fun ω ↦ observationVector M n e' obs 0 m y ω -
          matVecMul (matTranspose (1 + volumeAverageMat (cube y n) (freshTensor M 0 m g ω))) e'
        AEMeasurable D M.P.toMeasure ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
          (∫⁻ ω, (ENNReal.ofReal (Book.Ch02.vecNorm (D ω))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
      (1 / 2 : ℝ≥0∞) ≤ observationMoment M n e' obs p (n + 2) 0 ∧
      observationMoment M n e' obs p (n + 2) 0 < ⊤ ∧
      (molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
        let S := observationMoment M n e' obs p m 0
        0 < S ∧ S < ⊤ ∧
          |Real.log S.toReal - Real.log 3 * growthExponent d p * γ * (g : ℝ)| ≤
            C * p * Real.sqrt γ) := by
  let : NeZero d := ⟨by omega⟩
  have e_errors_normalized : ∀ (d : ℕ) (_hd : 2 ≤ d),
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
    intro k hk
    obtain ⟨K, hK, H⟩ := homogenization_inputs k hk
    refine ⟨K, hK, fun c hc hc' ↦ ?_⟩
    obtain ⟨C, γ₀, hC, hγ₀, hquarter, H⟩ := H c ⟨hc, hc'⟩
    exact ⟨C, γ₀, hC, hγ₀, hquarter, fun γ hγ hsmall M hs hr z m L q hq hq' ↦
      let h := H γ hγ hsmall M hs hr z m L q hq hq'
      ⟨h.2.2.1, h.2.2.2.1⟩⟩
  have weighted_excess (k : ℕ) [NeZero k] :=
    weighted_affine_excess_le_of_inputs k (forced_caccioppoli_on_cube k)
      homogenizationError_subcube_bounds (startup_forced_partition_comparison k)
      (nested_rotCube_oscillation_excess_le k)
  have oscillation_iteration (k : ℕ) [NeZero k] :=
    oscillation_iteration_le_of_inputs k (forced_caccioppoli_on_cube k)
      homogenizationError_subcube_bounds (startup_forced_partition_comparison k)
      (nested_rotCube_oscillation_excess_le k)
  have affine_bounds := AZCondensed.affine_data_bounds_of_inputs d homogenizationError_subcube_bounds
    cstar (fun U hU ↦ dirichlet_map_linear_measurable U hU)
  have affine_oscillation := Maximal.local_affine_oscillation_defect_le_of_inputs
    d hd J hJ cstar hcstar oscillation_iteration affine_bounds e_errors_normalized
  have fresh_increment :=
    eLpNorm_fresh_tensor_sub_le_of_inputs (d := d) startup_freshTensor_eq_sum_oneShellTensor cstar hcstar
  have local_response := Local.Response.local_response_moment_le_of_inputs d hd J hJ cstar hcstar
    affine_oscillation e_local_fresh_sum fresh_increment
  have fresh_moments :=
    eLpNorm_average_fresh_tensor_le_of_inputs (d := d) startup_freshTensor_eq_sum_oneShellTensor cstar hcstar
  have inc_vector : ∀ {d : ℕ} (M : ABKModel d)
    (n m : ℤ) (z y e' ξ : Vec d) (_hm : n + 2 ≤ m)
    (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (_hyz : y ∈ cube z (m - 2))
    (obs : Observation d n)
    (_he : obs.isSome → Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d),
    vecDot (observationVector M n e' obs z m y ω) ξ =
      observationValue n e' obs y
        (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
        (harmonicCubeGrad M z m ω ξ) := by
    intro k M n m z y e' ξ hm hz hy hyz obs he ω
    exact Model.observationVector_dot M n m hm z y e' hz hy hyz obs
      (fun h ↦ by rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, he h, one_pow]) ω ξ
  have obs_control : ∀ (d : ℕ) [NeZero d],
    ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
    (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
    (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
    y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
    ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
    υ ∈ cube 0 0 → ∀ (u : Ω → H1Function (cube z m)),
    (∀ ω, ContinuousOn (u ω).toFun (cube z m)) →
    Measurable (fun t : Ω × {x : Vec d // x ∈ cube z m} ↦ u t.1 t.2.1) →
    ∀ q : ℝ, 1 ≤ q →
    let K := {x : Vec d | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
    let yυ := y + (3 : ℝ) ^ n • υ
    max (eLpNorm (fun ω ↦ vecDot e' (volumeAverageVec (cube y n) (u ω).grad)) (ENNReal.ofReal q) μ)
      (eLpNorm (fun ω ↦ u ω (yυ + r • e') - u ω yυ) (ENNReal.ofReal q) μ / ENNReal.ofReal r) ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ (-n)) *
        ⨆ x ∈ K, eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ := by
    intro k hk
    cases k with
    | zero => exact (hk.out rfl).elim
    | succ k =>
      obtain ⟨C, hC, H⟩ := Model.observation_eLpNorm_le k
      refine ⟨C, hC, ?_⟩
      intro Ω _ μ _ n m z y e' hm hz hy hyz he r υ hr hr' hυ u hu hU q hq K yυ
      classical
      let U := cube z m
      have hB : MeasurableSet U := (Model.cube_isDomain z m).1.measurableSet
      let v (ω : Ω) : H1Function U :=
        { u ω with
          toFun := U.indicator (u ω).toFun
          memL2 := (memLp_congr_ae ((ae_restrict_mem hB).mono fun _ hx ↦
            Set.indicator_of_mem hx _)).2 (u ω).memL2
          hasWeakGradient := fun i φ hφ hc hs ↦
            (setIntegral_congr_fun hB fun x hx ↦ by rw [Set.indicator_of_mem hx]).trans
              ((u ω).hasWeakGradient i φ hφ hc hs) }
      have hv : ∀ ω, ContinuousOn (v ω).toFun U := fun ω ↦
        (hu ω).congr fun _ hx ↦ Set.indicator_of_mem hx _
      have hV : Measurable (fun t : Ω × Vec (k + 1) ↦ (v t.1).toFun t.2) := by
        have hdom : MeasurableSet {t : Ω × Vec (k + 1) | t.2 ∈ U} := measurable_snd hB
        have hrestrict : Measurable (fun t : {t : Ω × Vec (k + 1) | t.2 ∈ U} ↦
            (u t.val.1).toFun t.val.2) :=
          hU.comp ((measurable_fst.comp measurable_subtype_coe).prodMk
            ((measurable_snd.comp measurable_subtype_coe).subtype_mk (h := fun t ↦ t.property)))
        simpa only [v, Set.indicator, Set.mem_ofPred_eq, dite_eq_ite] using
          hrestrict.dite (g := fun _ ↦ (0 : ℝ)) measurable_const hdom
      have hgeo := Model.observationWindow_geometry n m z y e' υ r hm hz hy hyz he hr hr' hυ
      have hsub : cube z (m - 1) ⊆ U := by
        rw [Prelim.cube_subset_cube_iff (by omega : m - 1 ≤ m), sub_self, norm_zero, mul_zero, sub_nonneg]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hK := hgeo.1.trans hsub
      have h := H n m z y e' υ r hm hz hy hyz he hr hr' hυ μ v hv hV q hq
      simp only [v, Set.indicator_of_mem (hK hgeo.2.2.1), Set.indicator_of_mem (hK hgeo.2.2.2),
        Set.indicator_of_mem (hK (Subtype.property _))] at h
      have heq : K = Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n) := by
        ext x
        change (∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6) ↔ dist x y ≤ _
        rw [show 5 * (3 : ℝ) ^ n / 6 = 5 / 6 * (3 : ℝ) ^ n by ring,
          dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
        simp only [Pi.sub_apply, Real.norm_eq_abs]
      rw [heq, ← iSup_subtype'' (Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n))
        (fun x ↦ eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ)]
      exact h
  have hscalar := sigmaBar_approximation d hd
  have hreg := localized_regularity d hd cstar hcstar
  have hnormalized := e_errors_normalized d hd
  have comparison := Startup.startup_real_moment_comparison_of_inputs d hd J cstar hcstar local_response
    hscalar weighted_excess hreg affine_bounds hnormalized fresh_moments inc_vector obs_control
  have hfm := fresh_multiplier d hd J hJ cstar hcstar
  exact Startup.startup_of_inputs d hd J hJ cstar hcstar local_response
    hscalar weighted_excess hreg affine_bounds hnormalized fresh_moments inc_vector obs_control
    (Startup.startup_base_comparison_of_inputs d J cstar comparison)
    (Startup.startup_multiplier_of_inputs d J cstar comparison fresh_moments hfm)
    (Startup.startup_positive_of_inputs d J cstar comparison fresh_moments hfm)

end AZCondensed.Assembly
