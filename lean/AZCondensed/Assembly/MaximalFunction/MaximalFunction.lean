module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import AZCondensed.Frozen.Defs.homogenizationError
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import AZCondensed.Maximal.FunctionA2.MaximalFunction
import AZCondensed.Maximal.Elementary2.Restriction
import AZCondensed.Maximal.FunctionB2.MaximalMeasurability
import AZCondensed.Prelim.DeGiorgi.AtomPartition
import AZCondensed.Prelim.DeGiorgi.DirichletMap
import AZCondensed.Prelim.Necas3.DualOsc
import AZCondensed.Prelim.Necas3.Pairing
import AZCondensed.Prelim.Necas32.DescendantError
import AZCondensed.Maximal.Elementary2.AffineInputs
import AZCondensed.Local.OneCube.PartitionComparison
import AZCondensed.Model.Obs2.Observations
import all AZCondensed.Model.Meas.Pullback -- for the localShellSigma equation
import AZCondensed.Model.Obs.Measurable
import AZCondensed.Model.Obs.Geometry
import AZCondensed.Model.Solution.InteriorRepresentative
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.TwoLevel.StartupB.Measurable

/-! # Second moment of the spatial maximal average -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise

namespace AZCondensed.Assembly

private theorem maximal_observationWindow_eq {d : ℕ} (y : Vec d) (n : ℤ) :
    {x : Vec d | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6} =
      Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n) := by
  ext x
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, Real.norm_eq_abs]
  rw [show 5 * (3 : ℝ) ^ n / 6 = 5 / 6 * (3 : ℝ) ^ n by ring]

private theorem maximal_observationCube_subset {d : ℕ} (z : Vec d) (m : ℤ) :
    cube z (m - 1) ⊆ cube z m := by
  rw [Prelim.cube_subset_cube_iff (by omega : m - 1 ≤ m), sub_self, norm_zero,
    mul_zero, sub_nonneg]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

private theorem maximal_increment_offset_continuous {d : ℕ} (M : ABKModel d)
    (n m : ℤ) (z y e' : Vec d) (hm : n + 2 ≤ m)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (hyz : y ∈ cube z (m - 2)) (he : Book.Ch02.vecNorm e' = 1)
    (r : ℝ) (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (ω : ℤ → ShellField d) :
    Continuous (fun υ : cube (0 : Vec d) 0 ↦
      observationVector M n e' (some ⟨(r, υ.val), hr.1, hr.2, υ.property⟩) z m y ω) := by
  let U := cube z m
  let V := cube (0 : Vec d) 0
  let x₀ (υ : V) := y + (3 : ℝ) ^ n • υ.val
  let x₁ (υ : V) := x₀ υ + r • e'
  have hx (υ : V) : x₀ υ ∈ U ∧ x₁ υ ∈ U := by
    obtain ⟨hK, _, h₀, h₁⟩ := Model.observationWindow_geometry n m z y e' υ.val r
      hm hz hy hyz he hr.1 hr.2 υ.property
    exact ⟨maximal_observationCube_subset z m (hK h₀),
      maximal_observationCube_subset z m (hK h₁)⟩
  change Continuous (fun υ : V ↦ _)
  apply continuous_pi
  intro i
  let ξ : Vec d := Pi.single i 1
  let u := shrinkingAverageLimit (harmonicCubeFun M z m ω ξ)
  have hu : ContinuousOn u U :=
    (harmonicCubeFun_continuousRepresentative M z m ω ξ).1
  have h₀ : Continuous x₀ := continuous_const.add
    (continuous_subtype_val.const_smul ((3 : ℝ) ^ n) :
      Continuous (fun υ : V ↦ (3 : ℝ) ^ n • (υ.val : Vec d)))
  have h₁ : Continuous x₁ := h₀.add continuous_const
  exact ((hu.comp_continuous h₁ (fun υ ↦ (hx υ).2)).sub
    (hu.comp_continuous h₀ (fun υ ↦ (hx υ).1))).div_const r

private theorem maximal_measurable_swap_uncurry {Ω V E : Type*}
    [MeasurableSpace Ω] [TopologicalSpace V] [TopologicalSpace.MetrizableSpace V] [MeasurableSpace V]
    [SecondCountableTopology V] [OpensMeasurableSpace V] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {F : V → Ω → E} (hc : ∀ ω, Continuous (fun υ ↦ F υ ω))
    (hm : ∀ υ, Measurable (F υ)) :
    Measurable (fun t : Ω × V ↦ F t.2 t.1) :=
  (measurable_uncurry_of_continuous_of_measurable hc hm).comp measurable_swap

private theorem maximal_increment_joint_measurable {d : ℕ} (M : ABKModel d)
    (n m : ℤ) (z y e' : Vec d) (hm : n + 2 ≤ m)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (hyz : y ∈ cube z (m - 2)) (he : Book.Ch02.vecNorm e' = 1)
    (r : ℝ) (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) :
    Measurable (fun t : (ℤ → ShellField d) × cube (0 : Vec d) 0 ↦
      observationVector M n e' (some ⟨(r, t.2.val), hr.1, hr.2, t.2.property⟩) z m y t.1) := by
  let V := cube (0 : Vec d) 0
  let F (υ : V) (ω : ℤ → ShellField d) :=
    observationVector M n e' (some ⟨(r, υ.val), hr.1, hr.2, υ.property⟩) z m y ω
  have hF (ω : ℤ → ShellField d) : Continuous (fun υ ↦ F υ ω) :=
    maximal_increment_offset_continuous M n m z y e' hm hz hy hyz he r hr ω
  have hsection (υ : V) : Measurable (F υ) :=
    TwoLevel.measurable_startup_observation_of_inner M n m z y e'
      (some ⟨(r, υ.val), hr.1, hr.2, υ.property⟩) hm hyz he
  change Measurable (fun t : (ℤ → ShellField d) × V ↦ F t.2 t.1)
  exact maximal_measurable_swap_uncurry (F := F) hF hsection

private theorem maximal_observation_inputs (d : ℕ) (hd : 2 ≤ d) :
  let shellRestrictionSigma (L : ℤ) (U : Set (Vec d)) : MeasurableSpace (ℤ → ShellField d) :=
    ⨆ k ≤ L, ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance
  let completedShellRestrictionSigma (M : ABKModel d) (L : ℤ) (U : Set (Vec d)) :
      MeasurableSpace (ℤ → ShellField d) :=
    shellRestrictionSigma L U ⊔ MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
  let observationNeighborhood (y : Vec d) (n : ℤ) : Set (Vec d) :=
    {x | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
  ∀ [NeZero d],
  ∃ C : ℝ, 0 < C ∧
  (∀ (M : ABKModel d) (γ cstar : ℝ)
  (_hM : IsShellModel M γ cstar) (n m : ℤ) (z y e' : Vec d) (_hm : n + 2 ≤ m)
  (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
  (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
  (_hyz : y ∈ cube z (m - 2)),
  Measurable (observationVector M n e' none z m y) ∧
  @Measurable _ _ (completedShellRestrictionSigma M m (cube z m)) _
    (observationVector M n e' none z m y) ∧
  (Book.Ch02.vecNorm e' = 1 →
    observationNeighborhood y n ⊆ cube z (m - 1) ∧
    ∀ r : ℝ, ∀ hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1),
    let f := fun t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0} ↦
      observationVector M n e' (some ⟨(r, t.2.1), hr.1, hr.2, t.2.2⟩) z m y t.1
    Measurable f ∧ @Measurable _ _ ((completedShellRestrictionSigma M m (cube z m)).prod inferInstance) _ f)) ∧
  (∀ (M : ABKModel d) (γ cstar : ℝ)
  (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
  (n m : ℤ) (z : Fin d → ℤ) (e e' : Vec d) (_hm : n + 2 ≤ m)
  (_he : Book.Ch02.vecNorm e = 1) (_he' : e' ≠ 0) (p : ℝ) (_hp : 1 ≤ p),
  observationMoment M n e' none p m z =
    ENNReal.ofReal (Book.Ch02.vecNorm e' ^ p) * structureFunction M n e e' p m) ∧
  (∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
  (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
  (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
  y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
  ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
  υ ∈ cube 0 0 → ∀ u : H1Function (cube z m), ContinuousOn u.toFun (cube z m) →
  let K := observationNeighborhood y n
  let yυ := y + (3 : ℝ) ^ n • υ
  max |vecDot e' (volumeAverageVec (cube y n) u.grad)| (|u (yυ + r • e') - u yυ| / r) ≤
    C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K))) ∧
  (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
  ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
  (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
  (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
  y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
  ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
  υ ∈ cube 0 0 → ∀ (u : Ω → H1Function (cube z m)),
  (∀ ω, ContinuousOn (u ω).toFun (cube z m)) →
  Measurable (fun t : Ω × {x : Vec d // x ∈ cube z m} ↦ u t.1 t.2.1) →
  ∀ q : ℝ, 1 ≤ q →
  let K := observationNeighborhood y n
  let yυ := y + (3 : ℝ) ^ n • υ
  max (eLpNorm (fun ω ↦ vecDot e' (volumeAverageVec (cube y n) (u ω).grad)) (ENNReal.ofReal q) μ)
    (eLpNorm (fun ω ↦ u ω (yυ + r • e') - u ω yυ) (ENNReal.ofReal q) μ / ENNReal.ofReal r) ≤
    ENNReal.ofReal (C * (3 : ℝ) ^ (-n)) *
      ⨆ x ∈ K, eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ) := by
  intro _
  obtain ⟨C, hC, hmeas, hcell, hbounds⟩ := Model.observations d hd
  refine ⟨C, hC, ?_, ?_, ?_, ?_⟩
  · intro M γ c hM n m z y e' hm hz hy hyz
    have h := hmeas M n m z y e' hm hz hy hyz
    refine ⟨TwoLevel.measurable_startup_observationVector M n m z y e' none
      (Model.observation_cube_subset hm hyz) (fun _ hnone ↦ by cases hnone),
      h.1, ?_⟩
    · intro he
      have hzero : (0 : Vec d) ∈ cube 0 0 := by
        rw [Prelim.mem_cube_iff_coord]
        simp
      have hlt : (3 : ℝ) ^ (n - 2) < (3 : ℝ) ^ (n - 1) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [maximal_observationWindow_eq]
        exact (hbounds n m z y e' 0 _ hm hz hy hyz he hlt le_rfl hzero).1
      · intro r hr
        refine ⟨?_, h.2 he r hr.1 hr.2⟩
        exact maximal_increment_joint_measurable M n m z y e' hm hz hy hyz he r hr
  · intro M γ c hM hR n m z e e' hm he he' p hp
    exact hcell M n m _ e e' p hR hm ⟨z, rfl⟩ he he' hp
  · intro n m z y e' hm hz hy hyz he r υ hr hr' hυ u hu
    let K := Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n)
    have h := hbounds n m z y e' υ r hm hz hy hyz he hr hr' hυ
    have hb : Bornology.IsBounded (u.toFun '' K) :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        (hu.mono (h.1.trans (maximal_observationCube_subset z m)))).isBounded
    dsimp only
    rw [maximal_observationWindow_eq, ← Real.diam_eq hb]
    exact h.2.1 u hu
  · intro Ω _ μ _ n m z y e' hm hz hy hyz he r υ hr hr' hυ u hu hm' q hq
    dsimp only
    rw [maximal_observationWindow_eq, ← iSup_subtype'' _
      (fun x ↦ eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ)]
    exact (hbounds n m z y e' υ r hm hz hy hyz he hr hr' hυ).2.2 μ u hu hm' q hq

/-- Proposition 6.3, using the section statements for localized regularity and the centered
homogenization moment. -/
theorem maximal_function_of_inputs
    (homogenization_inputs : ∀ (d : ℕ), 2 ≤ d →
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
    (localized_regularity : ∀ (d : ℕ), 2 ≤ d →
      ∀ cstar : ℝ, (0 < cstar ∧ cstar ≤ 3 / 2) →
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
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
      p * Real.sqrt γ ≤ (blockLength γ : ℝ) ^ (-(1 / 2 : ℝ)) →
      Real.sqrt (p * γ) ≤ (γ / blockLength γ) ^ (1 / 4 : ℝ) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
    ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ,
      let g := ladderScale g₀ (blockLength γ)
      let S := fun m ↦ observationMoment M n e' obs p m 0
      let R := maximalAverage M n e' obs p
      let μ := M.P.toMeasure.completion
      (∀ (m : ℤ) (y : Fin d → ℤ), n + 2 ≤ m → AEMeasurable (R m y) μ) ∧
      (⨆ a : Fin (k + 1), (∫⁻ ω, (R (g a) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p))) ≤
        ENNReal.ofReal C * max 1 (⨆ a : Fin (k + 1), (S (g a)) ^ (1 / p)) ∧
      (maximalHistory S n g₀ (blockLength γ) k →
        ∀ (y : Fin d → ℤ) (X : (ℤ → ShellField d) → ℝ), AEMeasurable X μ →
          (∀ᵐ ω ∂μ, 0 ≤ X ω) →
          (∫⁻ ω, (ENNReal.ofReal (X ω) * R (g k) y ω) ^ p ∂μ) ^ (1 / p) ≤
            (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ∧
          (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤
            ENNReal.ofReal C * (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (S (g k)) ^ (1 / p)) := by
  refine Maximal.maximal_function_of_inputs.{0} d hd cstar hcstar localized_regularity ?_ ?_ ?_
  · refine exists_restriction_affine_approximation_of_inputs d cstar
      (fun {_} ↦ homogenizationError_subcube_bounds) dirichlet_map_linear_measurable ?_ ?_
    · intro dim _
      refine forced_partition_comparison_of_inputs ?_ Maximal.affine_homogenization_error_hasSum
        (Necas.exists_abs_poisson_pairing_le dim) ?_ homogenizationError_subcube_bounds
        (Necas.exists_poisson_l2_le_besov dim)
      · intro z n a ha ν σ hν hσ hsym b hb f
        let Q : Book.Ch02.Domain dim := ⟨cube z n, by
          rw [Prelim.cube_eq_axisCube]
          exact isOpenBoundedConvexDomain_axisCube _ _, (Model.cube_isDomain z n).2.2⟩
        exact Prelim.homogenizationAtom_flux_bound Q a ha ν σ hν hσ hsym b hb f
      · intro z n a ha ν σ hν hσ hsym I _ P hP hdisj hcover
        exact (Prelim.homogenizationAtom_partition_le z n a ha ν σ hν hσ hsym
          I P hP hdisj hcover).1
    · intro hd'
      obtain ⟨J, hJ, h⟩ := homogenization_inputs d hd'
      refine ⟨J, hJ, fun c hc hc' ↦ ?_⟩
      obtain ⟨C, δ, hC, hδ, hδ', hbound⟩ := h c ⟨hc, hc'⟩
      refine ⟨C, δ, hC, hδ, hδ', ?_⟩
      intro γ hγ hsmall M hM hR z m L q hq hqγ
      obtain ⟨_, _, hmeas, hmoment, _⟩ := hbound γ hγ hsmall M hM hR z m L q hq hqγ
      exact ⟨hmeas, hmoment⟩
  · exact maximal_observation_inputs d hd
  · intro M γ c hM hR n m hm p hp hpr e' he' obs z
    exact Maximal.measurable_maximalAverage_local M n m hm p
      (zero_lt_two.trans_le hp) e' he' obs z

end AZCondensed.Assembly
