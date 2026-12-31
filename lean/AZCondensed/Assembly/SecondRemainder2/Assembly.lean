module

public import AZCondensed.Frozen.Defs.defectObservation
public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.threeScaleLadder
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.latticeAverage
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
import AZCondensed.Slopes.SecondRemainder.Proposition
import AZCondensed.Maximal.FunctionA2.RestrictionTests
import AZCondensed.TwoLevel.StartupB.History
import AZCondensed.Maximal.Elementary2.Restriction
import AZCondensed.Maximal.Elementary2.Affine
import AZCondensed.Maximal.Elementary2.AffineInputs
import AZCondensed.Maximal.Elementary.Maximum
import AZCondensed.Maximal.Recursion.BasePoint
import AZCondensed.Maximal.FunctionB2.AffineConsequences
import AZCondensed.Prelim.DeGiorgi.AtomPartition
import AZCondensed.Prelim.DeGiorgi.DirichletMap
import AZCondensed.Prelim.Necas32.DescendantError
import AZCondensed.Prelim.Necas3.Pairing
import AZCondensed.Prelim.Necas3.DualOsc
import AZCondensed.Local.OneCube.RotatedChain
import AZCondensed.Local.OneCube.Caccioppoli
import AZCondensed.Local.Iteration.Assembly
import AZCondensed.Slopes.SecondRemainder.PairAlgebra
import AZCondensed.Local.OneCube.PartitionComparison
import AZCondensed.Local.Response.Drift
import AZCondensed.Fresh.AppShell.FreshAverage
import AZCondensed.Fresh.AppShell.FreshIncrement
import AZCondensed.Main.Increments.OffsetGrowth
import AZCondensed.Model.Obs2.Observations
import AZCondensed.Assembly.TwoLevel.FreshShells
import AZCondensed.Frozen.homogenization_inputs
import AZCondensed.Frozen.localized_regularity
import AZCondensed.Local.Chain.Comparison
import AZCondensed.Local.Chain.Energy
import AZCondensed.Local.FreshSum.Oscillation
import AZCondensed.Prelim.LocalCube.Parameters

/-! The second remainder from the section estimate for the maximal function. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form DivergenceFormProcess.Decay
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Assembly

/-- Proposition 8.1 from the statements of the sections. -/
theorem second_remainder_v2_of_inputs (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (maximal_function : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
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
              (S (g k)) ^ (1 / p))) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let S := fun j ↦ observationMoment M n e' obs p j 0
    let scales := threeScaleLadder n g₀ (blockLength γ) J k
    ∀ m L c : ℤ,
    (∃ i : ℕ, scales[i]? = some m ∧ scales[i + 1]? = some L ∧ scales[i + 2]? = some c) →
    ∀ zi ∈ cellIndex d (L - 2) (m - 2), ∀ zj ∈ cellIndex d (c - 2) (L - 2),
    let z : Vec d := (3 : ℝ) ^ (L - 2) • fun i ↦ (zi i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (zj i : ℝ)
    (∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
      AEMeasurable (fun ω ↦ volumeAverageVec (cube z' (c - 2))
        (threeScaleRemainderGrad M m L c z z' ω e)) M.P.toMeasure ∧
      (∫⁻ ω, ENNReal.ofReal |vecDot e' (volumeAverageVec (cube z' (c - 2))
          (threeScaleRemainderGrad M m L c z z' ω e))| ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C * p * γ)) ∧
    (∀ yi ∈ cellIndex d n (c - 2), AEMeasurable (defectObservation M n e' obs m L c z z'
      (z' + (3 : ℝ) ^ n • fun i ↦ (yi i : ℝ))) M.P.toMeasure) ∧
    (maximalHistory S n g₀ (blockLength γ) (k - 1) →
      (∫⁻ ω, ENNReal.ofReal (latticeAverage z' n (c - 2) (fun y ↦
        Book.Ch02.vecNorm (defectObservation M n e' obs m L c z z' y ω) ^ p))
        ∂M.P.toMeasure) ≤ ENNReal.ofReal ((C * p * γ) ^ p) * S c) := by
  let : NeZero d := ⟨by omega⟩
  have inheritBounds {d : ℕ} (z : Vec d) (m l : ℤ) (hlm : l ≤ m)
      (i : Fin d → ℤ) (hi : i ∈ cellIndex d l m)
      (a : CoeffField d) (ha : IsUniformlyElliptic (cube z m) a)
      (ν σ s t : ℝ) (hν : 0 < ν) (hσ : 0 < σ) (hs : 0 < s) (hst : s ≤ t)
      (haSym : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)) :=
    homogenizationError_subcube_bounds z m l hlm i hi a ha ν σ s t hν hσ hs hst haSym
  have partitionComparison (d' : ℕ) [NeZero d'] :=
    forced_partition_comparison_of_inputs
      (fun z n ↦ Maximal.affine_flux_response_bound
        (⟨cube z n, Maximal.affine_cube_domain z n, (Model.cube_isDomain z n).2.2⟩ :
          Book.Ch02.Domain d'))
      Maximal.affine_homogenization_error_hasSum (Necas.exists_abs_poisson_pairing_le d')
      (fun z n a ha ν σ hν hσ hsym I _ P hP hdisj hcover ↦
        (Prelim.homogenizationAtom_partition_le z n a ha ν σ hν hσ hsym I P hP hdisj hcover).1)
      inheritBounds (Necas.exists_poisson_l2_le_besov d')
  have oscillationIteration (d' : ℕ) [NeZero d'] :=
    oscillation_iteration_le_of_inputs d' (forced_caccioppoli_on_cube d')
      inheritBounds (partitionComparison d') (nested_rotCube_oscillation_excess_le d')
  have normalizedErrors (d' : ℕ) (hd' : 2 ≤ d') :
      ∃ J : ℕ, 64 ≤ J ∧
      ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d', IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d') (m L : ℤ) (q : ℝ), 1 ≤ q → q ≤ 3 * γ⁻¹ →
        AEMeasurable (fun ω ↦ homogenizationError z m (1 / 16)
          (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
          (sigmaBar M (min m L))) M.P.toMeasure ∧
        (∫⁻ ω, (ENNReal.ofReal
          (homogenizationError z m (1 / 16)
            (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
            (sigmaBar M (min m L)))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ) *
            ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)) := by
    obtain ⟨J', hJ', h⟩ := homogenization_inputs d' hd'
    refine ⟨J', hJ', ?_⟩
    intro c hc hc'
    obtain ⟨C, γ₀, hC, hγ₀, hγ₄, h⟩ := h c ⟨hc, hc'⟩
    exact ⟨C, γ₀, hC, hγ₀, hγ₄, fun γ hγ hsmall M hM hR z m L q hq hq' ↦
      let hm := h γ hγ hsmall M hM hR z m L q hq hq'
      ⟨hm.2.2.1, hm.2.2.2.1⟩⟩
  have restriction := exists_restriction_affine_approximation_of_inputs d cstar
    inheritBounds dirichlet_map_linear_measurable partitionComparison (normalizedErrors d)
  have basePoint := exists_maximal_base_bound_of_inputs d hd cstar hcstar AZCondensed.localized_regularity (by
    obtain ⟨C, hC, _, _, hobs⟩ := Model.observations.{0} d hd
    refine ⟨C, hC, ?_⟩
    intro n m z y e' hm hz hy hyz he r υ hr hr' hυ u hu
    let K := Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n)
    have heq : observationNeighborhood y n = K := by
      ext x
      change (∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6) ↔ x ∈ K
      rw [show 5 * (3 : ℝ) ^ n / 6 = 5 / 6 * (3 : ℝ) ^ n by ring]
      change _ ↔ dist x y ≤ _
      rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
      simp only [Pi.sub_apply, Real.norm_eq_abs]
    have hK := (hobs n m z y e' υ r hm hz hy hyz he hr hr' hυ).1
    have hsub : cube z (m - 1) ⊆ cube z m := by
      rw [Prelim.cube_subset_cube_iff (by omega : m - 1 ≤ m), sub_self, norm_zero, mul_zero, sub_nonneg]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hb : Bornology.IsBounded (u.toFun '' K) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (hu.mono (hK.trans hsub))).isBounded
    dsimp only
    rw [heq, ← Real.diam_eq hb]
    exact (hobs n m z y e' υ r hm hz hy hyz he hr hr' hυ).2.1 u hu)
  have affineData := affine_data_bounds_of_inputs d inheritBounds cstar
    dirichlet_map_linear_measurable
  obtain ⟨J₀, _, hsep₀, _⟩ := Prelim.exists_homogenization_scale_separation d
  let J' := max J J₀
  have hJJ' : J ≤ J' := le_max_left _ _
  have hJ' : 64 ≤ J' := hJ.trans hJJ'
  have hsep : Provider.MultiscaleEstimate.homogenizationStepConst d ≤
      (J' : ℝ) / (2 * Real.log 3) :=
    hsep₀.trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (le_max_right J J₀)) (by positivity))
  have freshSum := Local.weighted_fresh_oscillation_uniform_le_of_inputs d J' cstar
    (Local.e_local_fresh_comparison d J' cstar hd hJ' hsep hcstar)
    (Local.e_local_energy_osc d J' cstar hd hJ' hcstar) hd hcstar hJ'
  have oscDefect := Maximal.local_affine_oscillation_defect_le_of_inputs
    d hd J' hJ' cstar hcstar oscillationIteration affineData normalizedErrors
  have drift := Local.Response.two_level_difference_size_moment_le_of_inputs d hd J' hJ' cstar hcstar
    oscDefect freshSum (eLpNorm_fresh_tensor_sub_le_of_inputs TwoLevel.fresh_tensor_eq_sum_one_shell_tensor cstar hcstar)
    (eLpNorm_average_fresh_tensor_le_of_inputs TwoLevel.fresh_tensor_eq_sum_one_shell_tensor cstar hcstar)
    (normalizedErrors d hd) (by
      obtain ⟨C, hC, hsmall⟩ := affine_solution_small_error_defect_of_inputs d inheritBounds
        dirichlet_map_linear_measurable
      refine ⟨max C (Real.sqrt d), hC.trans_le (le_max_left _ _), ?_⟩
      intro M ω y j ξ U F u hu
      obtain ⟨hB, hmax⟩ := Maximal.affine_solution_maximum M ω y j ξ
      obtain ⟨hsize, hosc⟩ := max_le_iff.1 ((hmax u hu).trans (ENNReal.ofReal_le_ofReal hB))
      refine ⟨hsize, ?_⟩
      let E := homogenizationError y j (1 / 16) (coeffField M.nu j ω) (sigmaBar M j)
      change _ ≤ _ * _ * min 1 E
      by_cases he : E ≤ 1
      · rw [min_eq_right he, Slopes.pair_oscillationScaled_congr j
          (hu.mono fun x hx ↦ congrArg (· - vecDot ξ x) hx)]
        exact (hsmall M ω y j ξ he).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Book.Ch02.vecNorm_nonneg _))
            (Real.sqrt_nonneg _))
      · rw [min_eq_left (le_of_not_ge he), mul_one]
        exact ((ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg (Real.sqrt_nonneg _) (Book.Ch02.vecNorm_nonneg _))).1 hosc).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Book.Ch02.vecNorm_nonneg _))) (by
      intro A hA
      obtain ⟨C, hC, h⟩ := restriction
      obtain ⟨δ, hδ, h⟩ := h A hA
      refine ⟨C, hC, δ, hδ, fun γ M hM hR hγ hsmall p hp hpmax q hq hqmax y z j i hz hi ↦ ?_⟩
      obtain ⟨D, hDm, hD, hmoment, hpairs⟩ := h γ M hM hR hγ hsmall p hp hpmax q hq hqmax y z j i hz hi
      exact ⟨D, hDm.aemeasurable, hD, hmoment, hpairs.mono fun ω hω u g hu ↦ (hω u g hu).1⟩)
  refine Slopes.second_remainder_of_inputs d hd J hJ cstar hcstar
    (fun M γ c hM _ y z j i hz hgap ω u g hu v hv ↦
      Maximal.restricted_difference_h10_equations M y z j i hz (by
        have hh := Increments.increment_blockLength_one_le M.shellPrefix.gamma_pos
          M.shellPrefix.gamma_le_quarter
        rw [hM.1] at hh
        have : (1 : ℤ) ≤ blockLength γ := by exact_mod_cast hh
        omega) ω u g hu v hv)
    restriction ?_ basePoint (maximal_function d hd cstar hcstar)
    TwoLevel.maximalHistory_at_third_scale

  -- The parent budget depends only on the parent and middle cubes. Apply the
  -- drift estimate with a concentric auxiliary child at the larger gap.
  obtain ⟨C₀, hC₀, hdrift⟩ := drift
  have hJJ'R : (J : ℝ) ≤ J' := Nat.cast_le.mpr hJJ'
  refine ⟨C₀, (max_le_max le_rfl (by gcongr)).trans hC₀, ?_⟩
  intro A hA
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀', H⟩ := hdrift A hA
  refine ⟨C, γ₀, hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγmax p hp hpγ M hM hR n m L c _ hmL hLc hmc a b z z' hz _ hW _ ξ
  have hh : 1 ≤ blockLength γ := by
    have hh := Increments.increment_blockLength_one_le M.shellPrefix.gamma_pos
      M.shellPrefix.gamma_le_quarter
    rw [hM.1] at hh
    exact_mod_cast hh
  have hgap : (J : ℤ) * blockLength γ ≤ (J' : ℤ) * blockLength γ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hJJ') (by omega)
  let c' := L - (J' : ℤ) * blockLength γ
  have hc'L : c' ≤ L := sub_le_self _ (mul_nonneg (by positivity) (by omega))
  have hmc' : m - c' ≤ 3 * (J' : ℤ) * blockLength γ := by
    dsimp [c']
    rw [mul_assoc] at hmc ⊢
    omega
  have hz0 : (0 : Vec d) ∈ cube 0 (L - 2) := by
    rw [Prelim.mem_cube_iff_coord]
    intro i
    rw [sub_self, abs_zero]
    positivity
  have hV : cube z c' ⊆ cube z L := by
    rw [Prelim.cube_subset_cube_iff hc'L, sub_self, norm_zero, mul_zero, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) hc'L
  have hzero : (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = (0 : Vec d) := by
    ext i
    simp
  refine H γ hγ hγmax p hp hpγ M hM hR (c' - 2) m L c' (by omega) hmL
    (by dsimp [c']; omega) hmc' a 0 hz ?_ hW ?_ ξ
  · simpa only [hzero, smul_zero, add_zero, sub_self] using hz0
  · simpa only [hzero, smul_zero, add_zero] using hV

end AZCondensed.Assembly
