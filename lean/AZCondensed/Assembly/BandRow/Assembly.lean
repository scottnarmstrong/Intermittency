module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.firstVariation
public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.growthExponent
public import AZCondensed.Frozen.Defs.freshTensor
public import AZCondensed.Frozen.Defs.threeScaleLadder
public import AZCondensed.Frozen.Defs.defectObservation
public import AZCondensed.Frozen.Defs.latticeAverage
public import AZCondensed.Frozen.Defs.observationTilt
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import AZCondensed.Frozen.Defs.twoLevelSigma
public import AZCondensed.Frozen.Defs.twoLevelSigmaLin
public import AZCondensed.Frozen.Defs.maximalAverage
import AZCondensed.Assembly.BandRow.ComparisonInputs
import AZCondensed.Assembly.BandRow.LinearSlope
import all AZCondensed.Slopes.BandRowA2.SlopeBias -- The shell-scaling input type contains a private proof.
import AZCondensed.Slopes.BandRowA2.Reduction
import AZCondensed.Slopes.BandRowA2.SlopeStatistics
import AZCondensed.Slopes.BandRowB.SignedMean
import AZCondensed.Slopes.BandRowB.Covariance
import AZCondensed.Slopes.BandRowB.Combine
import AZCondensed.Slopes.BandRowB.MatrixReadout
import AZCondensed.Slopes.BandRowB.DirectionalComparison
import AZCondensed.Slopes.BandRowA.Restriction
import AZCondensed.Slopes.Tilt2.MatrixMoments
import AZCondensed.Slopes.Tilt2.MeanGradient
import AZCondensed.Slopes.Tilt2.Ladder
import AZCondensed.Assembly.TiltStability.Observations
import AZCondensed.Assembly.TwoLevel.FreshShells
import AZCondensed.Fresh.AppShell.OneShell
import AZCondensed.Fresh.AppShell.FreshAverage
import AZCondensed.Fresh.Multiplier.Scale
import AZCondensed.Local.Localized.ObservationMoment
import AZCondensed.Local.Localized.Observation
import AZCondensed.Maximal.FunctionA2.RestrictionTests
import AZCondensed.Model.Meas.Observation
import AZCondensed.Model.Obs2.Identity
import AZCondensed.TwoLevel.StartupB.Measurable
import AZCondensed.Prelim.LocalCube.Parameters
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Frozen.maximal_function

/-! Assembly of Proposition 8.4 from the section inputs. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02 Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form DivergenceFormProcess.Decay
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise Topology

namespace AZCondensed.Assembly

private theorem band_row_order_two (B : ℝ) (hB : 0 < B) :
    ∃ δ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ δ → (2 : ℝ) ^ 2 * γ * blockLength γ ≤ B := by
  have ht := Fresh.Multiplier.blockLength_mul_rpow_tendsto_zero (r := 1) one_pos
  have he (γ : ℝ) : (2 : ℝ) ^ 2 * ((blockLength γ : ℝ) * γ ^ (1 : ℝ)) =
      (2 : ℝ) ^ 2 * γ * blockLength γ := by
    rw [Real.rpow_one]
    ring
  have hbase : Tendsto (fun γ : ℝ ↦ (2 : ℝ) ^ 2 * ((blockLength γ : ℝ) * γ ^ (1 : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul ((2 : ℝ) ^ 2)
  have hlim := hbase.congr' (Eventually.of_forall he)
  obtain ⟨δ, hδ, H⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.1 (hlim.eventually (gt_mem_nhds hB))
  exact ⟨δ, hδ, fun γ hγ hγδ ↦ (H (show γ ∈ Set.Ioc 0 δ from ⟨hγ, hγδ⟩)).le⟩

private theorem band_row_observation_dot {d : ℕ} (M : ABKModel d)
    (n m : ℤ) (z y e' ξ : Vec d) (hm : n + 2 ≤ m)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (hyz : y ∈ cube z (m - 2)) (obs : Observation d n)
    (he : obs.isSome → vecNorm e' = 1) (ω : ℤ → ShellField d) :
    vecDot (observationVector M n e' obs z m y ω) ξ =
      observationValue n e' obs y
        (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ)) (harmonicCubeGrad M z m ω ξ) :=
  Model.observationVector_dot M n m hm z y e' hz hy hyz obs
    (fun hs ↦ by rw [← vecNorm_sq_eq_vecNormSq, he hs, one_pow]) ω ξ

section

variable (d J : ℕ) (hd : 2 ≤ d) (hJ : 64 ≤ J)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (startup :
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
            C * p * Real.sqrt γ))
    (conditional_slopes :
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
    let P := M.P.toMeasure
    let sigma := twoLevelSigma M m L c z z'
    let sigmaLin := twoLevelSigmaLin M m L c z z'
    let Z := observationTilt M n e' obs p z' c
    (∃ Sr : ℤ → ShellField d → Mat d,
      (∀ r ∈ Finset.Ioc c m, Measurable (Sr r) ∧
        Integrable (fun ω : ℤ → ShellField d ↦ Sr r (ω r)) P ∧ (∫ ω, Sr r (ω r) ∂P) = 0) ∧
      (∀ᵐ ω ∂P, sigmaLin ω = ∑ r ∈ Finset.Ioc c m, Sr r (ω r)) ∧
      ∀ q : ℝ, 1 ≤ q →
        (∑ r ∈ Finset.Ioc c m, (∫⁻ ω, (ENNReal.ofReal
          (Book.Ch02.matrixOperatorNorm (Sr r (ω r)))) ^ q ∂P) ^ (1 / q)) ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
    AEMeasurable sigma P ∧ AEMeasurable Z P ∧
    (maximalHistory S n g₀ (blockLength γ) (k - 1) →
      (∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
        (∫⁻ ω, ENNReal.ofReal (1 + Z ω) *
          (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (sigma ω))) ^ q ∂P) ^ (1 / q) ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
      (∫⁻ ω, ENNReal.ofReal (1 + Z ω) *
        (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (sigma ω - sigmaLin ω))) ^ (2 : ℝ) ∂P) ^
          (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt p)) ∧
      C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt p) ≤ C * Real.sqrt (γ / blockLength γ)))

include d J hd hJ cstar hcstar startup in
private theorem band_row_scalar_bias :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∃ b : ℤ → ℝ, ∀ j : ℤ,
      |b j| ≤ C * Real.sqrt γ ∧
      ∀ ξ : Vec d,
        Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ)) M.P.toMeasure ∧
        (∫ ω, volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) =
          (1 + b j) • ξ := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C₀, hC₀, C, γ₀, hC, hγ₀, hγ₀', H⟩ :=
    Slopes.mean_cell_gradient_bias_of_startup_of_inputs d hd J hJ cstar hcstar
      startup
  have hC₀pos : 0 < C₀ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hC₀)
  obtain ⟨δ, hδ, hOrder⟩ := band_row_order_two C₀⁻¹ (inv_pos.mpr hC₀pos)
  refine ⟨C₀, hC₀, C, min γ₀ δ, hC, lt_min hγ₀ hδ, (min_le_left _ _).trans hγ₀', ?_⟩
  intro γ hγ hγsmall M hM hR
  let e : Vec d := Pi.single 0 1
  let b (j : ℤ) := (∫ ω, volumeAverageVec (cube 0 (j - 2))
    (harmonicCubeGrad M 0 j ω e) ∂M.P.toMeasure) 0 - 1
  refine ⟨b, fun j ↦ ?_⟩
  obtain ⟨b', hb', hb⟩ := H γ hγ (hγsmall.trans (min_le_left _ _)) 2 le_rfl
    (hOrder γ hγ (hγsmall.trans (min_le_right _ _))) M hM hR j
  have he := congrFun (hb e).2 (0 : Fin d)
  have hbEq : b j = b' := by
    change _ - 1 = _
    rw [he]
    simp [e]
  rw [hbEq]
  exact ⟨hb', hb⟩

include d J hJ cstar conditional_slopes in
private theorem band_row_first_triple_moments :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
        0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
        ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
        ∀ k : ℕ, 3 * J ≤ k →
        let h := blockLength γ
        let S := fun j ↦ observationMoment M n e' obs p j 0
        maximalHistory S n g₀ h (k - 1) →
        let m := ladderScale g₀ h k
        let L := m - h
        let c := m - ((J : ℤ) + 1) * h
        ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
        let z := triadicLatticePoint (L - 2) a
        let z' := z + triadicLatticePoint (c - 2) b
        let sig := twoLevelSigma M m L c z z'
        let U := twoLevelSigmaLin M m L c z z'
        let Z := observationTilt M n e' obs p z' c
        let μ := M.P.toMeasure
        AEMeasurable sig μ ∧
        (∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
          (∫⁻ ω, ENNReal.ofReal (1 + Z ω) * (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (sig ω))) ^ q ∂μ) ^ (1 / q) ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
        (∫⁻ ω, ENNReal.ofReal (1 + Z ω) * (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (sig ω - U ω))) ^ (2 : ℝ) ∂μ) ^
          (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * γ * (p + (h : ℝ) ^ 4 * Real.sqrt p)) ∧
        C * γ * (p + (h : ℝ) ^ 4 * Real.sqrt p) ≤ C * Real.sqrt (γ / h) := by
  obtain ⟨C₀, hC₀, C, γ₀, hC, hγ₀, hγ₀', H⟩ := conditional_slopes
  refine ⟨C₀, C, γ₀, hC₀, zero_lt_one.trans_le hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hsmall p hp hr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk h S hist m L c a ha b hb
  have hγ₄ : γ ≤ 1 / 4 := hM.1 ▸ M.shellPrefix.gamma_le_quarter
  have ht := Slopes.band_row_top_triple n g₀ h J k hJ hk
    (Slopes.tilt_blockLength_pos hγ hγ₄).le hg₀
  obtain ⟨_, hsig, _, H⟩ := H γ hγ hsmall p hp hr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk
    m L c ⟨0, ht⟩ a ha b hb
  refine ⟨hsig, ?_⟩
  have hz : triadicLatticePoint (L - 2) a =
    (3 : ℝ) ^ (L - 2) • (fun i : Fin d ↦ (a i : ℝ)) := rfl
  have hz' : triadicLatticePoint (c - 2) b =
    (3 : ℝ) ^ (c - 2) • (fun i : Fin d ↦ (b i : ℝ)) := rfl
  simp only [hz, hz']
  exact H hist

include d J hd hJ cstar hcstar startup conditional_slopes in
private theorem band_row_signed_covariance :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ k : ℕ, 3 * J ≤ k →
      let h := blockLength γ
      let S := fun j ↦ observationMoment M n e' obs p j 0
      maximalHistory S n g₀ h (k - 1) →
      let m := ladderScale g₀ h k
      let L := m - h
      let c := m - ((J : ℤ) + 1) * h
      ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
      let z := triadicLatticePoint (L - 2) a
      let z' := z + triadicLatticePoint (c - 2) b
      let H := Slopes.observationMatrix M n e' obs p z' c
      let sig := twoLevelSigma M m L c z z'
      let μ := M.P.toMeasure
      letI : NormedAddCommGroup (Mat d) := Matrix.instL2OpNormedAddCommGroup
      letI : SeminormedAddCommGroup (Mat d) :=
        (Matrix.instL2OpNormedAddCommGroup (𝕜 := ℝ) (m := Fin d) (n := Fin d)).toSeminormedAddCommGroup
      letI : NormedSpace ℝ (Mat d) := Matrix.instL2OpNormedSpace
      letI : ContinuousENorm (Mat d) := SeminormedAddGroup.toContinuousENorm
      let F (ω : ℤ → ShellField d) := ∑ i : Fin d, ∑ j : Fin d, sig ω i j * (H ω - ∫ ω', H ω' ∂μ) i j
      Integrable H μ ∧ Integrable F μ ∧ |∫ ω, F ω ∂μ| ≤ C * p * γ * (S c).toReal := by
  let : NeZero d := ⟨by omega⟩
  have observations := tilt_stability_observations.{0}
  have hmax := AZCondensed.maximal_function d hd cstar hcstar
  have hmoment := observationMoment_eq_of_inputs (fun M _ _ _ hR n m z e e' hm he he' p hp ↦
    Model.cell_observation_moment_eq M n m _ e e' p hR hm ⟨z, rfl⟩ he he' hp)
  have hmeans := fun (M : ABKModel d) ↦ affine_observation_average_bounds_of_inputs
    (@band_row_observation_dot) M
  have hcomparison (C₁ : ℝ) (hC₁ : 1 ≤ C₁) :=
    Slopes.directional_observation_comparison_of_inputs d J hd hJ C₁ cstar hC₁
      (observations d) (band_row_affine_oscillation d J hd hJ cstar hcstar)
      (band_row_restriction_witness d cstar) (band_row_observation_dot (d := d)) hmax
      (Slopes.cell_difference_weak_equation_of_inputs (fun M γ _ hs _ y z j i hz hgap ω u g hu v hv ↦
        Maximal.restricted_difference_h10_equations M y z j i hz
          (by
            have hh := Slopes.tilt_blockLength_pos (show 0 < γ from hs.1 ▸
              M.shellPrefix.gamma_pos)
              (show γ ≤ 1 / 4 from hs.1 ▸ M.shellPrefix.gamma_le_quarter)
            omega) ω u g hu v hv))
  have hfluct := Slopes.fine_cell_matrix_fluctuation_of_inputs d J hd hJ cstar
    (observations d) hmeans hmax (by
      obtain ⟨C₀, hC₀, H⟩ := startup
      obtain ⟨C, γ₀, hC, hγ₀, hγ₀', H⟩ := H 0 le_rfl
      refine ⟨C₀, C, γ₀, hC₀, zero_lt_one.trans_le hC, hγ₀, hγ₀', ?_⟩
      intro γ hγ hγsmall p hp hr M hM hR n g hg a ha e' he' obs y m η
      have hy : y ∈ cube 0 (m - 2) := by
        rw [cube, zero_vadd]
        exact ha
      refine ⟨(TwoLevel.measurable_startup_observation_of_inner M n m 0 y e' obs
        (by dsimp only [m]; omega) hy he').aemeasurable, ?_⟩
      have hg' : (m - (n + 2)).toNat = g := by dsimp only [m]; omega
      simpa only [freshPairMatrix, hg', add_sub_cancel_right] using
        (H γ hγ hγsmall p hp hr M hM hR n e' he' obs g hg).1 a ha |>.2)
    hmoment hcomparison
  exact Slopes.slope_cell_matrix_covariance_of_inputs d J hJ cstar
    (observations d) (band_row_linear_slope d J hd hJ cstar hcstar) hmoment (by
      simpa only [Slopes.observationMatrix_eq_latticeAverage] using hfluct)
    (by simpa only [matrixOperatorNorm_eq_l2_opNorm] using
      band_row_first_triple_moments d J hJ cstar conditional_slopes)

end

section

variable (d : ℕ) (hd : 2 ≤ d)
    (startup : ∀ (d : ℕ) (_hd : 2 ≤ d) (J : ℕ) (_hJ : 64 ≤ J)
    (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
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
            C * p * Real.sqrt γ))
    (second_remainder : ∀ (d : ℕ) (_hd : 2 ≤ d) (J : ℕ) (_hJ : 64 ≤ J)
    (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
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
        ∂M.P.toMeasure) ≤ ENNReal.ofReal ((C * p * γ) ^ p) * S c))
    (conditional_slopes : ∀ (d : ℕ) (_hd : 2 ≤ d),
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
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
    let P := M.P.toMeasure
    let sigma := twoLevelSigma M m L c z z'
    let sigmaLin := twoLevelSigmaLin M m L c z z'
    let Z := observationTilt M n e' obs p z' c
    (∃ Sr : ℤ → ShellField d → Mat d,
      (∀ r ∈ Finset.Ioc c m, Measurable (Sr r) ∧
        Integrable (fun ω : ℤ → ShellField d ↦ Sr r (ω r)) P ∧ (∫ ω, Sr r (ω r) ∂P) = 0) ∧
      (∀ᵐ ω ∂P, sigmaLin ω = ∑ r ∈ Finset.Ioc c m, Sr r (ω r)) ∧
      ∀ q : ℝ, 1 ≤ q →
        (∑ r ∈ Finset.Ioc c m, (∫⁻ ω, (ENNReal.ofReal
          (Book.Ch02.matrixOperatorNorm (Sr r (ω r)))) ^ q ∂P) ^ (1 / q)) ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
    AEMeasurable sigma P ∧ AEMeasurable Z P ∧
    (maximalHistory S n g₀ (blockLength γ) (k - 1) →
      (∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
        (∫⁻ ω, ENNReal.ofReal (1 + Z ω) *
          (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (sigma ω))) ^ q ∂P) ^ (1 / q) ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
      (∫⁻ ω, ENNReal.ofReal (1 + Z ω) *
        (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (sigma ω - sigmaLin ω))) ^ (2 : ℝ) ∂P) ^
          (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt p)) ∧
      C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt p) ≤ C * Real.sqrt (γ / blockLength γ)))

include d hd startup in
private theorem band_row_direct : ∀ (J : ℕ), 64 ≤ J → ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
      ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      let m : ℤ := n + 2 + g
      ∀ k ∈ cellIndex d n (m - 2),
        let y : Vec d := (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)
        let D := fun ω ↦ observationVector M n e' obs 0 m y ω -
          matVecMul (matTranspose (1 + volumeAverageMat (cube y n) (freshTensor M 0 m g ω))) e'
        AEMeasurable D M.P.toMeasure ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
          (∫⁻ ω, (ENNReal.ofReal (Book.Ch02.vecNorm (D ω))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  intro J hJ cstar hcstar
  obtain ⟨C₀, hC₀, H⟩ := startup d hd J hJ cstar hcstar
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀', H⟩ := H 0 le_rfl
  exact ⟨C₀, hC₀, C, γ₀, hC, hγ₀, hγ₀',
    fun γ hγ hγ' p hp hr M hM hR n e' he' obs g hg ↦
      (H γ hγ hγ' p hp hr M hM hR n e' he' obs g hg).1⟩

include d hd startup second_remainder conditional_slopes in
private theorem band_row_mean_slope :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
        0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∃ b : ℤ → ℝ,
        (∀ (j : ℤ) (ξ : Vec d),
          Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ))
            M.P.toMeasure ∧
          (∫ ω, volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) =
            (1 + b j) • ξ) ∧
        ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
        ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
        ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
        ∀ k : ℕ, 3 * J ≤ k →
        let h := blockLength γ
        let S := fun j ↦ observationMoment M n e' obs p j 0
        maximalHistory S n g₀ h (k - 1) →
        let m := ladderScale g₀ h k
        let L := m - h
        let c := m - ((J : ℤ) + 1) * h
        let μ := M.P.toMeasure
        let sig := twoLevelSigma M m L c
        let V : Mat d := fun i j ↦ latticeAverage 0 (L - 2) (m - 2) (fun z ↦
          latticeAverage z (c - 2) (L - 2) (fun z' ↦
            (@integral (ℤ → ShellField d) (Mat d) Matrix.instL2OpNormedAddCommGroup
              Matrix.instL2OpNormedSpace _ μ (sig z z')) i j))
        letI : SeminormedAddCommGroup (Mat d) :=
          (Matrix.instL2OpNormedAddCommGroup (𝕜 := ℝ) (m := Fin d) (n := Fin d)).toSeminormedAddCommGroup
        letI : Norm (Mat d) :=
          (Matrix.instL2OpNormedAddCommGroup (𝕜 := ℝ) (m := Fin d) (n := Fin d)).toNorm
        letI : ContinuousENorm (Mat d) := SeminormedAddGroup.toContinuousENorm
        (∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b' ∈ cellIndex d (c - 2) (L - 2),
          let z := triadicLatticePoint (L - 2) a
          let z' := z + triadicLatticePoint (c - 2) b'
          Integrable (sig z z') μ) ∧
        ‖V - (b m - b L) • (1 : Mat d)‖ ≤ C * p * γ := by
  let : NeZero d := ⟨by omega⟩
  have shellSum := TwoLevel.fresh_tensor_eq_sum_one_shell_tensor (d := d)
  have shellSpec := one_shell_tensor_spec (d := d)
  have observations := tilt_stability_observations.{0}
  have meanScalar (J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :=
    band_row_scalar_bias d J hd hJ cstar hcstar (startup d hd J hJ cstar hcstar)
  have remainder J hJ cstar hcstar := second_remainder d hd J hJ cstar hcstar
  have slopes := conditional_slopes d hd
  obtain ⟨Jmean, hJmean, hmean⟩ := Slopes.mean_slope_average_and_bias_gap_of_inputs
    shellSum shellSpec (observations d) meanScalar (band_row_direct d hd startup) remainder slopes
  refine ⟨Jmean, hJmean, ?_⟩
  intro J hJ cstar hcstar
  obtain ⟨C₀, hC₀, C, γ₀, hC, hγ₀, hγ₀', H⟩ := hmean J hJ cstar hcstar
  refine ⟨C₀, C, γ₀, hC₀, zero_lt_one.trans_le hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hsmall M hM hR
  obtain ⟨b, hb, H⟩ := H γ hγ hsmall M hM hR
  refine ⟨b, hb, ?_⟩
  intro p hp hr n e' he' obs g₀ hg₀ hg₁ k hk h S hist m L c μ sig V
  obtain ⟨hi, hbound, _⟩ := H p hp hr n e' he' obs g₀ hg₀ hg₁ k hk hist
  refine ⟨fun a ha b hb ↦ band_row_integrable_opNorm (hi a ha b hb), ?_⟩
  rw [← matrixOperatorNorm_eq_l2_opNorm]
  dsimp only [V]
  simp only [band_row_integral_opNorm_eq]
  exact hbound

include d hd startup second_remainder conditional_slopes in
private theorem band_row_signed_mean :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
      ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
      ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ b : ℤ → ℝ,
      (∀ (j : ℤ) (ξ : Vec d),
        Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ))
          M.P.toMeasure ∧
        (∫ ω, volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) =
          (1 + b j) • ξ) ∧
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ k : ℕ, 3 * J ≤ k →
      let h := blockLength γ
      let S := fun j ↦ observationMoment M n e' obs p j 0
      maximalHistory S n g₀ h (k - 1) →
      let m := ladderScale g₀ h k
      let L := m - h
      let L' := m - ((J : ℤ) + 1) * h
      Integrable (firstVariationIntegrand M n e' obs p m L L') M.P.toMeasure ∧
      |firstVariation M n e' obs p m L L' -
          p * (b m - b L) * (S L').toReal| ≤ C * p ^ 2 * γ * (S L').toReal := by
  let : NeZero d := ⟨by omega⟩
  have shellSum := TwoLevel.fresh_tensor_eq_sum_one_shell_tensor (d := d)
  have observations := tilt_stability_observations.{0}
  obtain ⟨Jmean, hJmean, hmean⟩ := band_row_mean_slope d hd startup second_remainder conditional_slopes
  obtain ⟨Jslope, hJslope, hslopes⟩ := conditional_slopes d hd
  obtain ⟨Jsep, hJsep, _, _⟩ := Prelim.exists_homogenization_scale_separation d
  refine ⟨max Jsep (max Jmean Jslope), hJsep.trans (le_max_left _ _), ?_⟩
  intro J hJ cstar hcstar
  have hJ' : 64 ≤ J := hJsep.trans ((le_max_left _ _).trans hJ)
  have hJmean' : Jmean ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
  have hJslope' : Jslope ≤ J := (le_max_right _ _).trans ((le_max_right _ _).trans hJ)
  have hconditional := hslopes J hJslope' cstar hcstar
  have hcov := band_row_signed_covariance d J hd hJ' cstar hcstar
    (startup d hd J hJ' cstar hcstar) hconditional
  have hmatrix := Slopes.threeScale_fresh_pair_matrix_moments_of_inputs J hJ' cstar hcstar
    (eLpNorm_average_fresh_tensor_le_of_inputs shellSum)
  have hreduction := Slopes.first_band_slope_reduction_of_inputs hd J hJ' cstar hcstar
    hmatrix observations hconditional
  have hsigned := Slopes.signed_first_variation_of_inputs d J hJ' cstar hcov
    (hmean J hJmean' cstar hcstar) hreduction
  obtain ⟨C₀, C, γ₀, hC₀, H⟩ := hsigned
  exact ⟨C₀, hC₀, C, γ₀, H⟩

include d hd startup second_remainder conditional_slopes in
/-- Proposition 8.4, with the section premises written out. -/
theorem band_row_of_inputs :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∃ b : ℤ → ℝ,
    (∀ (j : ℤ) (ξ : Vec d),
      Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ))
        M.P.toMeasure ∧
      (∫ ω, volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) =
        (1 + b j) • ξ) ∧
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let h := blockLength γ
    let S := fun j ↦ observationMoment M n e' obs p j 0
    maximalHistory S n g₀ h (k - 1) →
    let m := ladderScale g₀ h k
    let L := m - h
    let L' := m - ((J : ℤ) + 1) * h
    Integrable (firstVariationIntegrand M n e' obs p m L L') M.P.toMeasure ∧
    |firstVariation M n e' obs p m L L' -
        p * (b m - b L) * (S L').toReal| ≤ C * p ^ 2 * γ * (S L').toReal ∧
    |b m - b L| ≤ C * Real.sqrt (γ / h) := by
  let : NeZero d := ⟨by omega⟩
  exact Slopes.signed_first_variation_and_bias_gap_of_inputs
    (TwoLevel.fresh_tensor_eq_sum_one_shell_tensor (d := d)) (one_shell_tensor_spec (d := d))
    (tilt_stability_observations.{0} d)
    (fun J hJ cstar hcstar ↦ band_row_scalar_bias d J hd hJ cstar hcstar (startup d hd J hJ cstar hcstar))
    (band_row_direct d hd startup) (second_remainder d hd) (conditional_slopes d hd) hd
    (band_row_signed_mean d hd startup second_remainder conditional_slopes)

end

end AZCondensed.Assembly
