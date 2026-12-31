module

public import AZCondensed.Frozen.Defs.taylorRemainder
public import AZCondensed.TwoLevel.StartupB.TopVariables
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Frozen.Defs.blockLength
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.TwoLevel.StartupB.Integrability
import AZCondensed.TwoLevel.StartupB.Identities
import AZCondensed.TwoLevel.StartupB.Normalization
import AZCondensed.TwoLevel.StartupB.Taylor
import AZCondensed.TwoLevel.StartupB.TopAverage
import AZCondensed.TwoLevel.StartupB.Grid

/-! # The bound on the signed Taylor remainder

The integration step follows the pattern of `AnomalousScaling/Proof/Recurrence/ErrorIntegral.lean`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Provider.Annular
open scoped ENNReal

namespace AZCondensed.TwoLevel

private theorem abs_startup_taylor_with_defect {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 2 ≤ p) (a w σ r : E) :
    let β := σ + r
    let Y := ‖w - a‖ + ‖β‖
    |‖w + β‖ ^ p - ‖w‖ ^ p - p * (‖a‖ ^ (p - 2) * inner ℝ a σ)| ≤
      p * (‖a‖ ^ (p - 1) * ‖r‖) + p ^ 2 * ((‖a‖ + Y) ^ (p - 2) * Y ^ 2) := by
  intro β Y
  have hp0 : 0 ≤ p := by linarith only [hp]
  have h := (top_vector_taylor hp a (w - a) β).2.2
  rw [show a + (w - a) = w by abel] at h
  have hterm : |p * (‖a‖ ^ (p - 2) * inner ℝ a r)| ≤ p * (‖a‖ ^ (p - 1) * ‖r‖) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg a) _)]
    calc
      _ ≤ p * (‖a‖ ^ (p - 2) * (‖a‖ * ‖r‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (Real.rpow_nonneg (norm_nonneg a) _)) hp0
      _ = _ := by
        by_cases ha : a = 0
        · subst a
          simp only [norm_zero, zero_mul, mul_zero, Real.zero_rpow (by linarith only [hp] : p - 1 ≠ 0)]
        · rw [← mul_assoc (‖a‖ ^ (p - 2)), ← Real.rpow_add_one (norm_pos_iff.mpr ha).ne',
            show p - 2 + 1 = p - 1 by ring]
  have he : ‖w + β‖ ^ p - ‖w‖ ^ p - p * (‖a‖ ^ (p - 2) * inner ℝ a σ) =
      (‖w + β‖ ^ p - ‖w‖ ^ p - p * ‖a‖ ^ (p - 2) * inner ℝ a β) +
        p * (‖a‖ ^ (p - 2) * inner ℝ a r) := by
    simp only [β, inner_add_right]
    ring
  rw [he]
  refine ((abs_add_le _ _).trans (add_le_add h hterm)).trans_eq ?_
  dsimp only [Y]
  ring

private theorem startup_vec_inner {d : ℕ} (a b : Vec d) :
    inner ℝ (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 b) = vecDot a b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [vecDot, dotProduct, mul_comm]

private theorem abs_top_taylor_remainder_le_of_integrable
    (e_obs_moment : ∀ (d : ℕ) (γ cstar : ℝ) (M : ABKModel d)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (n m : ℤ) (_hm : n + 2 ≤ m) (p : ℝ) (_hp : 2 ≤ p)
      (_hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
      (e' : Vec d) (_he' : Book.Ch02.vecNorm e' = 1)
      (obs : Observation d n) (z : Fin d → ℤ),
      observationMoment M n e' obs p m z = observationMoment M n e' obs p m 0 ∧
      (∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
        observationMoment M n e' none p m z = structureFunction M n e e' p m))
    (e_inc_vector : ∀ {d : ℕ} (M : ABKModel d)
      (n m : ℤ) (z y e' ξ : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2))
      (obs : Observation d n)
      (_he : obs.isSome → Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d),
      vecDot (observationVector M n e' obs z m y ω) ξ =
        observationValue n e' obs y
          (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
          (harmonicCubeGrad M z m ω ξ))
    {d : ℕ} (γ cstar : ℝ) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (n m L c : ℤ) (hn : n + 2 ≤ c) (hc : c ≤ L) (hL : L ≤ m) (p : ℝ) (hp : 2 ≤ p)
    (hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
    (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) (obs : Observation d n)
    (ss_mean_expansion_integrability :
      Integrable (topPowerIntegrand M n e' obs p m L c) M.P.toMeasure ∧
      Integrable (topMeanIntegrand M n e' obs p m L c) M.P.toMeasure ∧
      Integrable (firstVariationIntegrand M n e' obs p m L c) M.P.toMeasure ∧
      Integrable (fun ω ↦ topPowerIntegrand M n e' obs p m L c ω -
        topMeanIntegrand M n e' obs p m L c ω - firstVariationIntegrand M n e' obs p m L c ω)
        M.P.toMeasure ∧
      Integrable (topDefectIntegrand M n e' obs p m L c) M.P.toMeasure ∧
      Integrable (topQuadraticIntegrand M n e' obs p m L c) M.P.toMeasure) :
    |taylorRemainder M n e' obs p m L c| ≤
      p * (∫ ω, topDefectIntegrand M n e' obs p m L c ω ∂M.P.toMeasure) +
      p ^ 2 * (∫ ω, topQuadraticIntegrand M n e' obs p m L c ω ∂M.P.toMeasure) := by
  let F := topPowerIntegrand M n e' obs p m L c
  let G := topMeanIntegrand M n e' obs p m L c
  let H := firstVariationIntegrand M n e' obs p m L c
  let E (ω : ℤ → ShellField d) := F ω - G ω - H ω
  let B₁ := topDefectIntegrand M n e' obs p m L c
  let B₂ := topQuadraticIntegrand M n e' obs p m L c
  obtain ⟨hF, hG, hH, hE, h₁, h₂⟩ := ss_mean_expansion_integrability
  have hS := (top_and_fine_observation_moments_of_inputs e_obs_moment γ cstar M hM hR n m L c
    hn hc hL p hp hp' e' he' obs 0).2
  change observationMoment M n e' obs p m 0 = ∫⁻ ω, ENNReal.ofReal (F ω) ∂M.P.toMeasure at hS
  have hF₀ (ω : ℤ → ShellField d) : 0 ≤ F ω := by
    simp only [F, topPowerIntegrand, tripleAverage,
      latticeAverage_eq_sum (show n ≤ c - 2 by omega),
      latticeAverage_eq_sum (show c - 2 ≤ L - 2 by omega),
      latticeAverage_eq_sum (show L - 2 ≤ m - 2 by omega)]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _)
      (by positivity)) (by positivity)) (by positivity)
  have heq : taylorRemainder M n e' obs p m L c = ∫ ω, E ω ∂M.P.toMeasure := by
    rw [taylorRemainder, hS, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF₀) hF.aestronglyMeasurable]
    change (∫ ω, F ω ∂M.P.toMeasure) - (∫ ω, G ω ∂M.P.toMeasure) - (∫ ω, H ω ∂M.P.toMeasure) = _
    have hFG : Integrable (fun ω ↦ F ω - G ω) M.P.toMeasure := hF.sub hG
    calc
      _ = (∫ ω, F ω - G ω ∂M.P.toMeasure) - (∫ ω, H ω ∂M.P.toMeasure) :=
        congrArg (· - _) (integral_sub hF hG).symm
      _ = _ := (integral_sub hFG hH).symm
  have hbound (ω : ℤ → ShellField d) : |E ω| ≤ p * B₁ ω + p ^ 2 * B₂ ω := by
    let T : (Vec d → Vec d → Vec d → ℝ) →ₗ[ℝ] ℝ := topAverageLinear (show n ≤ c - 2 by omega) hc hL
    let fw (z _z' y : Vec d) := Book.Ch02.vecNorm
      (topObservationW M n e' obs m L z y ω + topObservationBeta M n e' obs m L z y ω) ^ p
    let gw (z _z' y : Vec d) := Book.Ch02.vecNorm (topObservationW M n e' obs m L z y ω) ^ p
    let hw (z z' y : Vec d) := Book.Ch02.vecNorm (topObservationA M n e' obs m L c z z' y ω) ^ (p - 2) *
      vecDot (topObservationA M n e' obs m L c z z' y ω)
        (matVecMul (matTranspose (twoLevelSigma M m L c z z' ω)) (observationVector M n e' obs z' c y ω))
    let bw₁ (z z' y : Vec d) := Book.Ch02.vecNorm (topObservationA M n e' obs m L c z z' y ω) ^ (p - 1) *
      Book.Ch02.vecNorm (defectObservation M n e' obs m L c z z' y ω)
    let bw₂ (z z' y : Vec d) :=
      let Y := topObservationRadius M n e' obs m L c z z' y ω
      (Book.Ch02.vecNorm (topObservationA M n e' obs m L c z z' y ω) + Y) ^ (p - 2) * Y ^ 2
    change |T fw - T gw - p * T hw| ≤ p * T bw₁ + p ^ 2 * T bw₂
    simp only [← smul_eq_mul (α := ℝ), ← map_smul, ← map_sub, ← map_add]
    apply abs_tripleAverage_le (show n ≤ c - 2 by omega) hc hL
    intro i hi j hj k hk
    let z := triadicLatticePoint (L - 2) i
    let z' := z + triadicLatticePoint (c - 2) j
    let y := z' + triadicLatticePoint n k
    let a := topObservationA M n e' obs m L c z z' y ω
    let w := topObservationW M n e' obs m L z y ω
    let β := topObservationBeta M n e' obs m L z y ω
    let s := matVecMul (matTranspose (twoLevelSigma M m L c z z' ω))
      (observationVector M n e' obs z' c y ω)
    let r := defectObservation M n e' obs m L c z z' y ω
    have hβ : β = s + r := observation_pair_decomposition_of_inputs e_inc_vector M n m L c hn hc hL i j k
      ((mem_latticeCubeFinset_iff (show L - 2 ≤ m - 2 by omega) i).1 hi)
      ((mem_latticeCubeFinset_iff (show c - 2 ≤ L - 2 by omega) j).1 hj)
      ((mem_latticeCubeFinset_iff (show n ≤ c - 2 by omega) k).1 hk) e' he' obs ω
    let Y := topObservationRadius M n e' obs m L c z z' y ω
    change |Book.Ch02.vecNorm (w + β) ^ p - Book.Ch02.vecNorm w ^ p -
      p * (Book.Ch02.vecNorm a ^ (p - 2) * vecDot a s)| ≤
      p * (Book.Ch02.vecNorm a ^ (p - 1) * Book.Ch02.vecNorm r) +
      p ^ 2 * ((Book.Ch02.vecNorm a + Y) ^ (p - 2) * Y ^ 2)
    change _ ≤ p * _ + p ^ 2 * ((Book.Ch02.vecNorm a +
      topObservationRadius M n e' obs m L c z z' y ω) ^ (p - 2) *
      topObservationRadius M n e' obs m L c z z' y ω ^ 2)
    rw [topObservationRadius_eq]
    change |Book.Ch02.vecNorm (w + β) ^ p - Book.Ch02.vecNorm w ^ p -
      p * (Book.Ch02.vecNorm a ^ (p - 2) * vecDot a s)| ≤
      p * (Book.Ch02.vecNorm a ^ (p - 1) * Book.Ch02.vecNorm r) +
      p ^ 2 * ((Book.Ch02.vecNorm a + (Book.Ch02.vecNorm (w - a) + Book.Ch02.vecNorm β)) ^ (p - 2) *
        (Book.Ch02.vecNorm (w - a) + Book.Ch02.vecNorm β) ^ 2)
    rw [hβ]
    simpa only [startup_vec_inner, Book.Ch02.vecNorm, WithLp.toLp_add, WithLp.toLp_sub] using
      abs_startup_taylor_with_defect hp
      (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 w) (WithLp.toLp 2 s) (WithLp.toLp 2 r)
  rw [heq]
  refine abs_integral_le_integral_abs.trans ((integral_mono hE.abs
    ((h₁.const_mul p).add (h₂.const_mul (p ^ 2))) hbound).trans_eq ?_)
  change (∫ ω, p * B₁ ω + p ^ 2 * B₂ ω ∂M.P.toMeasure) =
    p * (∫ ω, B₁ ω ∂M.P.toMeasure) + p ^ 2 * (∫ ω, B₂ ω ∂M.P.toMeasure)
  rw [integral_add (h₁.const_mul p) (h₂.const_mul (p ^ 2)), integral_const_mul, integral_const_mul]

/-- Equation (8.9). The signed Taylor remainder is bounded by the observed defect term and the
quadratic displacement term. -/
theorem abs_top_taylor_remainder_le_of_inputs
    {d : ℕ} [NeZero d] (cstar : ℝ)
    (e_obs_moment : ∀ (d : ℕ) (γ cstar : ℝ) (M : ABKModel d)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (n m : ℤ) (_hm : n + 2 ≤ m) (p : ℝ) (_hp : 2 ≤ p)
      (_hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
      (e' : Vec d) (_he' : Book.Ch02.vecNorm e' = 1)
      (obs : Observation d n) (z : Fin d → ℤ),
      observationMoment M n e' obs p m z = observationMoment M n e' obs p m 0 ∧
      (∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
        observationMoment M n e' none p m z = structureFunction M n e e' p m))
    (e_max_general_observation :
      let observationNeighborhood (y : Vec d) (n : ℤ) : Set (Vec d) :=
        {x | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
      ∃ C : ℝ, 0 < C ∧
      ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ u : H1Function (cube z m), ContinuousOn u.toFun (cube z m) →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max |vecDot e' (volumeAverageVec (cube y n) u.grad)| (|u (yυ + r • e') - u yυ| / r) ≤
        C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K)))
    (e_inc_vector : ∀ {d : ℕ} (M : ABKModel d)
      (n m : ℤ) (z y e' ξ : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2))
      (obs : Observation d n)
      (_he : obs.isSome → Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d),
      vecDot (observationVector M n e' obs z m y ω) ξ =
        observationValue n e' obs y
          (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
          (harmonicCubeGrad M z m ω ξ))
    (e_g_fresh_moments :
    ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m : ℤ) (g : ℕ) (U : Set (Vec d)),
      NullMeasurableSet U volume → U ⊆ cube z m → 0 < volume U →
    (∀ x ∈ U, ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - a)) →
    ∀ q : ℝ, 1 ≤ q →
    let L : ℤ := m - g
    let B := C * Real.sqrt q * (sigmaBar M L)⁻¹ *
      Real.sqrt (∑ k ∈ Finset.Ioc L m, (3 : ℝ) ^ (2 * γ * k))
    AEStronglyMeasurable (fun ω ↦ volumeAverageMat U (freshTensor M z m g ω)) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (volumeAverageMat U (freshTensor M z m g ω)))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B ∧
      B ≤ C' * Real.sqrt (q * γ * g) * (3 : ℝ) ^ (γ * g)) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n m L c : ℤ), n + 2 ≤ c → c ≤ L → L ≤ m →
    ∀ p : ℝ, 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
    ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      |taylorRemainder M n e' obs p m L c| ≤
        p * (∫ ω, topDefectIntegrand M n e' obs p m L c ω ∂M.P.toMeasure) +
        p ^ 2 * (∫ ω, topQuadraticIntegrand M n e' obs p m L c ω ∂M.P.toMeasure) := by
  obtain ⟨γ₀, hγ₀, hI⟩ :=
    top_expansion_integrable_of_inputs cstar e_max_general_observation e_inc_vector e_g_fresh_moments
  refine ⟨γ₀, hγ₀, fun γ hγ hγ' M hM hR n m L c hn hc hL p hp hp' e' he' obs ↦ ?_⟩
  exact abs_top_taylor_remainder_le_of_integrable e_obs_moment e_inc_vector γ cstar M hM hR
    n m L c hn hc hL p hp hp' e' he' obs (hI γ hγ hγ' M hM hR n m L c hn hc hL p hp e' he' obs)

end AZCondensed.TwoLevel
