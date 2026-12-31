module

public import AZCondensed.TwoLevel.StartupA.Pointwise
public import AZCondensed.Frozen.Defs.observationVector
import AZCondensed.TwoLevel.StartupA.Solution
import AZCondensed.TwoLevel.StartupA.Readout
import AZCondensed.TwoLevel.StartupA.Summation
import AZCondensed.Model.Solution.InteriorRepresentative
import Algsuperdiff.Section4.Provider.ExcessDecay.AffineSplitLift
import Algsuperdiff.Section4.Provider.ExcessDecay.GradHSplit
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceGradient
import Homogenization.Ambient.BlockMatrix
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Directional and vector observation defects at the first scales -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal BigOperators Pointwise

namespace AZCondensed.Startup

private noncomputable def startup_replace_h1 {d : ℕ} {U : Set (Vec d)}
    (u : H1Function U) (v : Vec d → ℝ) (hv : u.toFun =ᵐ[volume.restrict U] v) :
    H1Function U :=
  ⟨v, u.grad, (memLp_congr_ae hv).1 u.memL2, u.gradMemL2, fun i φ hs hc hsub ↦ by
    rw [← u.hasWeakGradient i φ hs hc hsub]
    exact integral_congr_ae (hv.mono fun x hx ↦ congrArg (· * (fderiv ℝ φ x) (basisVec i)) hx.symm)⟩

private theorem startup_observation_points {d : ℕ} (y e' υ : Vec d) (n : ℤ)
    (he : Book.Ch02.vecNorm e' = 1) (hυ : υ ∈ cube (0 : Vec d) 0)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ (3 : ℝ) ^ (n - 1)) :
    let z := y + (3 : ℝ) ^ n • υ
    z ∈ Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n) ∧
      z + r • e' ∈ Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n) := by
  intro z
  have hec (j : Fin d) : |e' j| ≤ 1 := by
    rw [← he]
    exact PiLp.norm_apply_le (WithLp.toLp 2 e' : EuclideanSpace ℝ (Fin d)) j
  have hv (j : Fin d) : |υ j| ≤ 1 / 2 := by
    have h := Prelim.mem_cube_iff_coord.1 hυ j
    simpa only [Pi.zero_apply, sub_zero, zpow_zero, mul_one] using h.le
  have hpow : (3 : ℝ) ^ (n - 1) = (3 : ℝ) ^ n / 3 := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
  rw [hpow] at hr'
  constructor
  · rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    change |y j + (3 : ℝ) ^ n * υ j - y j| ≤ _
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ n)]
    have hpow₀ : 0 ≤ (3 : ℝ) ^ n := by positivity
    linarith only [mul_le_mul_of_nonneg_left (hv j) hpow₀, hpow₀]
  · rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    change |y j + (3 : ℝ) ^ n * υ j + r * e' j - y j| ≤ _
    rw [show y j + (3 : ℝ) ^ n * υ j + r * e' j - y j = 3 ^ n * υ j + r * e' j by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ n), abs_of_nonneg hr]
    nlinarith only [mul_le_mul_of_nonneg_left (hv j) (by positivity : 0 ≤ (3 : ℝ) ^ n),
      mul_le_mul_of_nonneg_left (hec j) hr, hr']

private theorem startup_observation_sub_affine {d : ℕ} (M : ABKModel d) (n m : ℤ)
    (y e' ξ : Vec d) (eone : Book.Ch02.vecNorm e' = 1) (obs : Observation d n)
    (ω : ℤ → ShellField d) (u : H1Function (cube (0 : Vec d) m))
    (hU : cube y n ⊆ cube (0 : Vec d) m)
    (t : Vec d) (c : ℝ)
    (hfun : ∀ x ∈ Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n),
      u x = shrinkingAverageLimit (harmonicCubeFun M 0 m ω ξ) x - affineLift y c t x)
    (hgrad : u.grad =ᵐ[volume.restrict (cube (0 : Vec d) m)]
      fun x ↦ harmonicCubeGrad M 0 m ω ξ x - t) :
    observationValue n e' obs y u.toFun u.grad =
      observationValue n e' obs y (shrinkingAverageLimit (harmonicCubeFun M 0 m ω ξ))
        (harmonicCubeGrad M 0 m ω ξ) - vecDot e' t := by
  cases obs with
  | none =>
    simp only [observationValue]
    have hV : 0 < (volume (cube y n)).toReal := by rw [Prelim.volume_cube_toReal]; positivity
    have hmeasure := ENNReal.toReal_pos_iff.mp hV
    have hInt : Integrable (harmonicCubeGrad M 0 m ω ξ) (volume.restrict (cube y n)) := by
      obtain ⟨w, _, hw, _⟩ := startup_harmonic_h1 M 0 m ω ξ
      let : IsFiniteMeasure (volume.restrict (cube y n)) := isFiniteMeasure_restrict.2 hmeasure.2.ne
      have hwLp := w.grad_memVectorL2.mono_measure (Measure.restrict_mono hU le_rfl)
      exact (hwLp.integrable one_le_two).congr (ae_restrict_of_ae_restrict_of_subset hU hw)
    rw [volumeAverageVec_congr_ae (ae_restrict_of_ae_restrict_of_subset hU hgrad),
      volumeAverageVec_sub_const t hmeasure.1.ne' hmeasure.2.ne hInt, Algsuperdiff.Section4.Provider.ExcessDecay.vecDot_sub_right]
  | some rv =>
    let r := rv.val.1
    let υ := rv.val.2
    let z := y + (3 : ℝ) ^ n • υ
    have hr : 0 < r := (zpow_pos (by norm_num : (0 : ℝ) < 3) _).trans rv.property.1
    obtain ⟨hz, hz'⟩ := startup_observation_points y e' υ n eone rv.property.2.2 hr.le rv.property.2.1
    dsimp only [observationValue]
    change (u (z + r • e') - u z) / r = _
    rw [hfun _ hz, hfun _ hz']
    have hv : affineLift y c t (z + r • e') - affineLift y c t z = r * vecDot e' t := by
      unfold affineLift
      rw [show z + r • e' - y = (z - y) + r • e' by abel,
        vecDot_add_right, vecDot_smul_right, vecDot_comm t e']
      ring
    change _ = (shrinkingAverageLimit (harmonicCubeFun M 0 m ω ξ) (z + r • e') -
        shrinkingAverageLimit (harmonicCubeFun M 0 m ω ξ) z) / r - vecDot e' t
    rw [sub_sub_sub_comm, hv, sub_div, mul_comm r, mul_div_cancel_right₀ _ hr.ne']

section

variable (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)

variable
    (l_local_response :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n m : ℤ) (g : ℕ), n + 2 ≤ m - (g : ℤ) →
    (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ z : Vec d, z ∈ cube 0 (m - 2) →
    (∃ k : Fin d → ℤ, z = fun i ↦ (3 : ℝ) ^ (m - (g : ℤ) - 2) * k i) →
    ∀ e : Vec d, Book.Ch02.vecNorm e = 1 → ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    let L : ℤ := m - g
    (∫⁻ ω, (ENNReal.ofReal (oscillationScaled L (cube z L)
      (fun y ↦ harmonicCubeFun M 0 m ω e y - vecDot (matVecMul (freshPairMatrix M 0 z m L ω) e) y))) ^ q
      ∂M.P.toMeasure) ^ (1 / q) ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)))
    (e_app_scalar :
      ∃ J : ℕ, 64 ≤ J ∧
      ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ m : ℤ,
        |1 - Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ))) /
          sigmaBar M m| ≤ C * Real.sqrt γ * |Real.log γ| ∧
        C * Real.sqrt γ * |Real.log γ| ≤ 1 / 4 ∧
        (sigmaBar M m)⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ)) ≤
          (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ)
    (e_local_fit_weighted :
      ∀ (d : ℕ) [NeZero d],
      ∃ C : ℝ, 0 < C ∧
      ∀ (M : ABKModel d) (cstar Cscalar : ℝ), 0 < cstar → 0 < Cscalar →
      (∀ j : ℤ,
        |1 - Real.sqrt (M.nu ^ 2 + cstar * M.gamma⁻¹ * (3 : ℝ) ^ (2 * M.gamma * (j : ℝ))) /
          sigmaBar M j| ≤ Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ∧
        Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ≤ 1 / 4 ∧
        (sigmaBar M j)⁻¹ * (3 : ℝ) ^ (M.gamma * (j : ℝ)) ≤
          (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt M.gamma) →
      ∀ (x : Vec d) (b L : ℤ), b ≤ L → ∀ ω : ℤ → ShellField d,
      ∀ (u : H1Function (cube x b)) (g : VectorL2 (cube x b)),
      IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube x b) u g →
      normalizedSize M b (cube x b) u g < ⊤ →
      ∀ i : ℤ, i ≤ b →
      let eps := fun j ↦ min 1 (homogenizationError x j (1 / 16)
        (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) (sigmaBar M j))
      affineExcessScaled i (cube x i) u.toFun ≤
        C * (3 : ℝ) ^ (-(b - i)) * affineExcessScaled b (cube x b) u.toFun +
        C * (3 : ℝ) ^ (-((b : ℝ) - i) / 4) * (sizeDelta M b (cube x b) g).toReal +
        C * ∑ j ∈ Finset.Ioc i b, (3 : ℝ) ^ (-(j - i)) * eps j *
          oscillationScaled j (cube x j) u.toFun)
    (p_localized_regularity :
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
    (l_max_elementary :
    ∃ C > 0, ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
      ∀ (y : Vec d) (j : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d),
      let W := cube y j
      let F := harmonicCubeFun M y j ω ξ
      ENNReal.ofReal (oscillationScaled j W F) + sizeDelta M j W 0 ≤
        ENNReal.ofReal (Real.sqrt d * Book.Ch02.vecNorm ξ) ∧
      oscillationScaled j W (fun x ↦ F x - vecDot ξ x) ≤
        C * Book.Ch02.vecNorm ξ *
          min 1 (homogenizationError y j (1 / 16) (coeffField M.nu j ω) (sigmaBar M j)))
    (e_errors_normalized :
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
          ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)))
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
      B ≤ C' * Real.sqrt (q * γ * g) * (3 : ℝ) ^ (γ * g))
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
    (e_obs_control : ∀ (d : ℕ) [NeZero d],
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
        ⨆ x ∈ K, eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ)

include hd hcstar l_local_response e_app_scalar e_local_fit_weighted
  p_localized_regularity l_max_elementary e_errors_normalized e_g_fresh_moments e_inc_vector e_obs_control

/-- Lemma 7.4 (directional observation). The directional observation of the affine defect has a
uniform moment bound. -/
theorem startup_directional_defect_of_inputs :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 1 ≤ C ∧
    0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ (g : ℕ), (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ a ∈ cellIndex d n (n + 2 + (g : ℤ) - 2),
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      let m := n + 2 + (g : ℤ)
      let y := triadicLatticePoint n a
      let D := fun ω ↦ observationVector M n e' obs 0 m y ω -
        matVecMul (matTranspose (freshPairMatrix M 0 y m (n + 2) ω)) e'
      AEStronglyMeasurable (fun ω ↦ vecDot ξ (D ω)) M.P.toMeasure ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
          eLpNorm (fun ω ↦ vecDot ξ (D ω)) (ENNReal.ofReal q) M.P.toMeasure ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C₀, P, β, hC₀, hP, hβ, hβ', hpw⟩ :=
    startup_pointwise_moment_of_inputs d hd J cstar hcstar l_local_response
      e_app_scalar e_local_fit_weighted p_localized_regularity l_max_elementary
      e_errors_normalized e_g_fresh_moments
  obtain ⟨_, _, τ, _, _, hτ, _, htensor⟩ := e_g_fresh_moments
  obtain ⟨B, hB, hobs⟩ := e_obs_control d
  let C := 1 + B * P
  refine ⟨C₀, C, min β τ, hC₀, by dsimp [C]; nlinarith only [mul_nonneg hB.le (by linarith : 0 ≤ P)],
    lt_min hβ hτ, (min_le_left _ _).trans hβ', ?_⟩
  intro γ hγ hγ' p hp hr M hM hR n e' he' obs g hg a ha ξ hξ m y D
  let μ := M.P.toMeasure
  let U := cube (0 : Vec d) m
  let V := cube y (n + 2)
  let K := Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n)
  let F (ω : ℤ → ShellField d) := harmonicCubeFun M 0 m ω ξ
  let t (ω : ℤ → ShellField d) := matVecMul (freshPairMatrix M 0 y m (n + 2) ω) ξ
  have hnm : n + 2 ≤ m := by dsimp [m]; omega
  have hparent : V ⊆ U := startup_parent_subset ha
  have hyrep : y = (3 : ℝ) ^ n • fun j ↦ (a j : ℝ) := by
    funext j
    rfl
  have hy : y ∈ cube (0 : Vec d) (m - 2) := by
    rw [cube, zero_vadd, hyrep]
    exact ha
  have hgrid : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun j ↦ (k j : ℝ) := ⟨a, hyrep⟩
  have hzgrid : ∃ k : Fin d → ℤ, (0 : Vec d) = (3 : ℝ) ^ (m - 2) • fun j ↦ (k j : ℝ) := by
    exact ⟨0, by ext j; simp⟩
  obtain ⟨hUn, hUsub, hUvol, hUdist⟩ := startup_fresh_average_geometry hnm ha
  have hT := (htensor γ hγ (hγ'.trans (min_le_right _ _)) M hM hR
    0 m g (cube y n) hUn hUsub hUvol hUdist 1 le_rfl).1
  have ht : AEMeasurable t μ := by
    have he : (m - (n + 2)).toNat = g := by dsimp [m]; omega
    have hcont : Continuous (fun A : Mat d ↦ matVecMul (1 + A) ξ) :=
      (continuous_const.add continuous_id).matrix_mulVec continuous_const
    unfold t freshPairMatrix
    rw [show n + 2 - 2 = n by omega, he]
    exact (hcont.comp_aestronglyMeasurable hT).aemeasurable
  let t' := ht.mk t
  have htm : Measurable t' := ht.measurable_mk
  let c (ω : ℤ → ShellField d) := volumeAverage V (F ω)
  have hcm : Measurable c := startup_measurable_average M m ξ
    (Model.cube_isDomain y (n + 2)).1.measurableSet hparent
  let w (ω : ℤ → ShellField d) := (startup_harmonic_h1 M 0 m ω ξ).choose
  have hw (ω : ℤ → ShellField d) := (startup_harmonic_h1 M 0 m ω ξ).choose_spec
  have hfcont (ω : ℤ → ShellField d) := harmonicCubeFun_continuousRepresentative M 0 m ω ξ
  let v (ω : ℤ → ShellField d) := startup_replace_h1 (w ω) (shrinkingAverageLimit (F ω))
    ((hw ω).1.trans (hfcont ω).2.symm)
  have hU := (Model.cube_isDomain (0 : Vec d) m)
  let : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  have hdom : IsSobolevRegularDomain U := by
    rw [show U = cube (0 : Vec d) m from rfl, Prelim.cube_eq_axisCube]
    exact (isOpenBoundedConvexDomain_axisCube _ _).isSobolevRegularDomain
  let u (ω : ℤ → ShellField d) := v ω - affineLiftH1 hdom y (c ω) (t' ω)
  have hu (ω : ℤ → ShellField d) (x : Vec d) :
      u ω x = shrinkingAverageLimit (F ω) x - affineLift y (c ω) (t' ω) x := by
    change (v ω - affineLiftH1 hdom y (c ω) (t' ω)).toFun x = _
    rw [H1Function.sub_toFun]
    change (v ω).toFun x - (affineLiftH1 hdom y (c ω) (t' ω)).toFun x = _
    rw [affineLiftH1_toFun]
    rfl
  have hucont (ω : ℤ → ShellField d) : ContinuousOn (u ω).toFun U := by
    have hlin : Continuous (affineLift y (c ω) (t' ω)) := by
      unfold affineLift vecDot
      fun_prop
    exact ((hfcont ω).1.sub hlin.continuousOn).congr (fun x _ ↦ hu ω x)
  have hum : Measurable (fun z : (ℤ → ShellField d) × U ↦ u z.1 z.2.1) := by
    have he : Measurable (fun z : (ℤ → ShellField d) × U ↦ affineLift y (c z.1) (t' z.1) z.2.1) := by
      unfold affineLift vecDot
      refine (hcm.comp measurable_fst).add (Finset.measurable_sum _ fun j _ ↦ ?_)
      exact (((measurable_pi_apply j).comp htm).comp measurable_fst).mul
        (((measurable_pi_apply j).comp measurable_subtype_coe).comp measurable_snd |>.sub_const _)
    have hs : (fun z : (ℤ → ShellField d) × U ↦ u z.1 z.2.1) =
        (fun z : (ℤ → ShellField d) × U ↦ shrinkingAverageLimit (F z.1) z.2.1) -
          (fun z : (ℤ → ShellField d) × U ↦ affineLift y (c z.1) (t' z.1) z.2.1) :=
      funext fun z ↦ hu z.1 z.2.1
    rw [hs]
    exact (startup_joint_representative M m ξ).sub he
  have hscalar : (fun ω ↦ vecDot ξ (D ω)) =ᵐ[μ]
      fun ω ↦ observationValue n e' obs y (u ω).toFun (u ω).grad := by
    filter_upwards [ht.ae_eq_mk] with ω htω
    change t ω = t' ω at htω
    have hg' : (u ω).grad =ᵐ[volume.restrict U] fun x ↦ harmonicCubeGrad M 0 m ω ξ x - t ω := by
      filter_upwards [(hw ω).2.1] with x hx
      change (v ω - affineLiftH1 hdom y (c ω) (t' ω)).grad x = _
      rw [H1Function.sub_grad]
      change (v ω).grad x - (affineLiftH1 hdom y (c ω) (t' ω)).grad x = _
      rw [affineLiftH1_grad, ← htω]
      exact congrArg (· - t ω) hx
    have hdiff := startup_observation_sub_affine M n m y e' ξ he' obs ω (u ω)
      hUsub (t ω) (c ω) (fun x _ ↦ by rw [hu, htω]) hg'
    rw [hdiff]
    change vecDot ξ (_ - _) = _
    rw [Algsuperdiff.Section4.Provider.ExcessDecay.vecDot_sub_right, vecDot_matVecMul_transpose, vecDot_comm ξ,
      e_inc_vector M n m 0 y e' ξ hnm hzgrid hgrid hy obs (fun _ ↦ he') ω, vecDot_comm e']
  have hqbound (q : ℝ) (hq : 1 ≤ q) (hq' : q ≤ 4 * p) :
      eLpNorm (fun ω ↦ vecDot ξ (D ω)) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
    let rv := obs.getD ⟨((3 : ℝ) ^ (n - 1), 0), zpow_lt_zpow_right₀ (by norm_num) (by omega),
      le_rfl, Prelim.mem_cube_iff_coord.2 fun j ↦ by rw [sub_self, abs_zero]; positivity⟩
    let r := rv.val.1
    let υ := rv.val.2
    have hrpos : 0 < r := (zpow_pos (by norm_num : (0 : ℝ) < 3) _).trans rv.property.1
    have hc := hobs (ℤ → ShellField d) μ n m 0 y e' hnm hzgrid hgrid hy he' r υ rv.property.1
      rv.property.2.1 rv.property.2.2 u hucont hum q hq
    have hpoint (x : Vec d) (hx : ∀ j, |x j - y j| ≤ 5 * (3 : ℝ) ^ n / 6) :
        eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (P * (3 : ℝ) ^ n * Real.sqrt (q * γ)) := by
      have hx' : x ∈ K := by
        rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
        intro j
        simpa only [Pi.sub_apply, Real.norm_eq_abs, show 5 / 6 * (3 : ℝ) ^ n =
          5 * (3 : ℝ) ^ n / 6 by ring] using hx j
      rw [← eLpNorm_congr_ae (f := fun ω ↦ shrinkingAverageLimit (F ω) x -
          startupAffine M n g y ξ ω x) (g := fun ω ↦ u ω x) ?_]
      · exact (hpw γ hγ (hγ'.trans (min_le_left _ _)) p hp hr M hM hR n g hg a ha ξ hξ x hx').2 q hq hq'
      · filter_upwards [ht.ae_eq_mk] with ω hω
        change t ω = t' ω at hω
        have hA := congrFun (startup_affine_eq M n g a ha ξ ω) x
        change startupAffine M n g y ξ ω x = c ω - vecDot (t ω) y + vecDot (t ω) x at hA
        rw [hu, ← hω, hA]
        unfold affineLift
        rw [Algsuperdiff.Section4.Provider.ExcessDecay.vecDot_sub_right]
        ring
    have htop : (⨆ x, ⨆ (_ : ∀ j, |x j - y j| ≤ 5 * (3 : ℝ) ^ n / 6),
        eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ) ≤
          ENNReal.ofReal (P * (3 : ℝ) ^ n * Real.sqrt (q * γ)) :=
      iSup₂_le hpoint
    have hnorm :
        eLpNorm (fun ω ↦ observationValue n e' obs y (u ω).toFun (u ω).grad)
          (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (B * (3 : ℝ) ^ (-n)) *
          ENNReal.ofReal (P * (3 : ℝ) ^ n * Real.sqrt (q * γ)) := by
      refine le_trans ?_ (hc.trans (mul_le_mul_right htop _))
      cases hobs' : obs with
      | none => exact le_max_left _ _
      | some v' =>
        let f := fun ω ↦ u ω (y + (3 : ℝ) ^ n • υ + r • e') - u ω (y + (3 : ℝ) ^ n • υ)
        have hrv : rv = v' := by simp [rv, hobs']
        have hread :
            (fun ω ↦ observationValue n e' (some v') y (u ω).toFun (u ω).grad) = r⁻¹ • f := by
          funext ω
          simp only [observationValue, ← hrv, r, υ, f, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
        rw [hread, eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity),
          ENNReal.ofReal_inv_of_pos hrpos, mul_comm, ← div_eq_mul_inv]
        exact le_max_right _ _
    rw [eLpNorm_congr_ae hscalar]
    refine hnorm.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    have hpow : (3 : ℝ) ^ (-n) * (3 : ℝ) ^ n = 1 := by
      rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    nlinarith only [congrArg (fun z ↦ B * P * Real.sqrt (q * γ) * z) hpow, Real.sqrt_nonneg (q * γ)]
  exact ⟨aestronglyMeasurable_of_eLpNorm_ne_top
    ((hqbound 1 le_rfl (by linarith)).trans_lt ENNReal.ofReal_lt_top).ne, hqbound⟩

/-- Equation (7.35). The full observation vector is close to the adjoint fresh multiplier applied to
the observation direction. -/
theorem startup_vector_defect_of_inputs :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 1 ≤ C ∧
    0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ (g : ℕ), (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ a ∈ cellIndex d n (n + 2 + (g : ℤ) - 2),
      let m := n + 2 + (g : ℤ)
      let y := triadicLatticePoint n a
      let D := fun ω ↦ observationVector M n e' obs 0 m y ω -
        matVecMul (matTranspose (freshPairMatrix M 0 y m (n + 2) ω)) e'
      AEMeasurable D M.P.toMeasure ∧
      ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
        (∫⁻ ω, (ENNReal.ofReal (Book.Ch02.vecNorm (D ω))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  classical
  obtain ⟨C₀, C, γ₀, hC₀, hC, hγ₀, hγ₀', hdir⟩ := startup_directional_defect_of_inputs
    d hd J cstar hcstar l_local_response e_app_scalar e_local_fit_weighted
    p_localized_regularity l_max_elementary e_errors_normalized e_g_fresh_moments e_inc_vector e_obs_control
  refine ⟨C₀, 1 + d * C, γ₀, hC₀, le_add_of_nonneg_right (by positivity), hγ₀, hγ₀', ?_⟩
  intro γ hγ hγ' p hp hr M hM hR n e' he' obs g hg a ha m y D
  have hunit (j : Fin d) : Book.Ch02.vecNorm (Pi.single j 1) = 1 := by
    change ‖PiLp.single 2 (β := fun _ : Fin d ↦ ℝ) j 1‖ = 1
    rw [PiLp.norm_single, norm_one]
  have hi (j : Fin d) :
      AEStronglyMeasurable (fun ω ↦ D ω j) M.P.toMeasure ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
          eLpNorm (fun ω ↦ D ω j) (ENNReal.ofReal q) M.P.toMeasure ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
    have h := hdir γ hγ hγ' p hp hr M hM hR n e' he' obs g hg a ha (Pi.single j 1) (hunit j)
    dsimp only at h
    simpa only [vecDot_single_left] using h
  have hDm : AEMeasurable D M.P.toMeasure :=
    AEMeasurable.of_eval fun j ↦ (hi j).1.aemeasurable
  refine ⟨hDm, fun q hq hq' ↦ ?_⟩
  let X (ω : ℤ → ShellField d) := Book.Ch02.vecNorm (D ω)
  let f (j : Fin d) (ω : ℤ → ShellField d) := |D ω j|
  have hXm : AEStronglyMeasurable X M.P.toMeasure :=
    ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).norm.measurable.comp_aemeasurable hDm).aestronglyMeasurable
  have hbound (ω : ℤ → ShellField d) : ‖X ω‖ ≤ (∑ j, f j) ω := by
    rw [Finset.sum_apply, Real.norm_of_nonneg (Book.Ch02.vecNorm_nonneg _)]
    apply (sq_le_sq₀ (Book.Ch02.vecNorm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp
    rw [Book.Ch02.vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot]
    simp_rw [← pow_two]
    simpa only [f, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j ↦ |D ω j|)
        (fun _ _ ↦ abs_nonneg _)
  have hf (j : Fin d) :
      eLpNorm (f j) (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
    change eLpNorm (fun ω ↦ ‖D ω j‖) (ENNReal.ofReal q) M.P.toMeasure ≤ _
    rw [eLpNorm_norm _ (hi j).1]
    exact (hi j).2 q hq hq'
  change _ ≤ ENNReal.ofReal ((1 + d * C) * Real.sqrt (q * γ))
  rw [← startup_eLpNorm_eq_moment (zero_lt_one.trans_le hq) hXm (fun _ ↦ Book.Ch02.vecNorm_nonneg _)]
  refine (eLpNorm_mono_real hXm hbound).trans
    ((eLpNorm_sum_le (ENNReal.one_le_ofReal.2 hq)).trans ((Finset.sum_le_sum (fun j _ ↦ hf j)).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith only [Real.sqrt_nonneg (q * γ)]

end

end AZCondensed.Startup
