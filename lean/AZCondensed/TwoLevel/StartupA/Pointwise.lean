module

public import AZCondensed.TwoLevel.StartupA.Affine
public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.TwoLevel.StartupA.Readout
import AZCondensed.TwoLevel.StartupA.Solution
import AZCondensed.TwoLevel.StartupA.Oscillation
import AZCondensed.TwoLevel.StartupA.Excess
import AZCondensed.TwoLevel.StartupA.Summation
import Algsuperdiff.Section4.Provider.ExcessDecay.MeanControlReduction
import Algsuperdiff.Section4.Provider.ExcessDecay.CubeMoments
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue
import AZCondensed.Model.Solution.SlopeLinearity
import AZCondensed.Model.Solution.InteriorRepresentative
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-! # The pointwise defect of the startup affine approximation -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Provider.Schauder
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal BigOperators

namespace AZCondensed.Startup

variable {d : ℕ}

/-- The child observation cube is admissible for the fresh-tensor average moment estimate. -/
theorem startup_fresh_average_geometry {n m : ℤ} (hm : n + 2 ≤ m)
    {a : Fin d → ℤ} (ha : a ∈ cellIndex d n (m - 2)) :
    let U := cube (triadicLatticePoint n a) n
    NullMeasurableSet U volume ∧ U ⊆ cube (0 : Vec d) m ∧ 0 < volume U ∧
      ∀ x ∈ U, ∀ b ∈ frontier (cube (0 : Vec d) m),
        (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - b) := by
  intro U
  let y := triadicLatticePoint n a
  have hmargin := Prelim.latticePoint_margin (show n ≤ m - 2 by omega) ha
  have hsmall : U ⊆ cube (0 : Vec d) (m - 2) := by
    exact (Prelim.cube_subset_cube_iff (show n ≤ m - 2 by omega) y 0).2
      (by simpa only [sub_zero] using hmargin)
  have hsub : cube (0 : Vec d) (m - 2) ⊆ cube (0 : Vec d) m := by
    rw [Prelim.cube_subset_cube_iff (by omega), sub_self, norm_zero, mul_zero, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hv : 0 < (volume U).toReal := by
    change 0 < (volume (cube y n)).toReal
    rw [Prelim.volume_cube_toReal]
    positivity
  refine ⟨(Model.cube_isDomain y n).1.measurableSet.nullMeasurableSet, hsmall.trans hsub,
    (ENNReal.toReal_pos_iff.mp hv).1, ?_⟩
  intro x hx b hb
  have hb' : b ∉ cube (0 : Vec d) m := by
    have hopen : IsOpen (cube (0 : Vec d) m) := (Model.cube_isDomain (0 : Vec d) m).1
    rw [frontier, hopen.interior_eq] at hb
    exact hb.2
  rw [Prelim.mem_cube_iff_coord] at hb'
  push Not at hb'
  obtain ⟨j, hj⟩ := hb'
  have hxj := Prelim.mem_cube_iff_coord.1 (hsmall hx) j
  simp only [Pi.zero_apply, sub_zero] at hxj hj
  have htriangle : |b j| ≤ |x j - b j| + |x j| := by
    simpa only [sub_add_cancel, abs_sub_comm (b j) (x j)] using abs_add_le (b j - x j) (x j)
  have hnorm : |x j - b j| ≤ Book.Ch02.vecNorm (x - b) :=
    PiLp.norm_apply_le (WithLp.toLp 2 (x - b) : EuclideanSpace ℝ (Fin d)) j
  have hpow : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
    conv_lhs => rw [show m = 2 + (m - 2) by omega]
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  linarith only [hnorm, htriangle, hxj, hj, hpow, zpow_pos (by norm_num : (0 : ℝ) < 3) (m - 2)]

private theorem startup_vecDot_average (y : Vec d) (i : ℤ) (t : Vec d) :
    volumeAverage (cube y i) (vecDot t) = vecDot t y := by
  have h : affineEval 0 t = vecDot t := funext fun _ ↦ zero_add _
  rw [← h, Prelim.cube_eq_axisCube, volumeAverage_axisCube_affineEval _ (by positivity)]
  congr 1
  funext k
  change y k - (3 : ℝ) ^ i / 2 + (3 : ℝ) ^ i / 2 = y k
  ring

/-- The constant term of the affine approximation as the mean minus its linear value
at the centre. -/
theorem startup_affine_eq (M : ABKModel d) (n : ℤ) (g : ℕ)
    (a : Fin d → ℤ) (ha : a ∈ cellIndex d n (n + 2 + (g : ℤ) - 2))
    (ξ : Vec d) (ω : ℤ → ShellField d) :
    let y := triadicLatticePoint n a
    let m := n + 2 + (g : ℤ)
    let t := matVecMul (freshPairMatrix M 0 y m (n + 2) ω) ξ
    startupAffine M n g y ξ ω = fun x ↦
      volumeAverage (cube y (n + 2)) (harmonicCubeFun M 0 m ω ξ) - vecDot t y + vecDot t x := by
  intro y m t
  let U := cube y (n + 2)
  have hF := (harmonicCubeFun_memLp M 0 m ω ξ).mono_measure
    (Measure.restrict_mono (startup_parent_subset ha) le_rfl)
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain y (n + 2)).2.1.measure_lt_top.ne
  have h := volumeAverage_sub_eq (hF.integrable one_le_two)
    ((vecDot_memLp_cube t y (n + 2)).integrable one_le_two)
  funext x
  change volumeAverage (cube y (n + 2)) (fun w ↦ harmonicCubeFun M 0 m ω ξ w - vecDot t w) +
      vecDot t x = _
  rw [h, startup_vecDot_average]

private theorem startup_weighted_moment_series (n : ℤ) {C : ℝ} (hC : 0 ≤ C)
    (B : ℕ → ℝ≥0∞)
    (hB : ∀ k : ℕ,
      B k ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (n - (k : ℤ)) * (3 : ℝ) ^ ((k : ℝ) / 2))) :
    ∑' k, B k ≤ ENNReal.ofReal (C * (3 : ℝ) ^ n * (1 - (3 : ℝ) ^ (-1 / 2 : ℝ))⁻¹) := by
  let r : ℝ := (3 : ℝ) ^ (-1 / 2 : ℝ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hpow (k : ℕ) : (3 : ℝ) ^ (n - (k : ℤ)) * (3 : ℝ) ^ ((k : ℝ) / 2) =
      (3 : ℝ) ^ n * r ^ k := by
    dsimp only [r]
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    have hk : (3 : ℝ) ^ (-(k : ℝ)) = ((3 : ℝ) ^ (k : ℝ))⁻¹ :=
      Real.rpow_neg (by norm_num) _
    rw [div_eq_mul_inv, ← hk, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 2
    ring
  refine (ENNReal.tsum_le_tsum hB).trans_eq ?_
  simp_rw [mul_assoc C, hpow, ← mul_assoc C]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    ((summable_geometric_of_lt_one hr hr').mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one hr hr']

/-- Equation (7.42).
On the entire observation region the pointwise affine defect has the startup moment bound. -/
theorem startup_pointwise_moment_of_inputs (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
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
      B ≤ C' * Real.sqrt (q * γ * g) * (3 : ℝ) ^ (γ * g)) :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 1 ≤ C ∧
    0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (g : ℕ), (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ a ∈ cellIndex d n (n + 2 + (g : ℤ) - 2),
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
    ∀ x ∈ Metric.closedBall (triadicLatticePoint n a) (5 / 6 * (3 : ℝ) ^ n),
      let y := triadicLatticePoint n a
      let F := fun ω ↦ harmonicCubeFun M 0 (n + 2 + (g : ℤ)) ω ξ
      let D := fun ω ↦ shrinkingAverageLimit (F ω) x - startupAffine M n g y ξ ω x
      AEStronglyMeasurable D M.P.toMeasure ∧
      ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
        eLpNorm D (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ n * Real.sqrt (q * γ)) := by
  obtain ⟨A₀, hA₀, hAffine⟩ := startup_affine_moment_of_inputs d J cstar l_local_response
  obtain ⟨A, α, hA, hα, _, hAffine⟩ := hAffine 4 (by norm_num)
  obtain ⟨B₀, hB₀, hOsc⟩ :=
    startup_oscillation_moment_of_inputs d hd J cstar hcstar p_localized_regularity l_max_elementary
  obtain ⟨B, β, hB, hβ, _, hOsc⟩ := hOsc 4
  obtain ⟨G, δ, hG, hδ, _, hEx⟩ := startup_excess_sum_of_inputs d hd cstar hcstar
    e_app_scalar e_local_fit_weighted
  obtain ⟨_, _, hErr⟩ := e_errors_normalized
  obtain ⟨E, ε, hE, hε, hε', hErr⟩ := hErr cstar hcstar.1 hcstar.2
  obtain ⟨_, _, τ, _, _, hτ, _, hFresh⟩ := e_g_fresh_moments
  let C₀ := max A₀ B₀
  have hA₀' : 0 < A₀ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hA₀)
  have hB₀' : 0 < B₀ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hB₀)
  have hC₀ : 0 < C₀ := hA₀'.trans_le (le_max_left _ _)
  let γ₀ := min C₀⁻¹ (min α (min β (min δ (min ε τ))))
  let P := (3 : ℝ) ^ ((d : ℝ) + 2)
  let Q := (3 : ℝ) ^ ((d : ℝ) / 2)
  let L := P + Q * G
  let W := Q * G * (2 * Real.sqrt 2 * E) * B
  let R := (1 - (3 : ℝ) ^ (-1 / 2 : ℝ))⁻¹
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hR₀ : 0 ≤ R := inv_nonneg.mpr (sub_nonneg.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)))
  refine ⟨C₀, 1 + L * A + W * R, γ₀, hA₀.trans (le_max_left _ _), by linarith [mul_nonneg hL (by linarith : 0 ≤ A), mul_nonneg hW hR₀],
    lt_min (inv_pos.mpr hC₀) (lt_min hα (lt_min hβ (lt_min hδ (lt_min hε hτ)))),
    min_le_left _ _, ?_⟩
  intro γ hγ hγ' p hp hr M hM hR n g hg a ha ξ hξ x hx y F D
  let m := n + 2 + (g : ℤ)
  let μ := M.P.toMeasure
  let i (k : ℕ) := n - (k : ℤ)
  let V := cube y (n + 2)
  let X (ω : ℤ → ShellField d) := oscillationScaled (n + 2) V
    (fun z ↦ F ω z - startupAffine M n g y ξ ω z)
  let η (k : ℕ) (ω : ℤ → ShellField d) := homogenizationError x (i k) (1 / 16)
    (fun z ↦ coeffField M.nu m ω z - coarseShellAverage x (i k) m ω) (sigmaBar M (i k))
  let Y (k : ℕ) (ω : ℤ → ShellField d) := oscillationScaled (i k) (cube x (i k)) (F ω)
  let Z (k : ℕ) (ω : ℤ → ShellField d) := (Q * G * (3 : ℝ) ^ i k) * (η k ω * Y k ω)
  have ih (k : ℕ) : i k ≤ n := by dsimp [i]; omega
  have hh := hγ'.trans (min_le_right _ _)
  have hαγ := hh.trans (min_le_left _ _)
  have hrest := hh.trans (min_le_right _ _)
  have hβγ := hrest.trans (min_le_left _ _)
  have hrest' := hrest.trans (min_le_right _ _)
  have hδγ := hrest'.trans (min_le_left _ _)
  have hετ := hrest'.trans (min_le_right _ _)
  have hεγ := hετ.trans (min_le_left _ _)
  have hτγ := hετ.trans (min_le_right _ _)
  have hγ₄ : γ ≤ 1 / 4 := hεγ.trans hε'
  have hnm : n + 2 ≤ m := by dsimp [m]; omega
  have hX := hAffine γ hγ hαγ p hp (hr.trans (inv_anti₀ hA₀' (le_max_left _ _)))
    M hM hR n g hg a ha ξ hξ
  have hY (k : ℕ) := hOsc γ hγ hβγ p hp (hr.trans (inv_anti₀ hB₀' (le_max_right _ _)))
    M hM hR n g hg a ha ξ hξ x hx (i k) (ih k)
  obtain ⟨hUn, hUsub, hUvol, hUdist⟩ := startup_fresh_average_geometry hnm ha
  have hT := (hFresh γ hγ hτγ M hM hR 0 m g (cube y n) hUn hUsub hUvol hUdist 1 le_rfl).1
  let t (ω : ℤ → ShellField d) := matVecMul (freshPairMatrix M 0 y m (n + 2) ω) ξ
  have ht : AEMeasurable t μ := by
    have he : (m - (n + 2)).toNat = g := by dsimp [m]; omega
    have hcont : Continuous (fun A : Mat d ↦ matVecMul (1 + A) ξ) :=
      (continuous_const.add continuous_id).matrix_mulVec continuous_const
    unfold t freshPairMatrix
    rw [show n + 2 - 2 = n by omega, he]
    exact (hcont.comp_aestronglyMeasurable hT).aemeasurable
  have hdot (z : Vec d) : AEMeasurable (fun ω ↦ vecDot (t ω) z) μ := by
    have hcont : Continuous (fun v : Vec d ↦ vecDot v z) := by
      unfold vecDot
      fun_prop
    exact hcont.measurable.comp_aemeasurable ht
  have hxm : x ∈ cube (0 : Vec d) m := by
    have hxchild : x ∈ cube x n := Prelim.mem_cube_iff_coord.2 fun j ↦ by rw [sub_self, abs_zero]; positivity
    exact startup_parent_subset ha (startup_child_subset hx hxchild)
  have hFpoint := (startup_joint_representative M m ξ).comp
    (measurable_id.prodMk (measurable_const (a := ⟨x, hxm⟩)))
  have hFm := startup_measurable_average M m ξ
    (Model.cube_isDomain y (n + 2)).1.measurableSet (startup_parent_subset ha)
  have hD : AEStronglyMeasurable D μ := by
    have h : D = fun ω ↦ shrinkingAverageLimit (F ω) x -
        (volumeAverage V (F ω) - vecDot (t ω) y + vecDot (t ω) x) :=
      funext fun ω ↦ congrArg (_ - ·) (congrFun (startup_affine_eq M n g a ha ξ ω) x)
    rw [h]
    exact (hFpoint.aemeasurable.sub ((hFm.aemeasurable.sub (hdot y)).add (hdot x))).aestronglyMeasurable
  have hXm : AEStronglyMeasurable X μ := by
    let W := cube (0 : Vec d) m
    let t' := ht.mk t
    let c (ω : ℤ → ShellField d) := volumeAverage V (F ω)
    have htm : Measurable t' := ht.measurable_mk
    let s (ω : ℤ → ShellField d) (z : Vec d) := c ω - vecDot (t' ω) y + vecDot (t' ω) z
    have hs : Measurable (fun z : (ℤ → ShellField d) × W ↦ s z.1 z.2.1) := by
      have hd (z : Vec d) : Measurable (fun ω ↦ vecDot (t' ω) z) :=
        Finset.measurable_sum _ fun j _ ↦ ((measurable_pi_apply j).comp htm).mul measurable_const
      refine ((hFm.sub (hd y)).comp measurable_fst).add (Finset.measurable_sum _ fun j _ ↦ ?_)
      exact (((measurable_pi_apply j).comp htm).comp measurable_fst).mul
        (((measurable_pi_apply j).comp measurable_subtype_coe).comp measurable_snd)
    let w (z : (ℤ → ShellField d) × W) := shrinkingAverageLimit (F z.1) z.2.1 - s z.1 z.2.1
    have hw : Measurable w := (startup_joint_representative M m ξ).sub hs
    let e : (ℤ → ShellField d) × W → (ℤ → ShellField d) × Vec d := Prod.map id Subtype.val
    have he : MeasurableEmbedding e := MeasurableEmbedding.id.prodMap
      (MeasurableEmbedding.subtype_coe (Model.cube_isDomain (0 : Vec d) m).1.measurableSet)
    let v := Function.extend e w (fun _ ↦ (0 : ℝ))
    have hv : Measurable v := he.measurable_extend hw measurable_const
    have haV : Measurable (fun ω ↦ volumeAverage V (fun z ↦ v (ω, z))) :=
      ((hv.stronglyMeasurable.integral_prod_right' (ν := volume.restrict V)).measurable.const_mul _)
    have hvOsc : Measurable (fun ω ↦ oscillationScaled (n + 2) V (fun z ↦ v (ω, z))) := by
      have hsq := ((hv.sub (haV.comp measurable_fst)).pow_const 2).stronglyMeasurable
      exact (((hsq.integral_prod_right' (ν := volume.restrict V)).measurable.const_mul _).sqrt).const_mul _
    apply (hvOsc.aemeasurable.congr ?_).aestronglyMeasurable
    filter_upwards [ht.ae_eq_mk] with ω hω
    apply startup_oscillation_congr
    have hsub : V ⊆ W := startup_parent_subset ha
    filter_upwards [ae_restrict_mem (Model.cube_isDomain y (n + 2)).1.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hsub (harmonicCubeFun_continuousRepresentative M 0 m ω ξ).2]
      with z hz hval
    have hvz : v (ω, z) = w (ω, ⟨z, hsub hz⟩) :=
      he.injective.extend_apply w (fun _ ↦ (0 : ℝ)) (ω, ⟨z, hsub hz⟩)
    rw [hvz, startup_affine_eq M n g a ha ξ ω]
    change shrinkingAverageLimit (F ω) z - s ω z = _
    rw [hval]
    dsimp [s, c, t']
    rw [← hω]
  refine ⟨hD, fun q hq hq' ↦ ?_⟩
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hq₂ : 1 ≤ 2 * q := by linarith
  have hhγ : 1 ≤ (blockLength γ : ℝ) := by
    have hpos : 0 < blockLength γ := Int.ceil_pos.2
      (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
    exact_mod_cast (show (1 : ℤ) ≤ blockLength γ by omega)
  have hqγone : 2 * q ≤ γ⁻¹ := by
    have h256 : (256 : ℝ) ≤ C₀ := (le_max_left _ _).trans (hA₀.trans (le_max_left _ _))
    have hr' := hr.trans (inv_anti₀ (by norm_num : (0 : ℝ) < 256) h256)
    have hph : 2 ≤ p * (blockLength γ : ℝ) := hp.trans
      (le_mul_of_one_le_right (by linarith) hhγ)
    have hpp : 8 * p * γ ≤ 4 * (p ^ 2 * γ * blockLength γ) := by
      have h := mul_le_mul_of_nonneg_right hph (show 0 ≤ 4 * p * γ by positivity)
      linarith only [h]
    rw [← one_div, le_div_iff₀ hγ]
    nlinarith only [hpp, hr', mul_le_mul_of_nonneg_right hq' hγ.le]
  have hqγ : 2 * q ≤ 3 * γ⁻¹ := hqγone.trans
    (le_mul_of_one_le_left (inv_nonneg.mpr hγ.le) (by norm_num))
  have hη (k : ℕ) : AEStronglyMeasurable (η k) μ ∧
      eLpNorm (η k) (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal (2 * Real.sqrt 2 * E * Real.sqrt (q * γ)) := by
    have hkm : i k ≤ m := (ih k).trans (by dsimp [m]; omega)
    have h := hErr γ hγ hεγ M hM hR x (i k) m (2 * q) hq₂ hqγ
    rw [min_eq_left hkm, max_eq_right (sub_nonpos.mpr hkm), Int.cast_zero, neg_zero, zero_div,
      Real.rpow_zero] at h
    refine ⟨h.1.aestronglyMeasurable, ?_⟩
    rw [startup_eLpNorm_eq_moment (by positivity : 0 < 2 * q) h.1.aestronglyMeasurable
      (fun _ ↦ Real.sqrt_nonneg _)]
    refine h.2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show 2 * q * γ = 2 * (q * γ) by ring, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    have hsγ := Real.sqrt_le_sqrt (hγ₄.trans (by norm_num : (1 / 4 : ℝ) ≤ 1))
    rw [Real.sqrt_one] at hsγ
    nlinarith only [mul_le_mul_of_nonneg_left (show 1 + Real.sqrt γ ≤ 2 by linarith)
      (show 0 ≤ E * (Real.sqrt 2 * Real.sqrt (q * γ)) by positivity)]
  have hZ (k : ℕ) : eLpNorm (Z k) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal ((W * Real.sqrt (q * γ)) * (3 : ℝ) ^ i k * (3 : ℝ) ^ ((k : ℝ) / 2)) := by
    have hYk := hY k
    have hqconj : (2 * q).HolderTriple (2 * q) q :=
      ⟨by field_simp [hq₀.ne']; norm_num, by positivity, by positivity⟩
    let : ENNReal.HolderTriple (ENNReal.ofReal (2 * q)) (ENNReal.ofReal (2 * q)) (ENNReal.ofReal q) :=
      hqconj.ennrealOfReal
    have hmul := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (2 * q))
      (q := ENNReal.ofReal (2 * q)) (r := ENNReal.ofReal q) (hη k).1 (hYk.1.aestronglyMeasurable)
    let c := Q * G * (3 : ℝ) ^ i k
    have hc : 0 ≤ c := by dsimp [c]; positivity
    change eLpNorm (c • (η k • Y k)) (ENNReal.ofReal q) μ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg hc]
    refine (mul_le_mul_right hmul _).trans ?_
    have hi' : (n : ℝ) - (i k : ℝ) = k := by dsimp [i]; push_cast; ring
    have hy := hYk.2 q hq hq'
    rw [hi'] at hy
    refine (mul_le_mul_right (mul_le_mul' (hη k).2 hy) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc]
    congr 1
    dsimp [c, W]
    ring
  have hZsum := startup_weighted_moment_series n (mul_nonneg hW (Real.sqrt_nonneg _))
    (fun k ↦ eLpNorm (Z k) (ENNReal.ofReal q) μ) hZ
  have hX0 (ω : ℤ → ShellField d) : 0 ≤ X ω := oscillationScaled_nonneg _ _ _
  let f := (L * (3 : ℝ) ^ n) • X
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω ↦ mul_nonneg (by positivity) (oscillationScaled_nonneg _ _ _)
  have hZ0 (k : ℕ) (ω : ℤ → ShellField d) : 0 ≤ Z k ω :=
    mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (oscillationScaled_nonneg _ _ _))
  have hdom : ∀ᵐ ω ∂μ, ENNReal.ofReal |D ω| ≤ ENNReal.ofReal (f ω) +
      ∑' k, ENNReal.ofReal (Z k ω) := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have ht' := startup_pointwise_telescoping M n g a ha ξ ω x hx
    have hs : (∑' k, ENNReal.ofReal ((3 : ℝ) ^ i k * affineExcessScaled
          (i k) (cube x (i k)) (F ω))) ≤
        ENNReal.ofReal (G * (3 : ℝ) ^ n * X ω) +
          ENNReal.ofReal G * ∑' k, ENNReal.ofReal ((3 : ℝ) ^ i k * (η k ω * Y k ω)) :=
      hEx γ hγ hδγ M hM hR n g a ha ξ x hx ω
    have hpoint : ENNReal.ofReal |D ω| ≤ ENNReal.ofReal (P * (3 : ℝ) ^ n * X ω) +
        ENNReal.ofReal Q * ∑' k, ENNReal.ofReal ((3 : ℝ) ^ i k * affineExcessScaled
          (i k) (cube x (i k)) (F ω)) := by
      rw [← ENNReal.tsum_mul_left]
      convert ht' using 1
      simp only [P, Q, X, i, F, y, V, ← ENNReal.ofReal_mul hQ.le, mul_assoc]
    refine hpoint.trans ((add_le_add_right (mul_le_mul_right hs _) _).trans_eq ?_)
    have hsplit : ENNReal.ofReal (P * (3 : ℝ) ^ n * X ω) +
        ENNReal.ofReal Q * ENNReal.ofReal (G * (3 : ℝ) ^ n * X ω) = ENNReal.ofReal (f ω) := by
      have h₁ : 0 ≤ P * (3 : ℝ) ^ n * X ω := mul_nonneg (by positivity) (hX0 ω)
      have h₂ : 0 ≤ Q * (G * (3 : ℝ) ^ n * X ω) :=
        mul_nonneg hQ.le (mul_nonneg (by positivity) (hX0 ω))
      rw [← ENNReal.ofReal_mul hQ.le, ← ENNReal.ofReal_add h₁ h₂]
      congr 1
      dsimp [f, L]
      ring
    have hen : ENNReal.ofReal Q * (ENNReal.ofReal G *
        ∑' k, ENNReal.ofReal ((3 : ℝ) ^ i k * (η k ω * Y k ω))) =
        ∑' k, ENNReal.ofReal (Z k ω) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hQ.le, ← ENNReal.tsum_mul_left]
      congr 1
      funext k
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [Z]
      ring
    rw [mul_add, ← add_assoc, hsplit, hen]
  refine (startup_eLpNorm_le_series (ENNReal.one_le_ofReal.2 hq) hD hf0 hZ0 hdom).trans ?_
  have hXnorm : eLpNorm X (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (A * Real.sqrt (q * γ)) := by
    rw [startup_eLpNorm_eq_moment hq₀ hXm (fun _ ↦ oscillationScaled_nonneg _ _ _)]
    exact hX q hq hq'
  have hfnorm : eLpNorm f (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal ((L * (3 : ℝ) ^ n) * (A * Real.sqrt (q * γ))) := by
    have hc : 0 ≤ L * (3 : ℝ) ^ n := by positivity
    rw [show f = (L * (3 : ℝ) ^ n) • X from rfl, eLpNorm_const_smul, Real.enorm_of_nonneg hc]
    exact (mul_le_mul_right hXnorm _).trans_eq (ENNReal.ofReal_mul hc).symm
  refine (add_le_add hfnorm hZsum).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change L * 3 ^ n * (A * Real.sqrt (q * γ)) + W * Real.sqrt (q * γ) * 3 ^ n * R ≤ _
  nlinarith only [show 0 ≤ (3 : ℝ) ^ n * Real.sqrt (q * γ) by positivity]

end AZCondensed.Startup
