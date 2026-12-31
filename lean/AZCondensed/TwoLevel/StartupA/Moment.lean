module

public import AZCondensed.TwoLevel.StartupA.Directional
import AZCondensed.TwoLevel.StartupA.Summation
import AZCondensed.Fresh.Taylor.RealTaylor
import Homogenization.Ambient.BlockMatrix
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # The startup moment radius and the real-power comparison -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace AZCondensed.Startup

private theorem startup_transpose_norm_le {d : ℕ} (T : Mat d) (e' : Vec d) :
    vecNorm (matVecMul (matTranspose T) e') ≤ matrixOperatorNorm T * vecNorm e' := by
  have h := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (matTranspose T) e'
  rwa [show matrixOperatorNorm (matTranspose T) = matrixOperatorNorm T by
    rw [matrixOperatorNorm_eq_l2_opNorm, matrixOperatorNorm_eq_l2_opNorm,
      show matTranspose T = Matrix.conjTranspose T by ext i j; rfl,
      Matrix.l2_opNorm_conjTranspose]] at h

private theorem startup_transpose_eval_aemeasurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω → Mat d} (hT : AEMeasurable T μ) (e' : Vec d) :
    AEMeasurable (fun ω ↦ matVecMul (matTranspose (T ω)) e') μ := by
  have h : Continuous (fun A : Mat d ↦ matVecMul (matTranspose A) e') :=
    continuous_id.matrix_transpose.matrix_mulVec continuous_const
  exact h.measurable.comp_aemeasurable hT

private theorem startup_aestrong_vecNorm {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → Vec d} (hf : AEMeasurable f μ) :
    AEStronglyMeasurable (fun ω ↦ vecNorm (f ω)) μ :=
  ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).norm.measurable.comp_aemeasurable hf).aestronglyMeasurable

private theorem startup_short_gap_scale {J : ℕ} {γ p C₀ : ℝ} {g : ℕ}
    (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4) (hp : 2 ≤ p) (hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀)
    (hr : p ^ 2 * γ * blockLength γ ≤ C₀⁻¹) (hg : (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ) :
    1 ≤ (blockLength γ : ℝ) ∧ γ * g ≤ 1 ∧ Real.sqrt (γ * blockLength γ) ≤ p⁻¹ := by
  have hpos : 0 < blockLength γ := Int.ceil_pos.2
    (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
  have hh : 1 ≤ (blockLength γ : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ blockLength γ by omega)
  have hg' : (g : ℝ) ≤ 3 * (J : ℝ) * (blockLength γ : ℝ) := by exact_mod_cast hg
  have hC : 1 ≤ C₀ := (by norm_num : (1 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hC₀)
  have hp0 : 0 < p := by linarith
  have hbase : γ * blockLength γ ≤ p ^ 2 * γ * blockLength γ := by
    calc
      _ = 1 * (γ * blockLength γ) := by rw [one_mul]
      _ ≤ p ^ 2 * (γ * blockLength γ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  refine ⟨hh, ?_, ?_⟩
  · have hJ := mul_le_mul_of_nonneg_right ((le_max_right 256 (3 * (J : ℝ))).trans hC₀)
      (show 0 ≤ γ * blockLength γ by positivity)
    have hprod := mul_le_mul_of_nonneg_left (hbase.trans hr) (show 0 ≤ C₀ by linarith)
    rw [mul_inv_cancel₀ (by linarith : C₀ ≠ 0)] at hprod
    nlinarith only [mul_le_mul_of_nonneg_left hg' hγ.le, hJ, hprod]
  · have hfinal := hr.trans (inv_le_one_of_one_le₀ hC)
    rw [← one_div]
    apply (le_div_iff₀ hp0).2
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [hfinal]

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

/-- Lemma 7.4 (moment radius). The sum of the two deviations from the unit vector has a small moment
radius.
-/
theorem startup_moment_radius_of_inputs :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 1 ≤ C ∧
    0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ a ∈ cellIndex d n (n + 2 + (g : ℤ) - 2),
      let m := n + 2 + (g : ℤ)
      let y := triadicLatticePoint n a
      let T := fun ω ↦ volumeAverageMat (cube y n) (freshTensor M 0 m g ω)
      let η := observationVector M n e' obs 0 m y
      let Z := fun ω ↦ vecNorm (η ω - e') + vecNorm (matVecMul (matTranspose (T ω)) e')
      AEStronglyMeasurable Z M.P.toMeasure ∧
      ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
        eLpNorm Z (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ * blockLength γ)) ∧
        C * Real.sqrt (q * γ * blockLength γ) ≤ C * Real.sqrt q / p := by
  obtain ⟨C₀, A, α, hC₀, hA, hα, hα', hvec⟩ :=
    startup_vector_defect_of_inputs d hd J cstar hcstar l_local_response e_app_scalar
      e_local_fit_weighted p_localized_regularity l_max_elementary e_errors_normalized
      e_g_fresh_moments e_inc_vector e_obs_control
  obtain ⟨_, B, β, _, hB, hβ, hβ', hfresh⟩ := e_g_fresh_moments
  let C := 1 + A + 6 * B * Real.sqrt (3 * (J : ℝ))
  have hC : 1 ≤ C := by dsimp [C]; nlinarith only [hA, mul_nonneg hB.le (Real.sqrt_nonneg (3 * (J : ℝ)))]
  refine ⟨C₀, C, min α β, hC₀, hC, lt_min hα hβ, (min_le_left _ _).trans hα', ?_⟩
  intro γ hγ hγ' p hp hr M hM hR n e' he' obs g hg a ha m y T η Z
  let μ := M.P.toMeasure
  have hαγ := hγ'.trans (min_le_left _ _)
  have hβγ := hγ'.trans (min_le_right _ _)
  have hγ4 := hβγ.trans hβ'
  have ⟨hh, hγg, hrad⟩ := startup_short_gap_scale hγ hγ4 hp hC₀ hr hg
  have hg' : (g : ℝ) ≤ 3 * (J : ℝ) * blockLength γ := by exact_mod_cast hg
  have hnm : n + 2 ≤ m := by dsimp [m]; omega
  obtain ⟨hUn, hUsub, hUvol, hUdist⟩ := startup_fresh_average_geometry hnm ha
  have hT (q : ℝ) (hq : 1 ≤ q) := hfresh γ hγ hβγ M hM hR
    0 m g (cube y n) hUn hUsub hUvol hUdist q hq
  have hTm : AEMeasurable T μ := (hT 1 le_rfl).1.aemeasurable
  let f (ω : ℤ → ShellField d) := matVecMul (matTranspose (T ω)) e'
  let H (ω : ℤ → ShellField d) := matVecMul (matTranspose (1 + T ω)) e'
  let D := fun ω ↦ η ω - H ω
  have hH (ω : ℤ → ShellField d) : H ω = e' + f ω := by
    change (1 + T ω).transpose.mulVec e' = e' + (T ω).transpose.mulVec e'
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mulVec, Matrix.one_mulVec]
  have hpair (ω : ℤ → ShellField d) :
      freshPairMatrix M 0 y m (n + 2) ω = 1 + T ω := by
    unfold freshPairMatrix
    rw [show n + 2 - 2 = n by omega, show (m - (n + 2)).toNat = g by dsimp [m]; omega]
  have hD := hvec γ hγ hαγ p hp hr M hM hR n e' he' obs g hg a ha
  have hD_eq : (fun ω ↦ η ω -
      matVecMul (matTranspose (freshPairMatrix M 0 y m (n + 2) ω)) e') = D := by
    funext ω
    rw [hpair]
  change AEMeasurable (fun ω ↦ η ω -
    matVecMul (matTranspose (freshPairMatrix M 0 y m (n + 2) ω)) e') μ ∧
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      (∫⁻ ω, (ENNReal.ofReal (vecNorm (η ω -
        matVecMul (matTranspose (freshPairMatrix M 0 y m (n + 2) ω)) e'))) ^ q ∂μ) ^
          (1 / q) ≤ ENNReal.ofReal (A * Real.sqrt (q * γ)) at hD
  simp only [hD_eq] at hD
  have hfm : AEMeasurable f μ := startup_transpose_eval_aemeasurable hTm e'
  have hsplit (ω : ℤ → ShellField d) : η ω - e' = D ω + f ω := by
    dsimp [D]
    rw [hH]
    abel
  have hZ : AEStronglyMeasurable Z μ := by
    unfold Z
    simp_rw [hsplit]
    exact (startup_aestrong_vecNorm (hD.1.add hfm)).add (startup_aestrong_vecNorm hfm)
  refine ⟨hZ, fun q hq hq' ↦ ?_⟩
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let X (ω : ℤ → ShellField d) := vecNorm (D ω)
  let Y (ω : ℤ → ShellField d) := matrixOperatorNorm (T ω)
  have hX : eLpNorm X (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (A * Real.sqrt (q * γ)) := by
    rw [startup_eLpNorm_eq_moment hq0 (startup_aestrong_vecNorm hD.1) (fun _ ↦ vecNorm_nonneg _)]
    simpa only [hpair] using hD.2 q hq hq'
  have hY : eLpNorm Y (ENNReal.ofReal q) μ ≤ ENNReal.ofReal
      (3 * B * Real.sqrt (3 * (J : ℝ)) * Real.sqrt (q * γ * blockLength γ)) := by
    have hy := (hT q hq).2.1.trans (ENNReal.ofReal_le_ofReal (hT q hq).2.2)
    have hle : Real.sqrt (q * γ * g) ≤
        Real.sqrt (3 * (J : ℝ)) * Real.sqrt (q * γ * blockLength γ) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 3 * (J : ℝ))]
      exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ q * γ)).trans_eq (by ring))
    have hrp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hγg
    rw [Real.rpow_one] at hrp
    refine hy.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ (B * (Real.sqrt (3 * (J : ℝ)) * Real.sqrt (q * γ * blockLength γ))) * 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hle hB.le) hrp (by positivity) (by positivity)
      _ = _ := by ring
  have hdom (ω : ℤ → ShellField d) : ‖Z ω‖ ≤ (X + (2 : ℝ) • Y) ω := by
    have htriangle : vecNorm (η ω - e') ≤ vecNorm (D ω) + vecNorm (f ω) := by
      rw [hsplit]
      exact norm_add_le (WithLp.toLp 2 (D ω) : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 (f ω))
    have hf := startup_transpose_norm_le (T ω) e'
    rw [he', mul_one] at hf
    rw [Real.norm_of_nonneg (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))]
    change vecNorm (η ω - e') + vecNorm (f ω) ≤ vecNorm (D ω) + 2 * matrixOperatorNorm (T ω)
    linarith only [htriangle, hf]
  constructor
  · refine (eLpNorm_mono_real hZ hdom).trans ((eLpNorm_add_le (ENNReal.one_le_ofReal.2 hq)).trans ?_)
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine (add_le_add hX (mul_le_mul_right hY _)).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsq := Real.sqrt_le_sqrt ((le_mul_of_one_le_right (by positivity : 0 ≤ q * γ) hh))
    dsimp [C]
    nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ A by linarith), Real.sqrt_nonneg (q * γ * blockLength γ)]
  · rw [mul_assoc q, Real.sqrt_mul hq0.le, div_eq_mul_inv]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hrad (by positivity : 0 ≤ C * Real.sqrt q)

/-- Equation (7.43). The observation and fresh multiplier have nearby real-order moments, with the
absolute difference integrable. -/
theorem startup_real_moment_comparison_of_inputs :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 1 ≤ C ∧
    0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ a ∈ cellIndex d n (n + (g : ℤ)),
      let m := n + 2 + (g : ℤ)
      let y := triadicLatticePoint n a
      let η := observationVector M n e' obs 0 m y
      let H := fun ω ↦ matVecMul (matTranspose
        (1 + volumeAverageMat (cube y n) (freshTensor M 0 m g ω))) e'
      let F := fun ω ↦ vecNorm (η ω) ^ p - vecNorm (H ω) ^ p
      Integrable F M.P.toMeasure ∧ (∫ ω, |F ω| ∂M.P.toMeasure) ≤ C * p * Real.sqrt γ := by
  obtain ⟨A₀, A, α, hA₀, hA, hα, _, hvec⟩ :=
    startup_vector_defect_of_inputs d hd J cstar hcstar l_local_response e_app_scalar
      e_local_fit_weighted p_localized_regularity l_max_elementary e_errors_normalized
      e_g_fresh_moments e_inc_vector e_obs_control
  obtain ⟨R₀, R, ρ, hR₀, hR, hρ, _, hradius⟩ :=
    startup_moment_radius_of_inputs d hd J cstar hcstar l_local_response e_app_scalar
      e_local_fit_weighted p_localized_regularity l_max_elementary e_errors_normalized
      e_g_fresh_moments e_inc_vector e_obs_control
  obtain ⟨_, _, β, _, _, hβ, _, hfresh⟩ := e_g_fresh_moments
  obtain ⟨B, hB, hcompare⟩ := Fresh.RealMoment.integral_real_moments_comparison R
  let C₀ := max A₀ R₀
  let C := 1 + B * A * Real.sqrt 2
  have hA₀' : 0 < A₀ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hA₀)
  have hR₀' : 0 < R₀ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hR₀)
  have hC₀ : 0 < C₀ := hA₀'.trans_le (le_max_left _ _)
  let γ₀ := min C₀⁻¹ (min α (min ρ β))
  refine ⟨C₀, C, γ₀, hA₀.trans (le_max_left _ _), by dsimp [C]; exact le_add_of_nonneg_right (by positivity),
    lt_min (inv_pos.mpr hC₀) (lt_min hα (lt_min hρ hβ)), min_le_left _ _, ?_⟩
  intro γ hγ hγ' p hp hr M hM hRmod n e' he' obs g hg a ha m y η H F
  have ha' : a ∈ cellIndex d n (n + 2 + (g : ℤ) - 2) := by
    rwa [show n + 2 + (g : ℤ) - 2 = n + (g : ℤ) by omega]
  let μ := M.P.toMeasure
  let T (ω : ℤ → ShellField d) := volumeAverageMat (cube y n) (freshTensor M 0 m g ω)
  let Z (ω : ℤ → ShellField d) := vecNorm (η ω - e') + vecNorm (matVecMul (matTranspose (T ω)) e')
  let D := fun ω ↦ η ω - H ω
  have hh := hγ'.trans (min_le_right _ _)
  have hργ := (hh.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hβγ := (hh.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hAcon := hr.trans (inv_anti₀ hA₀' (le_max_left _ _))
  have hRcon := hr.trans (inv_anti₀ hR₀' (le_max_right _ _))
  have ⟨hDm, hD⟩ := hvec γ hγ (hh.trans (min_le_left _ _)) p hp hAcon M hM hRmod
    n e' he' obs g hg a ha'
  have hpair (ω : ℤ → ShellField d) :
      freshPairMatrix M 0 y m (n + 2) ω = 1 + T ω := by
    unfold freshPairMatrix
    rw [show n + 2 - 2 = n by omega, show (m - (n + 2)).toNat = g by dsimp [m]; omega]
  have hD_eq : (fun ω ↦ η ω -
      matVecMul (matTranspose (freshPairMatrix M 0 y m (n + 2) ω)) e') = D := by
    funext ω
    rw [hpair]
  change AEMeasurable (fun ω ↦ η ω -
    matVecMul (matTranspose (freshPairMatrix M 0 y m (n + 2) ω)) e') μ at hDm
  rw [hD_eq] at hDm
  have ⟨hZm, hZ⟩ := hradius γ hγ hργ p hp hRcon M hM hRmod n e' he' obs g hg a ha'
  have hZ' (q : ℕ) (hq : 1 ≤ q) (hq' : q ≤ ⌈3 * p⌉₊) :
      eLpNorm Z (q : ℝ≥0∞) μ ≤ ENNReal.ofReal (R * Real.sqrt q / p) := by
    have hqreal : (q : ℝ) ≤ 4 * p :=
      (Nat.cast_le.2 hq').trans ((Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * p)).le.trans (by linarith))
    rw [← ENNReal.ofReal_natCast]
    exact (hZ q (by exact_mod_cast hq) hqreal).1.trans (ENNReal.ofReal_le_ofReal
      (hZ q (by exact_mod_cast hq) hqreal).2)
  have hnm : n + 2 ≤ m := by dsimp [m]; omega
  obtain ⟨hUn, hUsub, hUvol, hUdist⟩ := startup_fresh_average_geometry hnm ha'
  have hTm := (hfresh γ hγ hβγ M hM hRmod 0 m g (cube y n) hUn hUsub hUvol hUdist 1 le_rfl).1.aemeasurable
  have hHm : AEMeasurable H μ := by
    have hc : Continuous (fun X : Mat d ↦ matVecMul (matTranspose (1 + X)) e') :=
      (continuous_const.add continuous_id).matrix_transpose.matrix_mulVec continuous_const
    exact hc.measurable.comp_aemeasurable hTm
  have hηm : AEMeasurable η μ := by
    have h : η = D + H := by
      funext ω
      change η ω = η ω - H ω + H ω
      exact (sub_add_cancel _ _).symm
    rw [h]
    exact hDm.add hHm
  let G (ω : ℤ → ShellField d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (η ω)
  let H' (ω : ℤ → ShellField d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (H ω)
  have hGm : AEStronglyMeasurable G μ :=
    ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp_aemeasurable hηm).aestronglyMeasurable
  have hH'm : AEStronglyMeasurable H' μ :=
    ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp_aemeasurable hHm).aestronglyMeasurable
  have hdom : ∀ᵐ ω ∂μ, max ‖G ω‖ ‖H' ω‖ ≤ 1 + ‖Z ω‖ := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    change max (vecNorm (η ω)) (vecNorm (H ω)) ≤ 1 + |Z ω|
    rw [abs_of_nonneg (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))]
    have hηeq : η ω = e' + (η ω - e') := by abel
    have hHeq : H ω = e' + matVecMul (matTranspose (T ω)) e' := by
      unfold H
      change (1 + T ω).transpose.mulVec e' = e' + (T ω).transpose.mulVec e'
      rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mulVec, Matrix.one_mulVec]
    refine max_le ?_ ?_
    · have h := norm_add_le (WithLp.toLp 2 e' : EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 (η ω - e'))
      change vecNorm (e' + (η ω - e')) ≤ vecNorm e' + vecNorm (η ω - e') at h
      rw [← hηeq, he'] at h
      exact h.trans (add_le_add_right (le_add_of_nonneg_right (vecNorm_nonneg _)) _)
    · rw [hHeq]
      have h := norm_add_le (WithLp.toLp 2 e' : EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 (matVecMul (matTranspose (T ω)) e'))
      change _ ≤ vecNorm e' + vecNorm (matVecMul (matTranspose (T ω)) e') at h
      rw [he'] at h
      exact h.trans (add_le_add_right (le_add_of_nonneg_left (vecNorm_nonneg _)) _)
  obtain ⟨hfin, hbound⟩ := (hcompare μ p Z hp hZm hZ').2 G H' hGm hH'm hdom
  have hLp : eLpNorm (fun ω ↦ G ω - H' ω) 2 μ ≤ ENNReal.ofReal (A * Real.sqrt (2 * γ)) := by
    have hd := hD 2 (by norm_num) (by linarith)
    have hnorm : eLpNorm (fun ω ↦ G ω - H' ω) (2 : ℝ≥0∞) μ =
        eLpNorm (fun ω ↦ vecNorm (D ω)) (2 : ℝ≥0∞) μ :=
      eLpNorm_congr_norm_ae (hGm.sub hH'm) (startup_aestrong_vecNorm hDm)
        (Filter.Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (vecNorm_nonneg (D ω))).symm)
    have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    calc
      _ = eLpNorm (fun ω ↦ vecNorm (D ω)) 2 μ := hnorm
      _ = eLpNorm (fun ω ↦ vecNorm (D ω)) (ENNReal.ofReal 2) μ :=
        congrArg (fun q ↦ eLpNorm (fun ω ↦ vecNorm (D ω)) q μ) htwo.symm
      _ ≤ _ := ?_
    rw [startup_eLpNorm_eq_moment (by norm_num : (0 : ℝ) < 2)
      (startup_aestrong_vecNorm hDm) (fun _ ↦ vecNorm_nonneg _)]
    change (∫⁻ ω, (ENNReal.ofReal (vecNorm (η ω -
      matVecMul (matTranspose (freshPairMatrix M 0 y m (n + 2) ω)) e'))) ^ (2 : ℝ) ∂μ) ^
      (1 / (2 : ℝ)) ≤ _ at hd
    simpa only [hpair] using hd
  have hF : AEStronglyMeasurable F μ :=
    ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp_aestronglyMeasurable hGm.norm).sub
      ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp_aestronglyMeasurable hH'm.norm)
  have hFi : Integrable F μ := hfin.mono hF (Filter.Eventually.of_forall fun _ ↦ by
    simp only [Real.norm_eq_abs, abs_abs]; exact le_rfl)
  refine ⟨hFi, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hbound.trans ?_)⟩
  refine (mul_le_mul_right hLp _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  apply ENNReal.ofReal_le_ofReal
  dsimp [C]
  nlinarith only [show 0 ≤ p * Real.sqrt γ by positivity]

end

end AZCondensed.Startup
