module

public import AZCondensed.TwoLevel.StartupA.Directional
public import AZCondensed.TwoLevel.StartupA.Clock

/-! # The three startup estimates on the first observation scales -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Startup

/-- Lemma 7.4.
The observation approximation, base lower bound, and short-scale growth estimate hold
with common constants at the scope of the startup declaration. -/
theorem startup_of_inputs (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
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
    (e_obs_base_comparison :
      ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 1 ≤ C ∧
        0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
          let S := observationMoment M n e' obs p (n + 2) 0
          S < ⊤ ∧ |S.toReal - 1| ≤ C * p * Real.sqrt γ ∧ C * p * Real.sqrt γ ≤ 1 / 2)
    (e_obs_multiplier :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g : ℕ, 1 ≤ g → (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    let S := observationMoment M n e' obs p (n + 2 + g) 0
    S < ⊤ ∧ |S.toReal - (3 : ℝ) ^ (growthExponent d p * γ * (g : ℝ))| ≤
      C * p * Real.sqrt γ + C * p ^ 2 * γ ∧
      C * p * Real.sqrt γ + C * p ^ 2 * γ ≤ (2 * C) * p * Real.sqrt γ)
    (l_g_startup_positive :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
      let S := observationMoment M n e' obs p (n + 2 + g) 0
      let F := (3 : ℝ) ^ (growthExponent d p * γ * (g : ℝ))
      S < ⊤ ∧ F - C * p * Real.sqrt γ ≤ S.toReal ∧
        1 - C / Real.sqrt (blockLength γ : ℝ) ≤ F - C * p * Real.sqrt γ ∧
        1 / 2 ≤ 1 - C / Real.sqrt (blockLength γ : ℝ)) :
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
  obtain ⟨A₀, A, α, hA₀, hA, hα, _, happrox⟩ :=
    startup_vector_defect_of_inputs d hd J cstar hcstar l_local_response e_app_scalar
      e_local_fit_weighted p_localized_regularity l_max_elementary e_errors_normalized
      e_g_fresh_moments e_inc_vector e_obs_control
  obtain ⟨B₀, β, hB₀, hβ, _, hbase⟩ :=
    startup_base_lower_of_inputs d J cstar e_obs_base_comparison
  obtain ⟨D₀, hD₀, hclock⟩ := startup_short_clock_of_inputs d J cstar
    e_obs_base_comparison e_obs_multiplier l_g_startup_positive
  let C₀ := max A₀ (max B₀ D₀)
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hA₀' : 0 < A₀ := (mul_pos (by norm_num : (0 : ℝ) < 3) hJpos).trans_le
    ((le_max_right _ _).trans hA₀)
  have hB₀' : 0 < B₀ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hB₀)
  have hD₀' : 0 < D₀ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hD₀)
  have hCA : C₀⁻¹ ≤ A₀⁻¹ := inv_anti₀ hA₀' (le_max_left _ _)
  have hCB : C₀⁻¹ ≤ B₀⁻¹ := inv_anti₀ hB₀' ((le_max_left _ _).trans (le_max_right _ _))
  have hCD : C₀⁻¹ ≤ D₀⁻¹ := inv_anti₀ hD₀' ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C₀, hA₀.trans (le_max_left _ _), ?_⟩
  intro lam hlam
  obtain ⟨D, δ, _, hδ, _, hclock⟩ := hclock lam hlam
  let γ₀ := min C₀⁻¹ (min α (min β δ))
  have hC₀' : 0 < C₀ := hA₀'.trans_le (le_max_left _ _)
  refine ⟨max A D, γ₀, hA.trans (le_max_left _ _),
    lt_min (inv_pos.mpr hC₀') (lt_min hα (lt_min hβ hδ)), min_le_left _ _, ?_⟩
  intro γ hγ hγ' p hp hr M hM hR n e' he' obs g hg m
  have hh := hγ'.trans (min_le_right _ _)
  have hαγ := hh.trans (min_le_left _ _)
  have hβδ := hh.trans (min_le_right _ _)
  have hβγ := hβδ.trans (min_le_left _ _)
  have hδγ := hβδ.trans (min_le_right _ _)
  obtain ⟨hlo, hfin⟩ := hbase γ hγ hβγ p hp (hr.trans hCB) M hM hR n e' he' obs
  refine ⟨?_, hlo, hfin, ?_⟩
  · intro k hk y X
    have H := happrox γ hγ hαγ p hp (hr.trans hCA) M hM hR n e' he' obs g hg k hk
    have he (ω : ℤ → ShellField d) :
        freshPairMatrix M 0 y m (n + 2) ω =
          1 + volumeAverageMat (cube y n) (freshTensor M 0 m g ω) := by
      unfold freshPairMatrix
      rw [show n + 2 - 2 = n by omega, show (m - (n + 2)).toNat = g by dsimp [m]; omega]
    change AEMeasurable (fun ω ↦ observationVector M n e' obs 0 m y ω -
      matVecMul (matTranspose (freshPairMatrix M 0 y m (n + 2) ω)) e') M.P.toMeasure ∧
      ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
        (∫⁻ ω, (ENNReal.ofReal (Book.Ch02.vecNorm (observationVector M n e' obs 0 m y ω -
          matVecMul (matTranspose (freshPairMatrix M 0 y m (n + 2) ω)) e'))) ^ q ∂M.P.toMeasure) ^
            (1 / q) ≤ ENNReal.ofReal (A * Real.sqrt (q * γ)) at H
    simp only [he] at H
    exact ⟨H.1, fun q hq hq' ↦ (H.2 q hq hq').trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))⟩
  · intro hratio S
    obtain ⟨hpos, hfin, h⟩ := hclock γ hγ hδγ p hp (hr.trans hCD) M hM hR
      n e' he' obs g hg hratio
    exact ⟨hpos, hfin, h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) (Real.sqrt_nonneg _))⟩

end AZCondensed.Startup
