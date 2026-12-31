module

public import AZCondensed.Local.Response.FreshResponse
public import AZCondensed.Local.Response.Gradient
import AZCondensed.Local.Response.ResponseEstimate
import AZCondensed.Local.Response.Geometry

/-! The local response bound with the slope supplied by the fresh gradient. -/

public section

open MeasureTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Local.Response

/-- Lemma 7.2. The response differs from the affine loading at the fresh coarse slope by order √(q
γ) in the scaled oscillation moment. -/
theorem local_response_moment_le_of_inputs (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (osc_defect : ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ x : Vec d) (m₀ j : ℤ), 0 ≤ m₀ - j →
    ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    (x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀) →
    ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
      AEMeasurable (fun ω ↦ Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled j (cube x j)
        (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y - vecDot (η ω) y)) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled j (cube x j)
          (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y - vecDot (η ω) y))) ^ q
        ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (C * (1 + ((m₀ - j : ℤ) : ℝ)) * Real.sqrt (q * γ)) *
        (∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm (η ω)) ^ (2 * q)
          ∂M.P.toMeasure) ^ (1 / (2 * q)))
    (fresh_sum :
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
          C * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (t * q)))
    (fresh_increment : ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m : ℤ) (g : ℕ) (x y : cube z m),
    (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
    (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (y.1 - a)) →
    Book.Ch02.vecNorm (x.1 - y.1) ≤ Real.sqrt d * (3 : ℝ) ^ (m - (g : ℤ)) →
    ∀ q : ℝ, 1 ≤ q →
    let B := C * Real.sqrt (q * γ) *
      ∑ j ∈ Finset.Icc 1 g, (3 : ℝ) ^ (-(1 - γ) * (j : ℝ))
    AEStronglyMeasurable (fun ω ↦ freshTensorAt M z m g ω x - freshTensorAt M z m g ω y) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm
        (freshTensorAt M z m g ω x - freshTensorAt M z m g ω y))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B ∧
      B ≤ C' * Real.sqrt (q * γ)) :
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
    ∀ e : Vec d, vecNorm e = 1 → ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    let L : ℤ := m - g
    (∫⁻ ω, (ENNReal.ofReal (oscillationScaled L (cube z L)
      (fun y ↦ harmonicCubeFun M 0 m ω e y - vecDot (matVecMul (freshPairMatrix M 0 z m L ω) e) y))) ^ q
      ∂M.P.toMeasure) ^ (1 / q) ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨C₀f, h₀f, hf⟩ :=
    fresh_response_oscillation_le_of_inputs d hd J hJ cstar hcstar osc_defect fresh_sum
  obtain ⟨C₀g, h₀g, hg⟩ := fresh_gradient_fluctuation_le_of_inputs J cstar fresh_increment
  let C₀ := max C₀f C₀g
  have hC₀f : 0 < C₀f := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left ..).trans h₀f)
  have hC₀g : 0 < C₀g := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left ..).trans h₀g)
  have hC₀ : 0 < C₀ := hC₀f.trans_le (le_max_left ..)
  refine ⟨C₀, h₀f.trans (le_max_left ..), ?_⟩
  intro A hA
  obtain ⟨Cf, γf, hCf, hγf, _, hf⟩ := hf A hA
  obtain ⟨Cg, γg, hCg, hγg, _, hg⟩ := hg A hA
  let K := unitMeanZeroPoincareConst d * (d : ℝ)
  have hK : 0 ≤ K := mul_nonneg (unitMeanZeroPoincareConst_nonneg _) (Nat.cast_nonneg _)
  let C := Cf + K * Cg
  have hC : 1 ≤ C := hCf.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨2 * C, min (min γf γg) C₀⁻¹, by linarith, lt_min (lt_min hγf hγg) (inv_pos.mpr hC₀),
    min_le_right .., ?_⟩
  intro γ hγ hγmax p hp hpγ M hM hrot n m g hn hgmax z hz hzgrid e he q hq hqmax L
  have hq0 : 0 < q := by linarith
  have hf' := hf γ hγ (hγmax.trans ((min_le_left ..).trans (min_le_left ..))) p hp
    (hpγ.trans (inv_anti₀ hC₀f (le_max_left ..))) M hM hrot n m g hn hgmax z hz hzgrid e he q hq hqmax
  have hg' := hg γ hγ (hγmax.trans ((min_le_left ..).trans (min_le_right ..))) p hp
    (hpγ.trans (inv_anti₀ hC₀g (le_max_right ..))) M hM hrot n m g hn hgmax z hz hzgrid e he q hq hqmax
  let μ := M.P.toMeasure
  let V := cube z L
  let s (ω : ℤ → ShellField d) := matVecMul (freshPairMatrix M 0 z m L ω) e
  let F (ω : ℤ → ShellField d) := oscillationScaled L V
    (fun y ↦ harmonicCubeFun M 0 m ω e y - freshSolutionFun M 0 m g ω e y)
  let G (ω : ℤ → ShellField d) := normalizedL2On V
    (fun y ↦ vecNorm (e - s ω + matVecMul (freshTensor M 0 m g ω y) e))
  let T (ω : ℤ → ShellField d) := oscillationScaled L V
    (fun y ↦ harmonicCubeFun M 0 m ω e y - vecDot (s ω) y)
  have hsub : V ⊆ cube (0 : Vec d) m := cube_response_subset hz hzgrid
  have hT (ω) : T ω ≤ F ω + K * G ω := oscillationScaled_coarse_slope_le M m L g z hsub ω e
  have hGm : AEStronglyMeasurable G μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg')
  have hg0 : ∀ ω, 0 ≤ G ω := fun _ ↦ normalizedL2On_nonneg _ _
  have hgq : (∫⁻ ω, (ENNReal.ofReal (G ω)) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (Cg * Real.sqrt (q * γ)) := by
    change eLpNorm G (ENNReal.ofReal q) μ ≤ _ at hg'
    rw [eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top hGm,
      ENNReal.toReal_ofReal hq0.le, eLpNorm'_eq_lintegral_enorm] at hg'
    simpa only [Real.enorm_of_nonneg (hg0 _)] using hg'
  have hb : (∫⁻ ω, (ENNReal.ofReal (K * G ω)) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
    simp_rw [ENNReal.ofReal_mul hK, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    rw [lintegral_const_mul' _ _ (by finiteness), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    refine (mul_le_mul' le_rfl hgq).trans ?_
    rw [← ENNReal.ofReal_mul hK]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [C]
    have hnon := mul_nonneg (show 0 ≤ Cf by linarith) (Real.sqrt_nonneg (q * γ))
    nlinarith only [hnon]
  have hB : (∫⁻ ω, (ENNReal.ofReal (F ω) + ENNReal.ofReal (K * G ω)) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (2 * C * Real.sqrt (q * γ)) := by
    calc
      _ ≤ 2 * ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
        refine lintegral_rpow_add_le_two_mul
          ((hGm.aemeasurable.const_mul K).ennreal_ofReal) hq (hf'.trans (ENNReal.ofReal_le_ofReal ?_)) hb
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ K * Cg))
          (Real.sqrt_nonneg _)
      _ = _ := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
        congr 1
        ring
  change (∫⁻ ω, (ENNReal.ofReal (T ω)) ^ q ∂μ) ^ (1 / q) ≤ _
  refine le_trans ?_ hB
  apply ENNReal.rpow_le_rpow _ (by positivity)
  refine lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow ?_ hq0.le
  rw [← ENNReal.ofReal_add (oscillationScaled_nonneg _ _ _) (mul_nonneg hK (hg0 ω))]
  exact ENNReal.ofReal_le_ofReal (hT ω)

end AZCondensed.Local.Response
