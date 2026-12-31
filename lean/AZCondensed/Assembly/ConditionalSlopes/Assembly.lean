module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.threeScaleLadder
public import AZCondensed.Frozen.Defs.observationTilt
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import AZCondensed.Frozen.Defs.twoLevelSigma
public import AZCondensed.Frozen.Defs.twoLevelSigmaLin
public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.sigmaLE
import AZCondensed.Assembly.TwoLevel.FreshShells
import AZCondensed.Slopes.Conditional2.Proposition
import AZCondensed.Slopes.Conditional.Ladder
import AZCondensed.Slopes.SecondRemainder.FreshMeasurable
import AZCondensed.Slopes.SecondRemainder.ObservationAlgebra
import AZCondensed.Slopes.Tilt.QuadraticMoment
import AZCondensed.TwoLevel.StartupB.AffineReadout
import AZCondensed.TwoLevel.StartupB.Measurable

/-! # Proof of Proposition 8.2 -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Assembly

/-- The conditional slope estimates given the two preceding section statements. -/
theorem conditional_slopes_of_inputs (d : ℕ) (hd : 2 ≤ d)
    (two_level :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ Cζ : ℝ, 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m L₁ c : ℤ, n + 2 ≤ c → blockLength γ ≤ m - L₁ →
      (J : ℤ) * blockLength γ ≤ L₁ - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ k ∈ cellIndex d (L₁ - 2) (m - 2), ∀ k' ∈ cellIndex d (c - 2) (L₁ - 2),
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun i ↦ (k i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (k' i : ℝ)
    let μ := M.P.toMeasure.completion
    let D := fun ω : ℤ → ShellField d ↦
      twoLevelSigma M m L₁ c z z' ω - twoLevelSigmaLin M m L₁ c z z' ω
    AEMeasurable D M.P.toMeasure ∧
    ∀ ζ : (ℤ → ShellField d) → ℝ, (∀ᵐ ω ∂μ, 0 ≤ ζ ω) → Measurable[sigmaLE M c] ζ →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂μ) = 1 →
      (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ (4 * p)) →
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) *
        (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (D ω))) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * q))))
    (maximal_function : ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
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
      C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt p) ≤ C * Real.sqrt (γ / blockLength γ)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨J₀, hJ₀, H⟩ := Slopes.conditional_slope_moments_of_inputs d hd
    Assembly.TwoLevel.fresh_tensor_eq_sum_one_shell_tensor two_level maximal_function
  refine ⟨J₀, hJ₀, ?_⟩
  intro J hJ cstar hcstar
  obtain ⟨C₀, hC₀, C, γ₀, hC, hγ₀, hγ₀C₀, H⟩ := H J hJ cstar hcstar
  refine ⟨C₀, hC₀, C, γ₀, hC, hγ₀, hγ₀C₀, ?_⟩
  intro γ hγ hγmax p hp hpγ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk
    S scales m L c ht zi hzi zj hzj z z' P sigma sigmaLin Z
  obtain ⟨hlin, hShell, hMoment, hWeighted⟩ :=
    H γ hγ hγmax p hp hpγ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk m L c ht zi hzi zj hzj
  have hγ₄ : γ ≤ 1 / 4 :=
    (hγmax.trans hγ₀C₀).trans (by
      rw [one_div]
      exact inv_anti₀ (by norm_num)
        ((by norm_num : (4 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hC₀)))
  obtain ⟨i, hm, hL, hc⟩ := ht
  obtain ⟨hnc, hmL, hLc, _⟩ :=
    Slopes.threeScaleLadder_triple_bounds hγ hγ₄ n g₀ hg₀ hg₁ J k (hJ₀.trans hJ) hk i hm hL hc
  let Sr := Slopes.linearSlopeShell M m L c z z'
  refine ⟨⟨Sr, hShell, Filter.Eventually.of_forall hlin, ?_⟩, ?_, ?_, hWeighted⟩
  · intro q hq
    have hqpos : 0 < q := zero_lt_one.trans_le hq
    refine le_trans (Finset.sum_le_sum fun r hr ↦ ?_) (hMoment q hq)
    let X (ω : ℤ → ShellField d) := Book.Ch02.matrixOperatorNorm (Sr r (ω r))
    have hmeas : AEStronglyMeasurable X P :=
      (ShellField.continuous_matrixOperatorNorm.measurable.comp
        ((hShell r hr).1.comp (ShellField.measurable_shellCoordinate r))).aestronglyMeasurable
    change (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ q ∂P) ^ (1 / q) ≤ eLpNorm X (ENNReal.ofReal q) P
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hqpos).ne'
      ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hqpos.le]
    have hX (ω : ℤ → ShellField d) : ‖X ω‖ₑ = ENNReal.ofReal (X ω) :=
      Real.enorm_eq_ofReal (Book.Ch02.matrixOperatorNorm_nonneg _)
    simp only [hX, le_refl]
  · have hh : 1 ≤ blockLength γ := by omega
    have hgap : 1 ≤ L - c := by
      exact (one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ J by omega)) hh).trans hLc
    have hz : z ∈ cube (0 : Vec d) (m - 2) := Set.mem_vadd_set.2 ⟨z, hzi, zero_add _⟩
    have hz' : z' ∈ cube z (L - 2) := Set.mem_vadd_set.2 ⟨_, hzj, rfl⟩
    have hWM : cube z L ⊆ cube (0 : Vec d) m := by
      simpa only [sub_add_cancel] using Slopes.observation_cube_subset (n := L - 1) (by omega) hz
    have hVW : cube z' c ⊆ cube z L := by
      simpa only [sub_add_cancel] using Slopes.observation_cube_subset (n := c - 1) (by omega) hz'
    have hS : cube z (L - 2) ⊆ cube (0 : Vec d) m := by
      simpa only [show L - 3 + 1 = L - 2 by omega] using
        Slopes.observation_cube_subset (n := L - 3) (by omega) hz
    exact TwoLevel.startup_twoLevelSigma_aemeasurable M m L c z z' hWM hVW
      (Slopes.measurable_freshPairMatrix_centered M z m L hS).aemeasurable
  · unfold Z observationTilt
    apply AEMeasurable.div_const
    refine Slopes.tilt_latticeAverage_aemeasurable (by omega) z' fun j hj ↦ ?_
    have hy : z' + (3 : ℝ) ^ n • (fun l ↦ (j l : ℝ)) ∈ cube z' (c - 2) :=
      Set.mem_vadd_set.2 ⟨_, hj, rfl⟩
    have hObs := TwoLevel.measurable_startup_observation_of_inner M n c z' _ e' obs hnc hy he'
    exact (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable.comp
      hObs).pow_const p).aemeasurable

end AZCondensed.Assembly
