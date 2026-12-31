module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.freshSolutionFun
public import AZCondensed.Frozen.Defs.sigmaLE
public import AZCondensed.Local.Response.TensorAt
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.twoLevelDifference
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
import AZCondensed.Local.Response.Response
import AZCondensed.Local.Response.CoarseSlope
import AZCondensed.Local.Response.HarmonicPair
import AZCondensed.Local.Response.DriftAssembly
import AZCondensed.Local.Response.DriftMeasurable
import AZCondensed.Local.Response.Homogeneity
import AZCondensed.Local.Response.ParentForcing
import AZCondensed.Maximal.Order.Small
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.FreshShellL8

/-! The two-level difference and its restriction forcing in the local range. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Support
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open DivergenceFormProcess.Form DivergenceFormProcess.Decay
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Local.Response

noncomputable section

private theorem coarseShellAverage_same {d : ℕ} (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) : coarseShellAverage z m m ω = 0 := by
  ext i j
  simp [coarseShellAverage, volumeAverageMat, volumeAverage, Cutoff.finiteShellIncrement_apply_entry]

private theorem local_p_range {γ p C₀ : ℝ} (hγ : 0 < γ) (hγle : γ ≤ 1 / 4) (hp : 2 ≤ p)
    (hC₀ : 1 ≤ C₀) (hpr : p ^ 2 * γ * blockLength γ ≤ C₀⁻¹) :
    1 ≤ blockLength γ ∧ p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) ∧ p * Real.sqrt γ ≤ 1 := by
  have hh : 0 < blockLength γ := Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
  have hh1 : 1 ≤ blockLength γ := by omega
  have hhR : 1 ≤ (blockLength γ : ℝ) := by exact_mod_cast hh1
  have ht : 0 < γ * (blockLength γ : ℝ) := by positivity
  have hpr' : p ^ 2 * (γ * blockLength γ) ≤ 1 := by
    rw [← mul_assoc]
    exact hpr.trans (inv_le_one_of_one_le₀ hC₀)
  have hsmall : p * Real.sqrt (γ * (blockLength γ : ℝ)) ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).1
    rw [mul_pow, Real.sq_sqrt ht.le, one_pow]
    exact hpr'
  refine ⟨hh1, ?_, ?_⟩
  · rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow,
      ← one_div, le_div_iff₀ (Real.sqrt_pos.2 ht)]
    exact hsmall
  · refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith : 0 ≤ p)).trans hsmall
    exact le_mul_of_one_le_right hγ.le hhR

/-- Equation (7.33). The size of the two-level response difference and its forcing is of order
`|ξ| √(q γ)` in the local range. -/
theorem two_level_difference_size_moment_le_of_inputs
    (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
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
      B ≤ C' * Real.sqrt (q * γ))
    (fresh_moments : ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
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
    (errors_normalized : ∃ J : ℕ, 64 ≤ J ∧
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

    (max_affine_defect : ∃ C : ℝ, 0 < C ∧
      ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (y : Vec d) (j : ℤ) (ξ : Vec d),
        let U := cube y j
        let F := harmonicCubeFun M y j ω ξ
        ∀ u : H1Function U, u.toFun =ᵐ[volume.restrict U] F →
          normalizedSize M j U u 0 ≤ ENNReal.ofReal (Real.sqrt d * Book.Ch02.vecNorm ξ) ∧
          oscillationScaled j U (fun x ↦ u x - vecDot ξ x) ≤
            C * Book.Ch02.vecNorm ξ *
              min 1 (homogenizationError y j (1 / 16) (coeffField M.nu j ω) (sigmaBar M j)))
    (max_restriction_drift : ∀ A : ℝ, 1 ≤ A →
      ∃ C > 0, ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
      ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (q : ℝ), 1 ≤ q → q ≤ A * p →
      ∀ (y z : Vec d) (j i : ℤ), z ∈ cube y (j - 2) →
      blockLength γ ≤ j - i →
      let W := cube y j
      let V := cube z i
      ∃ D : (ℤ → ShellField d) → ℝ,
        AEMeasurable D M.P.toMeasure ∧ (∀ᵐ ω ∂M.P.toMeasure, 1 ≤ D ω) ∧
        (∫⁻ ω, ENNReal.ofReal (D ω) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i))) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (u : H1Function W) (g : VectorL2 W),
          IsNormalizedPair M j W (coeffField M.nu j ω) u g →
          let g' : Vec d → Vec d := fun x ↦ g x + (u x - volumeAverage V u) •
            skewFieldDiv (fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x) x
          sizeDelta M i V (g' - (g : Vec d → Vec d)) ≤ ENNReal.ofReal (Real.sqrt (q * γ) * D ω)) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n m L₁ c : ℤ), n + 2 ≤ c →
    ∀ (_hML : blockLength γ ≤ m - L₁) (_hLc : (J : ℤ) * blockLength γ ≤ L₁ - c),
    m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ k k' : Fin d → ℤ,
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun i ↦ (k i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (k' i : ℝ)
    ∀ (_hz : z ∈ cube 0 (m - 2)), z' - z ∈ cube 0 (L₁ - 2) →
    ∀ (_hS : cube z L₁ ⊆ cube 0 m) (_hD : cube z' c ⊆ cube z L₁),
    ∀ ξ : Vec d,
    let N : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
      let u := harmonicCubeFun M 0 m ω ξ
      let w_pc := twoLevelDifference M m L₁ z ω ξ
      let g_b : Vec d → Vec d := fun x ↦
        (u x - volumeAverage (cube z L₁) u) •
          DivergenceFormProcess.Decay.skewFieldDiv
            (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L₁ ω y) x
      ENNReal.ofReal (Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled
        L₁ (cube z L₁) w_pc) + sizeDelta M L₁ (cube z L₁) g_b
    AEMeasurable N M.P.toMeasure ∧
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
      (∫⁻ ω, N ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Book.Ch02.vecNorm ξ * Real.sqrt (q * γ)) := by
  obtain ⟨Ca, hCa, ha⟩ := max_affine_defect
  obtain ⟨_, _, derr⟩ := errors_normalized
  obtain ⟨Ce, γe, hCe, hγe, hγe', herr⟩ := derr cstar hcstar.1 hcstar.2
  obtain ⟨C₀f, h₀f, hf⟩ := local_response_moment_le_of_inputs d hd J hJ cstar hcstar
    osc_defect fresh_sum fresh_increment
  obtain ⟨C₀s, h₀s, hs⟩ := coarse_slope_moment_le_of_inputs J hJ cstar hcstar fresh_moments
  let C₀ := max C₀f C₀s
  have hC₀f : 0 < C₀f := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left ..).trans h₀f)
  have hC₀s : 0 < C₀s := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left ..).trans h₀s)
  have hC₀ : 0 < C₀ := hC₀f.trans_le (le_max_left ..)
  have hJp : 0 < (3 * (J : ℝ)) := by
    have : 0 < J := by omega
    positivity
  refine ⟨C₀, h₀f.trans (le_max_left ..), ?_⟩
  intro A hA
  obtain ⟨Cf, γf, hCf, hγf, _, hf⟩ := hf A hA
  obtain ⟨Cs, γs, hCs, hγs, _, hs⟩ := hs A hA
  obtain ⟨Cr, hCr, γr, hγr, hr⟩ := max_restriction_drift A hA
  obtain ⟨γw, hγw, hw⟩ := AZCondensed.Maximal.order_small_bounds (1 / (3 * (J : ℝ))) (by positivity)
  let η := min (min γf γs) (min γe γr)
  let θ := min γw (min (A⁻¹ ^ 2) C₀⁻¹)
  let Bc := Ca * Cs * Ce * (2 * Real.sqrt 2)
  let Bd := Real.sqrt (d : ℝ) * (Cr * (3 : ℝ) ^ Cr)
  let C := Cf + Bc + Bd
  have hC : 1 ≤ C := hCf.trans ((le_add_of_nonneg_right (by positivity : 0 ≤ Bc)).trans
    (le_add_of_nonneg_right (by positivity : 0 ≤ Bd)))
  refine ⟨4 * C, min η θ, by linarith, lt_min (lt_min (lt_min hγf hγs) (lt_min hγe hγr))
    (lt_min hγw (lt_min (by positivity) (inv_pos.mpr hC₀))),
    (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)), ?_⟩
  intro γ hγ hγmax p hp hpγ M hM hrot n m L₁ c hnc hML hLc hGap
    k k' z z' hz hz' hS hD ξ size
  have hγf' : γ ≤ γf := hγmax.trans ((min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..)))
  have hγs' : γ ≤ γs := hγmax.trans ((min_le_left ..).trans ((min_le_left ..).trans (min_le_right ..)))
  have hγe'' : γ ≤ γe := hγmax.trans ((min_le_left ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hγr' : γ ≤ γr := hγmax.trans ((min_le_left ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have hγw' : γ ≤ min γw (1 / 4) :=
    le_min (hγmax.trans ((min_le_right ..).trans (min_le_left ..))) (hγe''.trans hγe')
  have hγA : Real.sqrt γ ≤ A⁻¹ := by
    have h := hγmax.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ A⁻¹)] using Real.sqrt_le_sqrt h
  have hC₀1 : 1 ≤ C₀ := (by norm_num : (1 : ℝ) ≤ 256).trans
    ((le_max_left ..).trans (h₀f.trans (le_max_left ..)))
  obtain ⟨hh, hpord, hpg⟩ := local_p_range hγ (hγe''.trans hγe') hp hC₀1 hpγ
  have hJnonneg : (0 : ℤ) ≤ J := by positivity
  have hLc' : c ≤ L₁ := by linarith only [hLc, mul_nonneg hJnonneg (show 0 ≤ blockLength γ by omega)]
  have hML' : L₁ ≤ m := by omega
  have hg : ((m - L₁).toNat : ℤ) = m - L₁ := Int.toNat_of_nonneg (by omega)
  have hgmax : (m - L₁ : ℤ) ≤ 3 * (J : ℤ) * blockLength γ := by omega
  have hgmaxR : ((m : ℝ) - L₁) ≤ 3 * (J : ℝ) * blockLength γ := by exact_mod_cast hgmax
  have hzgrid : ∃ k : Fin d → ℤ, z = fun i ↦ (3 : ℝ) ^ (L₁ - 2) * k i := ⟨k, rfl⟩
  have hzgrid' : ∃ k : Fin d → ℤ, z' - z = fun i ↦ (3 : ℝ) ^ (c - 2) * k i := by
    exact ⟨k', add_sub_cancel_left _ _⟩
  refine ⟨?_, ?_⟩
  · have hAp : 1 ≤ A * p := one_le_mul_of_one_le_of_one_le hA (by linarith)
    have hsm := (hs γ hγ hγs' p hp (hpγ.trans (inv_anti₀ hC₀s (le_max_right ..)))
      M hM hrot n m L₁ c hnc hML hLc hGap z z' hz hz' hzgrid hzgrid' hD hS ξ 1 le_rfl hAp).1
    exact two_level_size_aemeasurable M m L₁ z hML' hS ξ hsm.aemeasurable
  intro q hq hqmax
  have hq0 : 0 < q := by linarith
  have hγgap : Real.sqrt γ * ((m : ℝ) - L₁) ≤ 1 := by
    have hsmall := (hw γ hγ hγw' p hp hpord).2
    have hh1 : 1 ≤ (blockLength γ : ℝ) := by exact_mod_cast hh
    have hh4 : (blockLength γ : ℝ) ≤ (blockLength γ : ℝ) ^ 4 :=
      le_self_pow₀ hh1 (by norm_num)
    have hps : Real.sqrt γ ≤ Real.sqrt (p * γ) := Real.sqrt_le_sqrt (by nlinarith only [hp, hγ])
    calc
      _ ≤ Real.sqrt γ * (3 * (J : ℝ) * blockLength γ) := by gcongr
      _ = (3 * (J : ℝ)) * ((blockLength γ : ℝ) * Real.sqrt γ) := by ring
      _ ≤ (3 * (J : ℝ)) * ((blockLength γ : ℝ) ^ 4 * Real.sqrt (p * γ)) := by gcongr
      _ ≤ (3 * (J : ℝ)) * (1 / (3 * (J : ℝ))) := by gcongr
      _ = 1 := by field_simp
  have hqE : 2 * q ≤ 3 * γ⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hγ]
    have h : q * γ ≤ 1 := calc
      _ ≤ (A * p) * γ := mul_le_mul_of_nonneg_right hqmax hγ.le
      _ = (p * Real.sqrt γ) * (A * Real.sqrt γ) := by rw [mul_mul_mul_comm, Real.mul_self_sqrt hγ.le]; ring
      _ ≤ 1 * (A * A⁻¹) := mul_le_mul hpg (mul_le_mul_of_nonneg_left hγA (by positivity))
        (by positivity) zero_le_one
      _ = 1 := by rw [one_mul, mul_inv_cancel₀ (by positivity : A ≠ 0)]
    linarith only [h]
  let V := cube z L₁
  let μ := M.P.toMeasure
  let E (ω : ℤ → ShellField d) := homogenizationError z L₁ (1 / 16) (coeffField M.nu L₁ ω) (sigmaBar M L₁)
  have hE0 : ∀ ω, 0 ≤ E ω := fun _ ↦ Real.sqrt_nonneg _
  obtain ⟨hEm, hEb⟩ := herr γ hγ hγe'' M hM hrot z L₁ L₁ (2 * q) (by linarith) hqE
  simp only [sub_self, max_self, Int.cast_zero, neg_zero, zero_div, Real.rpow_zero, min_self,
    coarseShellAverage_same, sub_zero] at hEm hEb
  change AEMeasurable E μ at hEm
  have hEG : (∫⁻ ω, (ENNReal.ofReal (E ω)) ^ (2 * q) ∂μ) ^ (1 / (2 * q)) ≤
      ENNReal.ofReal ((Ce * (2 * Real.sqrt 2)) * Real.sqrt (q * γ)) := by
    refine hEb.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsqrt : Real.sqrt (2 * q * γ) = Real.sqrt 2 * Real.sqrt (q * γ) := by
      rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hγroot : Real.sqrt γ ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show γ ≤ 1 by linarith [hγe', hγe''])
    rw [hsqrt]
    nlinarith only [mul_le_mul_of_nonneg_left (show 1 + Real.sqrt γ ≤ 2 by linarith)
      (by positivity : 0 ≤ Ce * (Real.sqrt 2 * Real.sqrt (q * γ)))]
  obtain ⟨D, hDm, _, hDb, hDforce⟩ := hr γ M hM hrot hγ hγr' p hp hpord q hq hqmax 0 z m L₁ hz hML
  have hDb' : (∫⁻ ω, ENNReal.ofReal (D ω) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (Cr * (3 : ℝ) ^ Cr) := by
    refine hDb.trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left _ hCr.le
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hγgap hCr.le).trans_eq (mul_one _)
  let t (e : Vec d) (ω : ℤ → ShellField d) := matVecMul (freshPairMatrix M 0 z m L₁ ω) e
  let N (e : Vec d) (ω : ℤ → ShellField d) :=
    let u := harmonicCubeFun M 0 m ω e
    ENNReal.ofReal (oscillationScaled L₁ V (twoLevelDifference M m L₁ z ω e)) +
      sizeDelta M L₁ V (fun x ↦ (u x - volumeAverage V u) •
        skewFieldDiv (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L₁ ω y) x)
  have hUnit (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
      (∫⁻ ω, N e ω ^ q ∂μ) ^ (1 / q) ≤ ENNReal.ofReal (4 * C * Real.sqrt (q * γ)) := by
    obtain ⟨hsm, hsb⟩ := hs γ hγ hγs' p hp (hpγ.trans (inv_anti₀ hC₀s (le_max_right ..)))
      M hM hrot n m L₁ c hnc hML hLc hGap z z' hz hz' hzgrid hzgrid' hD hS e q hq hqmax
    change AEStronglyMeasurable (t e) μ at hsm
    have htn : AEStronglyMeasurable (fun ω ↦ Book.Ch02.vecNorm (t e ω)) μ :=
      continuous_vecNorm.comp_aestronglyMeasurable hsm
    let S (ω : ℤ → ShellField d) := ENNReal.ofReal (Ca * Book.Ch02.vecNorm (t e ω))
    let Dt (ω : ℤ → ShellField d) := ENNReal.ofReal (Real.sqrt d * Real.sqrt (q * γ)) * ENNReal.ofReal (D ω)
    let B := ENNReal.ofReal (C * Real.sqrt (q * γ))
    have hSc : (∫⁻ ω, S ω ^ (2 * q) ∂μ) ^ (1 / (2 * q)) ≤ ENNReal.ofReal (Ca * Cs) := by
      simp only [he, mul_one] at hsb
      change eLpNorm (fun ω ↦ Book.Ch02.vecNorm (t e ω)) (ENNReal.ofReal (2 * q)) μ ≤ _ at hsb
      rw [eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top htn, ENNReal.toReal_ofReal (by positivity),
        eLpNorm'_eq_lintegral_enorm] at hsb
      simp only [Real.enorm_of_nonneg (Book.Ch02.vecNorm_nonneg _)] at hsb
      dsimp only [S]
      simp_rw [ENNReal.ofReal_mul hCa.le]
      rw [lintegral_rpow_const_mul_of_pos (by positivity) _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl hsb
    have hDt : (∫⁻ ω, Dt ω ^ q ∂μ) ^ (1 / q) ≤ B := by
      dsimp only [Dt, B]
      rw [lintegral_rpow_const_mul_of_pos hq0 _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul' le_rfl hDb').trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [C, Bd]
      calc
        _ = (Real.sqrt d * (Cr * (3 : ℝ) ^ Cr)) * Real.sqrt (q * γ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.sqrt_nonneg _)
    have hFE := hf γ hγ hγf' p hp (hpγ.trans (inv_anti₀ hC₀f (le_max_left ..))) M hM hrot
      n m (m - L₁).toNat (by omega) (by omega) z hz (by simpa only [hg, sub_sub_cancel] using hzgrid)
      e he q hq hqmax
    simp only [hg, sub_sub_cancel] at hFE
    have h1 : (∫⁻ ω, (ENNReal.ofReal (oscillationScaled L₁ V
      (fun x ↦ harmonicCubeFun M 0 m ω e x - vecDot (t e ω) x))) ^ q ∂μ) ^ (1 / q) ≤ B := by
      refine hFE.trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [B, C]
      exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))) (Real.sqrt_nonneg _)
    have hchild : ∀ᵐ ω ∂μ, ENNReal.ofReal (oscillationScaled L₁ V
      (fun x ↦ harmonicCubeFun M z L₁ ω (t e ω) x - vecDot (t e ω) x)) ≤ S ω * ENNReal.ofReal (E ω) :=
      Filter.Eventually.of_forall fun ω ↦ by
        rw [← ENNReal.ofReal_mul (mul_nonneg hCa.le (Book.Ch02.vecNorm_nonneg _))]
        apply ENNReal.ofReal_le_ofReal
        obtain ⟨u, hu, _⟩ := exists_harmonicCubeFun_weakPair M z L₁ ω (t e ω)
        have hue : (fun x ↦ harmonicCubeFun M z L₁ ω (t e ω) x - vecDot (t e ω) x)
            =ᵐ[volume.restrict V] (fun x ↦ 1 * (u x - vecDot (t e ω) x)) := by
          filter_upwards [hu] with x hx
          simp only [one_mul, hx]
        rw [oscillationScaled_of_ae_const_mul L₁ 1 hue, abs_one, one_mul]
        exact ((ha M ω z L₁ (t e ω) u hu).2).trans
          (mul_le_mul_of_nonneg_left (min_le_right ..) (mul_nonneg hCa.le (Book.Ch02.vecNorm_nonneg _)))
    have hForce : ∀ᵐ ω ∂μ,
        let u := harmonicCubeFun M 0 m ω e
        sizeDelta M L₁ V (fun x ↦ (u x - volumeAverage V u) •
          skewFieldDiv (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L₁ ω y) x) ≤ Dt ω := by
      filter_upwards [hDforce] with ω hdω
      dsimp only [Dt]
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc,
        ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      refine harmonic_parent_forcing_size_le M m L₁ z hS ω e he
        (fun ξ u hu ↦ (ha M ω 0 m ξ u hu).1) ?_
      intro u hu
      have h := hdω u 0 hu
      convert h using 2
      funext x
      exact (add_sub_cancel_left _ _).symm
    have hprod : (∫⁻ ω, S ω ^ (2 * q) ∂μ) ^ (1 / (2 * q)) *
        (∫⁻ ω, (ENNReal.ofReal (E ω)) ^ (2 * q) ∂μ) ^ (1 / (2 * q)) ≤ B := by
      refine (mul_le_mul' hSc hEG).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [C, Bc]
      calc
        _ = (Ca * Cs * Ce * (2 * Real.sqrt 2)) * Real.sqrt (q * γ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (by positivity)).trans
          (le_add_of_nonneg_right (by positivity))) (Real.sqrt_nonneg _)
    have hsize := twoLevel_size_moment_le_of_majorants M m L₁ z hS e hq
      hEm.ennreal_ofReal ((hDm.ennreal_ofReal).const_mul _)
      ((htn.aemeasurable.const_mul Ca).ennreal_ofReal) h1 hchild hprod hForce hDt
    refine hsize.trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    rfl
  change (∫⁻ ω, N ξ ω ^ q ∂μ) ^ (1 / q) ≤ _
  rcases (Book.Ch02.vecNorm_nonneg ξ).eq_or_lt with hzero | hξ
  · have hξ0 : ξ = 0 := by
      have h : ‖(WithLp.toLp 2 ξ : HilbertVec d)‖ = 0 := hzero.symm
      exact (WithLp.toLp_eq_zero (p := 2)).1 (norm_eq_zero.mp h)
    subst ξ
    have hN (ω : ℤ → ShellField d) : N 0 ω = 0 := by
      simpa only [zero_smul, ENNReal.ofReal_zero, zero_mul] using
        twoLevel_size_nonneg_smul M m L₁ z hS ω (0 : Vec d) (c := 0) le_rfl
    simp only [hN, ENNReal.zero_rpow_of_pos hq0, lintegral_zero,
      ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / q), zero_le]
  let e := (Book.Ch02.vecNorm ξ)⁻¹ • ξ
  have he : Book.Ch02.vecNorm e = 1 := by
    rw [show e = (Book.Ch02.vecNorm ξ)⁻¹ • ξ from rfl, vecNorm_smul,
      abs_of_nonneg (inv_nonneg.2 hξ.le), inv_mul_cancel₀ hξ.ne']
  have hN (ω : ℤ → ShellField d) :
      N ξ ω = ENNReal.ofReal (Book.Ch02.vecNorm ξ) * N e ω := by
    have h := twoLevel_size_nonneg_smul M m L₁ z hS ω e hξ.le
    simpa only [e, smul_inv_smul₀ hξ.ne'] using h
  simp_rw [hN]
  rw [lintegral_rpow_const_mul_of_pos hq0 _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (hUnit e he)).trans ?_
  rw [← ENNReal.ofReal_mul hξ.le]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  rfl

end
end AZCondensed.Local.Response
