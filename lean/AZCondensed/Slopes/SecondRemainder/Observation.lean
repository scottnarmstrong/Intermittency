module

public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Slopes.SecondRemainder.RemainderPair
public import AZCondensed.Slopes.SecondRemainder.Geometry
import AZCondensed.Slopes.SecondRemainder.PairAlgebra
import AZCondensed.Slopes.SecondRemainder.Moment
import AZCondensed.Slopes.SecondRemainder.ObservationAlgebra
import AZCondensed.Slopes.SecondRemainder.ObservationBudget
import Mathlib.MeasureTheory.Integral.MeanInequalities
import AZCondensed.Slopes.SecondRemainder.CrudeMaximal
import AZCondensed.Slopes.SecondRemainder.Expectation
import AZCondensed.Maximal.Basic.OrderRange
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Model.Solution.InteriorRepresentative

/-! The second remainder observed on a single cell and on the original fine grid. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Decay
open scoped ENNReal Pointwise

namespace AZCondensed.Slopes

variable {d : ℕ}

private theorem observe_remainder_pair (M : ABKModel d) (n m L c : ℤ)
    (hc : n + 2 ≤ c) (z : Vec d) (a : Fin d → ℤ)
    (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) (obs : Observation d n)
    (p : ℝ) (hp : 0 < p) (ω : ℤ → ShellField d) (ξ : Vec d) :
    let z' : Vec d := (3 : ℝ) ^ (c - 2) • fun j ↦ (a j : ℝ)
    let V := cube z' c
    let r := threeScaleRemainderFun M m L c z z' ω ξ
    let gr := threeScaleRemainderGrad M m L c z z' ω ξ
    let R := maximalAverage M n e' obs p c a ω
    let N := ENNReal.ofReal (oscillationScaled c V r) +
      sizeDelta M c V (secondRemainderForcing M m L c z z' ω ξ)
    cube z L ⊆ cube (0 : Vec d) m → V ⊆ cube z L →
    (∃ (w : H1Function V) (g : VectorL2 V),
      w.toFun =ᵐ[volume.restrict V] r ∧ w.grad =ᵐ[volume.restrict V] gr ∧
      (g : Vec d → Vec d) =ᵐ[volume.restrict V] secondRemainderForcing M m L c z z' ω ξ ∧
      IsDivFormWeakSolutionOn (coeffField M.nu c ω) V w g) →
    N < ⊤ → R < ⊤ →
    (ENNReal.ofReal (latticeAverage z' n (c - 2) fun y ↦
      |observationValue n e' obs y (shrinkingAverageLimit r) gr| ^ p)) ^ (1 / p) ≤ R * N := by
  intro z' V r gr R N hW hV hpair hN hR
  obtain ⟨w, g, hw, hgr, hg, hweak⟩ := hpair
  let F₁ := harmonicCubeFun M 0 m ω ξ
  let F₂ := harmonicCubeFun M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) ξ)
  let F₃ := harmonicCubeFun M z' c ω (matVecMul (twoLevelSigma M m L c z z' ω) ξ)
  let f := shrinkingAverageLimit F₁ - shrinkingAverageLimit F₂ - shrinkingAverageLimit F₃
  obtain ⟨hc₁, hf₁⟩ := harmonicCubeFun_continuousRepresentative M 0 m ω ξ
  obtain ⟨hc₂, hf₂⟩ := harmonicCubeFun_continuousRepresentative M z L ω
    (matVecMul (freshPairMatrix M 0 z m L ω) ξ)
  obtain ⟨hc₃, hf₃⟩ := harmonicCubeFun_continuousRepresentative M z' c ω
    (matVecMul (twoLevelSigma M m L c z z' ω) ξ)
  have hfcont : ContinuousOn f V := ((hc₁.mono (hV.trans hW)).sub (hc₂.mono hV)).sub hc₃
  have hfr : f =ᵐ[volume.restrict V] r := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hV.trans hW) hf₁,
      ae_restrict_of_ae_restrict_of_subset hV hf₂, hf₃] with x hx₁ hx₂ hx₃
    change shrinkingAverageLimit F₁ x - shrinkingAverageLimit F₂ x -
      shrinkingAverageLimit F₃ x = F₁ x - F₂ x - F₃ x
    rw [hx₁, hx₂, hx₃]
  have hsize : normalizedSize M c V w g = N := by
    unfold normalizedSize N
    rw [pair_oscillationScaled_congr c hw, pair_sizeDelta_congr M c hg]
  have hobs : latticeAverage z' n (c - 2) (fun y ↦ |observationValue n e' obs y
      (shrinkingAverageLimit r) gr| ^ p) =
      latticeAverage z' n (c - 2) (fun y ↦ |observationValue n e' obs y f gr| ^ p) := by
    unfold latticeAverage
    refine congrArg (· / _) (finsum_mem_congr rfl fun b hb ↦ ?_)
    let y := z' + (3 : ℝ) ^ n • fun j ↦ (b j : ℝ)
    have hy : y ∈ cube z' (c - 2) := Set.mem_vadd_set.2 ⟨_, hb, rfl⟩
    change |observationValue n e' obs y (shrinkingAverageLimit r) gr| ^ p =
      |observationValue n e' obs y f gr| ^ p
    rw [observationValue_eq_of_representatives hc hy he' obs hfcont hfr Filter.EventuallyEq.rfl]
  rw [hobs, ← hsize]
  exact pair_observation_le_maximal_mul M n c hc a e' he' obs p hp ω w g f gr
    hweak hfcont (hfr.trans hw.symm) hgr.symm (by rwa [hsize]) hR

section
variable (d : ℕ) (cstar : ℝ) (J : ℕ) (hJ : 64 ≤ J)
    (e_local_tl_equations : ∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (y z : Vec d) (j i : ℤ) (_hz : z ∈ cube y (j - 2))
      (_hgap : blockLength γ ≤ j - i) (ω : ℤ → ShellField d)
      (u : H1Function (cube y j)) (g : VectorL2 (cube y j))
      (_hu : IsDivFormWeakSolutionOn (coeffField M.nu j ω) (cube y j) u g)
      (v : H1Function (cube z i))
      (_hv : IsDivFormWeakSolutionOn (coeffField M.nu i ω) (cube z i) v 0),
      let V := cube z i
      let a := fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x
      let f := fun x ↦ g x + (u.toFun x - volumeAverage V u.toFun) • skewFieldDiv a x
      MemVectorL2 V (fun x ↦ g x + matVecMul (a x) (u.grad x)) ∧
      MemVectorL2 V f ∧
      ∀ φ : H10Function V,
        let L := ∫ x in V, vecDot (matVecMul (coeffField M.nu i ω x)
          (u.grad x - v.grad x)) (φ.toH1Function.grad x)
        L = -(∫ x in V, vecDot (g x + matVecMul (a x) (u.grad x))
          (φ.toH1Function.grad x)) ∧
        L = -(∫ x in V, vecDot (f x) (φ.toH1Function.grad x)))
    (l_max_recursion :
      ∃ C > 0, ∀ A : ℝ, 1 ≤ A →
        ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
        IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
        ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
        ∀ (q : ℝ), 1 ≤ q → q ≤ A * p →
        ∀ (y z : Vec d) (j i : ℤ), z ∈ cube y (j - 2) →
        blockLength γ ≤ j - i →
        let W := cube y j
        let V := cube z i
        ∃ D : (ℤ → ShellField d) → ℝ,
          Measurable D ∧ (∀ᵐ ω ∂M.P.toMeasure, 1 ≤ D ω) ∧
          (∫⁻ ω, ENNReal.ofReal (D ω) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i))) ∧
          ∀ᵐ ω ∂M.P.toMeasure, ∀ (u : H1Function W) (g : VectorL2 W),
            IsNormalizedPair M j W (coeffField M.nu j ω) u g →
            let ξ := affineSlope z i u.toFun
            let v := harmonicCubeFun M z i ω ξ
            let g' := fun x ↦ g x + (u.toFun x - volumeAverage V u.toFun) •
              skewFieldDiv (fun y ↦ coeffField M.nu j ω y - coeffField M.nu i ω y) x
            sizeDelta M i V (g' - (g : Vec d → Vec d)) ≤
              ENNReal.ofReal (Real.sqrt (q * γ) * D ω) ∧
            Book.Ch02.vecNorm ξ ≤ D ω ∧
            ENNReal.ofReal (oscillationScaled i V (u.toFun - v)) + sizeDelta M i V g' ≤
              ENNReal.ofReal (((3 : ℝ) ^ (-((j : ℝ) - i) / 4) + Real.sqrt (q * γ)) * D ω))
    (e_local_drift :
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
        ENNReal.ofReal (C * Book.Ch02.vecNorm ξ * Real.sqrt (q * γ)))
    (e_max_base_point :
      let observationAverage := fun (n : ℤ) (e' : Vec d) (obs : Observation d n)
          (p : ℝ) (y : Vec d) (j : ℤ) (u : Vec d → ℝ) (du : Vec d → Vec d) ↦
        latticeAverage y n (j - 2) (fun x ↦ |observationValue n e' obs x u du| ^ p)
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (j : ℤ) (a : Fin d → ℤ),
      let z : Vec d := (3 : ℝ) ^ (j - 2) • fun l ↦ (a l : ℝ)
      let W := cube z j
      ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
        Measurable D ∧
        (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ))
          ∂M.P.toMeasure.completion) ≤ 2 ∧
        ∀ᵐ ω ∂M.P.toMeasure.completion,
          1 ≤ D ω ∧
          ∀ (n : ℤ), n + 2 ≤ j →
          ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
          ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
          let B := ⨆ (u : H1Function W) (g : VectorL2 W)
              (_ : IsNormalizedPair M j W (coeffField M.nu j ω) u g),
              ⨆ x : {x // x ∈ cellIndex d n (j - 2)},
                (ENNReal.ofReal (observationAverage n e' obs p
                  (z + (3 : ℝ) ^ n • fun l ↦ (x.1 l : ℝ)) (n + 2)
                  (shrinkingAverageLimit u) u.grad)) ^ (1 / p)
          maximalAverage M n e' obs p j a ω ≤ B ∧
            B ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - n))) *
              ENNReal.ofReal (D ω))
    (e_max_spatial :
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
              (S (g k)) ^ (1 / p)))
    (p_second_remainder_spatial_premise : ∀ {S : ℤ → ℝ≥0∞} {n g₀ h : ℤ} {J k : ℕ}
      (_hh : 1 ≤ h) (_hg₀ : n + 2 ≤ g₀) (_hg₁ : g₀ ≤ n + h + 1)
      (_hJ : 64 ≤ J) (_hk : 3 * J ≤ k)
      (_history : maximalHistory S n g₀ h (k - 1))
      {c : ℤ} (_hc : c ∈ (threeScaleLadder n g₀ h J k).drop 2),
      ∃ b₀ : ℤ, ∃ b : ℕ, n + 2 ≤ b₀ ∧ b₀ ≤ n + h + 1 ∧ c = ladderScale b₀ h b ∧
        maximalHistory S n b₀ h b)

include hJ e_local_tl_equations l_max_recursion e_local_drift e_max_base_point
  e_max_spatial p_second_remainder_spatial_premise

/-- The Hölder estimate supplies a measurable majorant simultaneously for
each direction, for the single cell and for the original observation. -/
theorem secondRemainder_observation_majorants_of_inputs :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (k : ℕ), 3 * J ≤ k →
    ∀ (n g₀ m L c : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    (∃ i : ℕ, (threeScaleLadder n g₀ (blockLength γ) J k)[i]? = some m ∧
      (threeScaleLadder n g₀ (blockLength γ) J k)[i + 1]? = some L ∧
      (threeScaleLadder n g₀ (blockLength γ) J k)[i + 2]? = some c) →
    ∀ a b : Fin d → ℤ,
    let z : Vec d := (3 : ℝ) ^ (L - 2) • fun i ↦ (a i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (b i : ℝ)
    z ∈ cube 0 (m - 2) → z' - z ∈ cube 0 (L - 2) →
    cube z L ⊆ cube (0 : Vec d) m → cube z' c ⊆ cube z L →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
    let μ := M.P.toMeasure.completion
    let T := fun (n : ℤ) (obs : Observation d n) (ξ : Vec d) (ω : ℤ → ShellField d) ↦
      ENNReal.ofReal (latticeAverage z' n (c - 2) fun y ↦
        |observationValue n e' obs y
          (shrinkingAverageLimit (threeScaleRemainderFun M m L c z z' ω ξ))
          (threeScaleRemainderGrad M m L c z z' ω ξ)| ^ p)
    (∃ Z₀ : Vec d → (ℤ → ShellField d) → ℝ≥0∞,
      ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        AEMeasurable (Z₀ ξ) μ ∧ T (c - 2) none ξ ≤ᵐ[μ] Z₀ ξ ∧
        (∫⁻ ω, Z₀ ξ ω ∂μ) ^ (1 / p) ≤ ENNReal.ofReal (C * p * γ)) ∧
    ∀ obs : Observation d n,
      let S := fun j ↦ observationMoment M n e' obs p j 0
      maximalHistory S n g₀ (blockLength γ) (k - 1) →
      ∃ Z : Vec d → (ℤ → ShellField d) → ℝ≥0∞,
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          AEMeasurable (Z ξ) μ ∧ T n obs ξ ≤ᵐ[μ] Z ξ ∧
          (∫⁻ ω, Z ξ ω ∂μ) ^ (1 / p) ≤ ENNReal.ofReal (C * p * γ) * S c ^ (1 / p) := by
  obtain ⟨C₀, hC₀, Cm, γm, hCm, hγm, hγm₀, hmoment⟩ :=
    secondRemainder_budget_majorant_of_inputs d cstar J hJ e_local_tl_equations l_max_recursion e_local_drift
  obtain ⟨Cb, γb, hCb, hγb, hγb₄, hbase⟩ := singleCell_maximal_moment_of_inputs d cstar e_max_base_point
  obtain ⟨Cs, γs, hCs, hγs, hγs₄, hmax⟩ := e_max_spatial
  let γ₀ := min γm (min γb γs)
  have hγ₀m : γ₀ ≤ γm := min_le_left _ _
  have hγ₀b : γ₀ ≤ γb := (min_le_right _ _).trans (min_le_left _ _)
  have hγ₀s : γ₀ ≤ γs := (min_le_right _ _).trans (min_le_right _ _)
  let C := max Cb Cs * Cm
  have hC : 0 < C := mul_pos (hCb.trans_le (le_max_left _ _)) hCm
  refine ⟨C₀, hC₀, C, γ₀, hC, lt_min hγm (lt_min hγb hγs), hγ₀m.trans hγm₀, ?_⟩
  intro γ hγ hsmall p hp hp₀ M hM hR k hk n g₀ m L c hg₀ hg₁ htriple
    a b z z' hz hz' hW hV e' he' μ T
  have hγ₄ := hsmall.trans (hγ₀b.trans hγb₄)
  have hE := hsmall.trans hγ₀s
  have hq : 0 < 2 * p := by linarith only [hp]
  have hp' : 0 < p := by linarith only [hp]
  have hh : 0 < blockLength γ := Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
  have hpmax : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) := by
    have hh' : 0 < γ * (blockLength γ : ℝ) := mul_pos hγ (Int.cast_pos.2 hh)
    have hC₀' : 1 ≤ C₀ := by linarith only [(le_max_left _ _).trans hC₀]
    have hs : (p * Real.sqrt (γ * (blockLength γ : ℝ))) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hh'.le, ← mul_assoc, one_pow]
      exact hp₀.trans (inv_le_one_of_one_le₀ hC₀')
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hh'.le, ← Real.sqrt_eq_rpow, ← one_div]
    exact (le_div_iff₀ (Real.sqrt_pos.2 hh')).2
      ((sq_le_sq₀ (by positivity) zero_le_one).1 hs)
  obtain ⟨hpg, hsq⟩ := Maximal.order_range_bounds hγ hγ₄ hp hpmax
  have ⟨i, hm, hL, hc⟩ := htriple
  have hthird := hc
  have hn := (threeScaleLadder_third_mem n g₀ (blockLength γ) J k i hh hg₁ hJ hc).1
  have hdrop : c ∈ (threeScaleLadder n g₀ (blockLength γ) J k).drop 2 :=
    List.mem_of_getElem? (by simpa only [List.getElem?_drop, Nat.add_comm] using hc)
  rw [threeScaleLadder_eq_slopeScales hh hg₀ hg₁ hJ hk] at hm hL hc
  have hi : i + 2 < (k - 1) / J + 2 := by
    by_contra h
    simp only [List.getElem?_ofFn, dite_eq_right h, reduceCtorEq] at hc
  have h1i : i + 1 < (k - 1) / J + 2 := by omega
  have h0i : i < (k - 1) / J + 2 := by omega
  simp only [List.getElem?_ofFn, dite_eq_left hi, dite_eq_left h1i, dite_eq_left h0i,
    Option.some.injEq] at hm hL hc
  have hscales := slopeScale_triple_gaps hγ hγ₄ n g₀ hg₀ hg₁ J k hJ hk i hi
  dsimp only at hscales
  rw [hm, hL, hc] at hscales
  obtain ⟨hmL, hLc, _⟩ := hscales
  have hJ' : (1 : ℤ) ≤ J := by omega
  have hgap : blockLength γ ≤ L - c :=
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ' hh.le :
      blockLength γ ≤ (J : ℤ) * blockLength γ).trans hLc
  have hz'mem : z' ∈ cube z (L - 2) := by
    simpa only [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_neg_add, neg_zero, zero_add] using hz'
  have hz'lattice : ∃ a : Fin d → ℤ, z' = (3 : ℝ) ^ (c - 2) • fun j ↦ (a j : ℝ) := by
    have hz' : z' ∈ Set.range (fun b : Fin d → ℤ ↦ triadicLatticePoint (L - 2) a +
        triadicLatticePoint (c - 2) b) := ⟨b, rfl⟩
    rw [Prelim.range_latticePoint_add_eq (by omega : c - 2 ≤ L - 2) a] at hz'
    obtain ⟨b', hb'⟩ := hz'
    exact ⟨b', hb'.symm⟩
  obtain ⟨a', ha'⟩ := hz'lattice
  obtain ⟨Y, hY⟩ := hmoment γ hγ (hsmall.trans hγ₀m) p hp hp₀ M hM hR k hk n g₀ m L c
    hg₀ hg₁ htriple a b hz hz' hW hV
  have H (n : ℤ) (hn : n + 2 ≤ c) (obs : Observation d n) {B : ℝ≥0∞} (hB : B < ⊤)
      (hRm : AEMeasurable (maximalAverage M n e' obs p c a') μ)
      (hRmoment : (∫⁻ ω, (maximalAverage M n e' obs p c a' ω) ^ (2 * p) ∂μ) ^
        (1 / (2 * p)) ≤ B) :
      ∃ Z : Vec d → (ℤ → ShellField d) → ℝ≥0∞, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        AEMeasurable (Z ξ) μ ∧ T n obs ξ ≤ᵐ[μ] Z ξ ∧
        (∫⁻ ω, Z ξ ω ∂μ) ^ (1 / p) ≤ B * ENNReal.ofReal (Cm * p * γ) := by
    let R := maximalAverage M n e' obs p c a'
    have hRfin : (∫⁻ ω, R ω ^ (2 * p) ∂μ) < ⊤ :=
      (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hq)).1 (hRmoment.trans_lt hB)
    let Z (ξ : Vec d) (ω : ℤ → ShellField d) := (R ω * Y ξ ω) ^ p
    refine ⟨Z, ?_⟩
    intro ξ hξ
    obtain ⟨hYm, hNY, hYmoment⟩ := hY ξ hξ
    have hYm' : AEMeasurable (Y ξ) μ := hYm.nullMeasurable.measurable'.aemeasurable
    have hYmoment' : (∫⁻ ω, Y ξ ω ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤ ENNReal.ofReal (Cm * p * γ) := by
      exact (congrArg (· ^ (1 / (2 * p))) (remainder_lintegral_completion_eq M.P.toMeasure
        (fun ω ↦ Y ξ ω ^ (2 * p)))).trans_le hYmoment
    have hYfin : (∫⁻ ω, Y ξ ω ^ (2 * p) ∂μ) < ⊤ :=
      (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hq)).1 (hYmoment'.trans_lt ENNReal.ofReal_lt_top)
    have hRae := (ae_lt_top' (hRm.pow_const (2 * p)) hRfin.ne).mono
      (fun _ hw ↦ (ENNReal.rpow_lt_top_iff_of_pos hq).1 hw)
    have hYae := (ae_lt_top' (hYm'.pow_const (2 * p)) hYfin.ne).mono
      (fun _ hw ↦ (ENNReal.rpow_lt_top_iff_of_pos hq).1 hw)
    have hNY' : ∀ᵐ ω ∂μ,
        ENNReal.ofReal (oscillationScaled c (cube z' c)
          (threeScaleRemainderFun M m L c z z' ω ξ)) +
          sizeDelta M c (cube z' c) (secondRemainderForcing M m L c z z' ω ξ) ≤ Y ξ ω := hNY
    refine ⟨(hRm.mul hYm').pow_const _, ?_, ?_⟩
    · filter_upwards [hRae, hYae, hNY'] with ω hRω hYω hNYω
      have hpair := exists_secondRemainder_pair_of_inputs e_local_tl_equations M γ cstar hM hR
        m L c hmL hgap z z' hz hz'mem hW hV ω ξ
      have hor := observe_remainder_pair M n m L c hn z a' e' he' obs p hp' ω ξ
      dsimp only at hor
      rw [← ha'] at hor
      have hT := (hor hW hV hpair (hNYω.trans_lt hYω) hRω).trans (mul_le_mul_right hNYω _)
      have hTp := ENNReal.rpow_le_rpow hT hp'.le
      simpa only [one_div, ENNReal.rpow_inv_rpow hp'.ne', Z, T, R] using hTp
    · have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
        (hRm.pow_const p) (hYm'.pow_const p)
      change (∫⁻ ω, R ω ^ p * Y ξ ω ^ p ∂μ) ≤
        (∫⁻ ω, (R ω ^ p) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫⁻ ω, (Y ξ ω ^ p) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) at hCS
      simp only [← ENNReal.rpow_mul, mul_comm p 2] at hCS
      have he : (1 / 2 : ℝ) * (1 / p) = 1 / (2 * p) := by ring
      have h := ENNReal.rpow_le_rpow hCS (one_div_nonneg.2 hp'.le)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, he] at h
      simpa only [Z, ENNReal.mul_rpow_of_nonneg _ _ hp'.le] using h.trans (mul_le_mul' hRmoment hYmoment')
  have hmaxP := hmax γ hγ hE p hp (by simpa only [neg_div] using hpmax)
    (by simpa only [neg_div] using hpg) hsq M hM hR
  constructor
  · have hmR := (hmaxP (c - 2) e' he' none c (by omega) (by omega) 0).1 c a' (by omega)
    have hbase' := hbase γ hγ (hsmall.trans hγ₀b) M hM hR c a' p hp hpmax e' he'
    obtain ⟨Z₀, hZ₀⟩ := H (c - 2) (by omega) none ENNReal.ofReal_lt_top hmR hbase'
    refine ⟨Z₀, fun ξ hξ ↦ ?_⟩
    obtain ⟨hm, hle, hZ⟩ := hZ₀ ξ hξ
    refine ⟨hm, hle, hZ.trans ?_⟩
    rw [← ENNReal.ofReal_mul hCb.le]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [C]
    nlinarith only [mul_le_mul_of_nonneg_right (le_max_left Cb Cs)
      (show 0 ≤ Cm * p * γ by positivity)]
  · intro obs S hist
    obtain ⟨b₀, j, hb₀, hb₁, hj, hjhist⟩ := p_second_remainder_spatial_premise
      (by omega) hg₀ hg₁ hJ hk hist hdrop
    have hmaxP' := hmaxP n e' he' obs b₀ hb₀ hb₁ j
    have hmR := hmaxP'.1 c a' hn
    have hweighted := ((hmaxP'.2.2 hjhist) a' (fun _ ↦ 1) aemeasurable_const
      (ae_of_all _ fun _ ↦ zero_le_one)).2
    rw [← hj] at hweighted
    have hμ : M.P.toMeasure.completion Set.univ = 1 := by
      change M.P.toMeasure Set.univ = 1
      exact measure_univ
    simp only [ENNReal.ofReal_one, ENNReal.one_rpow, lintegral_const, hμ, mul_one, one_mul] at hweighted
    have hSfin := (threeScaleLadder_moment_pos_finite hh hg₁ hJ hthird hist).2.2
    have hB : ENNReal.ofReal Cs * S c ^ (1 / p) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hp')).2 hSfin)
    obtain ⟨Z, hZ⟩ := H n hn obs hB hmR hweighted
    refine ⟨Z, fun ξ hξ ↦ ?_⟩
    obtain ⟨hm, hle, hZξ⟩ := hZ ξ hξ
    refine ⟨hm, hle, hZξ.trans ?_⟩
    rw [mul_right_comm, ← ENNReal.ofReal_mul (zero_le_one.trans hCs)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    dsimp only [C]
    nlinarith only [mul_le_mul_of_nonneg_right (le_max_right Cb Cs)
      (show 0 ≤ Cm * p * γ by positivity)]

/-- Equation (8.13). The observation root moment is bounded at the single cell and gains the factor
Sₚ(c)^(1/p) at the original scale under history. -/
theorem secondRemainder_observation_moment_of_inputs :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (k : ℕ), 3 * J ≤ k →
    ∀ (n g₀ m L c : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    (∃ i : ℕ, (threeScaleLadder n g₀ (blockLength γ) J k)[i]? = some m ∧
      (threeScaleLadder n g₀ (blockLength γ) J k)[i + 1]? = some L ∧
      (threeScaleLadder n g₀ (blockLength γ) J k)[i + 2]? = some c) →
    ∀ a b : Fin d → ℤ,
    let z : Vec d := (3 : ℝ) ^ (L - 2) • fun i ↦ (a i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (b i : ℝ)
    z ∈ cube 0 (m - 2) → z' - z ∈ cube 0 (L - 2) →
    cube z L ⊆ cube (0 : Vec d) m → cube z' c ⊆ cube z L →
    ∀ (ξ e' : Vec d), Book.Ch02.vecNorm ξ = 1 → Book.Ch02.vecNorm e' = 1 →
    let T := fun (n : ℤ) (obs : Observation d n) (ω : ℤ → ShellField d) ↦
      ENNReal.ofReal (latticeAverage z' n (c - 2) fun y ↦
        |observationValue n e' obs y
          (shrinkingAverageLimit (threeScaleRemainderFun M m L c z z' ω ξ))
          (threeScaleRemainderGrad M m L c z z' ω ξ)| ^ p)
    (∫⁻ ω, T (c - 2) none ω ∂M.P.toMeasure) ^ (1 / p) ≤ ENNReal.ofReal (C * p * γ) ∧
      ∀ obs : Observation d n,
      let S := fun j ↦ observationMoment M n e' obs p j 0
      maximalHistory S n g₀ (blockLength γ) (k - 1) →
      (∫⁻ ω, T n obs ω ∂M.P.toMeasure) ^ (1 / p) ≤
        ENNReal.ofReal (C * p * γ) * S c ^ (1 / p) := by
  obtain ⟨C₀, hC₀, C, γ₀, hC, hγ₀, hγ₀', h⟩ :=
    secondRemainder_observation_majorants_of_inputs d cstar J hJ e_local_tl_equations
      l_max_recursion e_local_drift e_max_base_point e_max_spatial p_second_remainder_spatial_premise
  refine ⟨C₀, hC₀, C, γ₀, hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hsmall p hp hp₀ M hM hR k hk n g₀ m L c hg₀ hg₁ htriple
    a b z z' hz hz' hW hV ξ e' hξ he' T
  have h' := h γ hγ hsmall p hp hp₀ M hM hR k hk n g₀ m L c hg₀ hg₁
    htriple a b hz hz' hW hV e' he'
  have hp' : 0 ≤ 1 / p := by positivity
  have hupper {f g : (ℤ → ShellField d) → ℝ≥0∞}
      (hle : f ≤ᵐ[M.P.toMeasure.completion] g) :
      (∫⁻ ω, f ω ∂M.P.toMeasure) ^ (1 / p) ≤
        (∫⁻ ω, g ω ∂M.P.toMeasure.completion) ^ (1 / p) := by
    rw [← remainder_lintegral_completion_eq M.P.toMeasure f]
    exact ENNReal.rpow_le_rpow (lintegral_mono_ae hle) hp'
  constructor
  · obtain ⟨Z, hZ⟩ := h'.1
    exact (hupper (hZ ξ hξ).2.1).trans (hZ ξ hξ).2.2
  · intro obs S hist
    obtain ⟨Z, hZ⟩ := h'.2 obs hist
    exact (hupper (hZ ξ hξ).2.1).trans (hZ ξ hξ).2.2

end

end AZCondensed.Slopes
