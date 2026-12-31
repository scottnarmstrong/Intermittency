module

public import AZCondensed.Slopes.BandRowA.Trace
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.freshPairMatrix
public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Slopes.BandRowB.MatrixReadout
import AZCondensed.Slopes.BandRowB.Stationarity
import AZCondensed.Slopes.BandRowB.Endpoint
import AZCondensed.Slopes.BandRowB.Interior
import AZCondensed.Slopes.BandRowB.MatrixComparison
import AZCondensed.Misc2.LadderArithmetic
import AZCondensed.Model.Law.Invariance
import AZCondensed.Prelim.Grid.Partition

/-! Transfer from the coarse matrix fluctuation to the fine matrix. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal BigOperators Matrix.Norms.L2Operator Pointwise

namespace AZCondensed.Slopes

noncomputable section

private theorem lintegral_centered_norm_le_of_comparison {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → E}
    (hX : Integrable X μ) (hY : Integrable Y μ) :
    (∫⁻ ω, ENNReal.ofReal ‖X ω - ∫ ω', X ω' ∂μ‖ ∂μ) ≤
      2 * (∫⁻ ω, ENNReal.ofReal ‖X ω - Y ω‖ ∂μ) +
        ∫⁻ ω, ENNReal.ofReal ‖Y ω - ∫ ω', Y ω' ∂μ‖ ∂μ := by
  let D := fun ω ↦ X ω - Y ω
  let Z := fun ω ↦ Y ω - ∫ ω', Y ω' ∂μ
  let V := fun ω ↦ X ω - ∫ ω', X ω' ∂μ
  let c := ∫ ω, D ω ∂μ
  have hD : Integrable D μ := hX.sub hY
  have hZ : Integrable Z μ := hY.sub (integrable_const _)
  have hV : Integrable V μ := hX.sub (integrable_const _)
  have hv (ω : Ω) : V ω = D ω + Z ω - c := by
    dsimp only [V, D, Z, c]
    rw [integral_sub hX hY]
    abel
  have hnorm : (∫ ω, ‖V ω‖ ∂μ) ≤ 2 * (∫ ω, ‖D ω‖ ∂μ) + ∫ ω, ‖Z ω‖ ∂μ := by
    calc
      _ ≤ ∫ ω, (‖D ω‖ + ‖Z ω‖) + ‖c‖ ∂μ := integral_mono hV.norm
        ((hD.norm.add hZ.norm).add (integrable_const _)) fun ω ↦ by
          rw [hv]
          exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ = (∫ ω, ‖D ω‖ ∂μ) + (∫ ω, ‖Z ω‖ ∂μ) + ‖c‖ := by
        have hDZ : Integrable (fun ω ↦ ‖D ω‖ + ‖Z ω‖) μ := hD.norm.add hZ.norm
        rw [integral_add hDZ (g := fun _ ↦ ‖c‖) (integrable_const _)]
        have he : (∫ ω, ‖D ω‖ + ‖Z ω‖ ∂μ) = (∫ ω, ‖D ω‖ ∂μ) + ∫ ω, ‖Z ω‖ ∂μ :=
          integral_add hD.norm hZ.norm
        rw [he]
        simp
      _ ≤ _ := by linarith only [norm_integral_le_integral_norm (μ := μ) D]
  change (∫⁻ ω, ENNReal.ofReal ‖V ω‖ ∂μ) ≤
    2 * (∫⁻ ω, ENNReal.ofReal ‖D ω‖ ∂μ) + ∫⁻ ω, ENNReal.ofReal ‖Z ω‖ ∂μ
  rw [← ofReal_integral_eq_lintegral_ofReal hV.norm (ae_of_all _ fun _ ↦ norm_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hD.norm (ae_of_all _ fun _ ↦ norm_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hZ.norm (ae_of_all _ fun _ ↦ norm_nonneg _),
    ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ norm_nonneg _))
      (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hnorm

private theorem band_fluctuation_prefactors {p h γ : ℝ}
    (hp : 2 ≤ p) (hh : 1 ≤ h) :
    p ^ (3 / 2 : ℝ) * (p + h) * Real.sqrt γ ≤ 2 * (p ^ (5 / 2 : ℝ) * h * Real.sqrt γ) ∧
    p * Real.sqrt γ ≤ p ^ (5 / 2 : ℝ) * h * Real.sqrt γ ∧
    Real.sqrt γ ≤ p ^ (5 / 2 : ℝ) * h * Real.sqrt γ := by
  have hp₁ : 1 ≤ p := by linarith
  have hp₀ : 0 ≤ p := by linarith
  let t := p ^ (5 / 2 : ℝ)
  have ht : p ≤ t := calc
    _ = p ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num)
  have ht' : p ≤ t * h := ht.trans (le_mul_of_one_le_right (by positivity) hh)
  have hps : p ^ (3 / 2 : ℝ) * p = t := by
    rw [← Real.rpow_one p] at ⊢
    rw [Real.rpow_one]
    rw [show t = p ^ (3 / 2 + 1 : ℝ) by norm_num [t], Real.rpow_add (by linarith : 0 < p),
      Real.rpow_one]
  refine ⟨?_, mul_le_mul_of_nonneg_right ht' (Real.sqrt_nonneg _),
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hp₁.trans ht') (Real.sqrt_nonneg γ))⟩
  have hs : p + h ≤ 2 * (p * h) := by
    have h₁ := le_mul_of_one_le_right hp₀ hh
    have h₂ := le_mul_of_one_le_left (show 0 ≤ h by linarith) hp₁
    linarith only [h₁, h₂]
  calc
    _ ≤ p ^ (3 / 2 : ℝ) * (2 * (p * h)) * Real.sqrt γ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hp₀ _)) (Real.sqrt_nonneg _)
    _ = _ := by
      change _ = 2 * (t * h * Real.sqrt γ)
      rw [← hps]
      ring

local instance combinedMatrixContinuousENorm {d : ℕ} : ContinuousENorm (Mat d) :=
  SeminormedAddGroup.toContinuousENorm

/-- Proposition 8.4 (fluctuation combine). The fine matrix has small centered first moment in both
the clipped and interior comparison-scale cases. -/
theorem fine_cell_matrix_fluctuation_of_inputs (d J : ℕ) (hd : 2 ≤ d) (hJ : 64 ≤ J) (cstar : ℝ)
    (l_obs :
      let completedShellRestrictionSigma (M : ABKModel d) (L : ℤ) (U : Set (Vec d)) :=
        (⨆ k ≤ L, ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x)
          inferInstance) ⊔ MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      let observationNeighborhood (y : Vec d) (n : ℤ) :=
        {x : Vec d | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
      ∃ C : ℝ, 0 < C ∧
      (∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (n m : ℤ) (z y e' : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2)),
      Measurable (observationVector M n e' none z m y) ∧
      @Measurable _ _ (completedShellRestrictionSigma M m (cube z m)) _
        (observationVector M n e' none z m y) ∧
      (Book.Ch02.vecNorm e' = 1 →
        observationNeighborhood y n ⊆ cube z (m - 1) ∧
        ∀ r : ℝ, ∀ hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1),
        let f := fun t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0} ↦
          observationVector M n e' (some ⟨(r, t.2.1), hr.1, hr.2, t.2.2⟩) z m y t.1
        Measurable f ∧ @Measurable _ _ ((completedShellRestrictionSigma M m (cube z m)).prod inferInstance) _ f)) ∧
      (∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (n m : ℤ) (z : Fin d → ℤ) (e e' : Vec d) (_hm : n + 2 ≤ m)
      (_he : Book.Ch02.vecNorm e = 1) (_he' : e' ≠ 0) (p : ℝ) (_hp : 1 ≤ p),
      observationMoment M n e' none p m z =
        ENNReal.ofReal (Book.Ch02.vecNorm e' ^ p) * structureFunction M n e e' p m) ∧
      (∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ u : H1Function (cube z m), ContinuousOn u.toFun (cube z m) →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max |vecDot e' (volumeAverageVec (cube y n) u.grad)| (|u (yυ + r • e') - u yυ| / r) ≤
        C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K))) ∧
      (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ (u : Ω → H1Function (cube z m)),
      (∀ ω, ContinuousOn (u ω).toFun (cube z m)) →
      Measurable (fun t : Ω × {x : Vec d // x ∈ cube z m} ↦ u t.1 t.2.1) →
      ∀ q : ℝ, 1 ≤ q →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max (eLpNorm (fun ω ↦ vecDot e' (volumeAverageVec (cube y n) (u ω).grad)) (ENNReal.ofReal q) μ)
        (eLpNorm (fun ω ↦ u ω (yυ + r • e') - u ω yυ) (ENNReal.ofReal q) μ / ENNReal.ofReal r) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (-n)) *
          ⨆ x ∈ K, eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ))
    (e_max_elementary_means :
      ∀ (M : ABKModel d) (γ cstar : ℝ),
      IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n j : ℤ), n + 2 ≤ j → ∀ p : ℝ, 2 ≤ p →
      p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), vecNorm e' = 1 → ∀ (obs : Observation d n)
      (z : Fin d → ℤ) (ω : ℤ → ShellField d) (ξ : Vec d),
      let y : Vec d := (3 : ℝ) ^ (j - 2) • fun l ↦ (z l : ℝ)
      let T := fun ζ : Vec d ↦ latticeAverage y n (j - 2)
        (fun x ↦ |observationValue n e' obs x (shrinkingAverageLimit (harmonicCubeFun M y j ω ζ))
          (harmonicCubeGrad M y j ω ζ)| ^ p)
      let η := fun x ↦ observationVector M n e' obs y j x ω
      T ξ ^ (1 / p) =
        (latticeAverage y n (j - 2) (fun x ↦ |vecDot (η x) ξ| ^ p)) ^ (1 / p) ∧
      T ξ ^ (1 / p) ≤ vecNorm ξ *
        (latticeAverage y n (j - 2) (fun x ↦ vecNorm (η x) ^ p)) ^ (1 / p) ∧
      (latticeAverage y n (j - 2) (fun x ↦ vecNorm (η x) ^ p)) ^ (1 / p) *
        vecNorm ξ ≤ vecNorm ξ * ∑ l : Fin d, T (Pi.single l 1) ^ (1 / p))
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
    (e_obs_direct :
      ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
        0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n : ℤ) (g : ℕ), (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
        ∀ a ∈ cellIndex d n (n + 2 + (g : ℤ) - 2),
        ∀ (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
        let y : Vec d := (3 : ℝ) ^ n • fun i ↦ (a i : ℝ)
        let m := n + 2 + (g : ℤ)
        let η := observationVector M n e' obs 0 m y
        AEMeasurable η M.P.toMeasure ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
          (∫⁻ ω, (ENNReal.ofReal
            (vecNorm (η ω - matVecMul (matTranspose (freshPairMatrix M 0 y m (n + 2) ω)) e'))) ^ q
            ∂M.P.toMeasure) ^ (1 / q) ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)))
    (e_obs_moment : ∀ (d : ℕ) (γ cstar : ℝ) (M : ABKModel d)
    (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
    (n m : ℤ) (_hm : n + 2 ≤ m) (p : ℝ) (_hp : 2 ≤ p)
    (_hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
    (e' : Vec d) (_he' : Book.Ch02.vecNorm e' = 1)
    (obs : Observation d n)
    (z : Fin d → ℤ),
    observationMoment M n e' obs p m z = observationMoment M n e' obs p m 0 ∧
    (∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
      observationMoment M n e' none p m z = structureFunction M n e e' p m))
    (observation_comparison : ∀ (C₁ : ℝ), 1 ≤ C₁ →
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
        let L' := ladderScale g₀ h k - ((J : ℤ) + 1) * h
        let j := max (n + 2) (L' - h * ⌈C₁ * (1 + p / (h : ℝ))⌉)
        ∀ a ∈ cellIndex d (j - 2) (L' - 2), ∀ ξ : Vec d, vecNorm ξ = 1 →
        let z : Vec d := (3 : ℝ) ^ (j - 2) • fun i ↦ (a i : ℝ)
        let F (ω : ℤ → ShellField d) := latticeAverage z n (j - 2) (fun y ↦
          |vecDot (observationVector M n e' obs 0 L' y ω - observationVector M n e' obs z j y ω) ξ| ^ p)
        AEMeasurable F M.P.toMeasure ∧
        (∫⁻ ω, ENNReal.ofReal (F ω) ∂M.P.toMeasure) ^ (1 / p) ≤
          ENNReal.ofReal (C * (p + (h : ℝ)) * Real.sqrt (p * γ)) * S L' ^ (1 / p)) :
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
      let L' := ladderScale g₀ h k - ((J : ℤ) + 1) * h
      ∀ a : Fin d → ℤ,
      let z : Vec d := (3 : ℝ) ^ (L' - 2) • fun i ↦ (a i : ℝ)
      let H := observationMatrix M n e' obs p z L'
      (∫⁻ ω, ENNReal.ofReal ‖H ω - ∫ ω', H ω' ∂M.P.toMeasure‖ ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C * p ^ (5 / 2 : ℝ) * (h : ℝ) * Real.sqrt γ) * S L' := by
  obtain ⟨C₁, C₀ᵢ, δᵢ, hC₁, hC₀ᵢ, hδᵢ, _, hinter⟩ :=
    interior_cell_matrix_fluctuation_of_inputs d J hd hJ cstar l_obs e_max_elementary_means e_max_spatial
  obtain ⟨C₀ₘ, Cₘ, δₘ, hC₀ₘ, hCₘ, hδₘ, _, hcomp⟩ :=
    cell_matrix_comparison_of_inputs d J hd hJ C₁ cstar hC₁ l_obs e_obs_moment (observation_comparison C₁ hC₁)
  obtain ⟨C₀ᵦ, Cᵦ, δᵦ, hC₀ᵦ, hCᵦ, hδᵦ, _, hbase⟩ :=
    base_cell_matrix_fluctuation_of_inputs d J cstar e_obs_direct
  obtain ⟨δⱼ, hδⱼ, hgap⟩ := Maximal.exists_fluctuation_scale_gap C₁ hC₁
  obtain ⟨_, _, hobs, _⟩ := l_obs
  let C₀ := max C₀ᵢ (max C₀ₘ C₀ᵦ)
  let δ := min C₀⁻¹ (min δᵢ (min δₘ (min δᵦ δⱼ)))
  have hC₀₂ : 256 ≤ C₀ᵢ := (le_max_left _ _).trans hC₀ᵢ
  have hC₀ : 256 ≤ C₀ := hC₀₂.trans (le_max_left _ _)
  refine ⟨C₀, 4 * Cₘ + 4 * Cᵦ + 1, δ, hC₀ᵢ.trans (le_max_left _ _), by positivity,
    lt_min (inv_pos.mpr (by linarith)) (lt_min hδᵢ (lt_min hδₘ (lt_min hδᵦ hδⱼ))), min_le_left _ _, ?_⟩
  intro γ hγ hγmax p hp hrange M hM hR n e' he' obs g₀ hg₀ hg₁ k hk h S hist L' a z H
  have hγC₀ := hγmax.trans (min_le_left _ _)
  have hγrest := hγmax.trans (min_le_right _ _)
  have hγᵢ := hγrest.trans (min_le_left _ _)
  have hγrest' := hγrest.trans (min_le_right _ _)
  have hγₘ := hγrest'.trans (min_le_left _ _)
  have hγᵦ := (hγrest'.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hγⱼ := (hγrest'.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hγlt : γ < 1 := hγC₀.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  have hi₀ : 0 < C₀ᵢ := by linarith
  have hm₀ : 0 < C₀ₘ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hC₀ₘ)
  have hb₀ : 0 < C₀ᵦ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hC₀ᵦ)
  have hh : 0 < h := Int.ceil_pos.2
    (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγlt).ne))
  let j := max (n + 2) (L' - h * ⌈C₁ * (1 + p / (h : ℝ))⌉)
  have hg := hgap γ p C₀ n g₀ J k (hC₀ᵢ.trans (le_max_left _ _)) hJ hk hγ hγⱼ hγC₀
    hp hrange hg₀ hg₁
  have hj : n + 2 ≤ j := le_max_left _ _
  have hLj : h ≤ L' - j := hg.2.1
  have hL : n + 2 ≤ L' := by omega
  let b := k - 1 - J
  have hb : (b : ℤ) = (k : ℤ) - 1 - (J : ℤ) := by
    dsimp only [b]
    rw [Nat.cast_sub (by omega : J ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hLb : L' = ladderScale g₀ h b := by
    dsimp only [L', ladderScale]
    rw [hb]
    ring
  have hS : 1 ≤ 4 * S L' := by
    rw [hLb]
    calc
      _ = (2 : ℝ≥0∞) * (1 / 2) :=
        (by rw [mul_comm]; exact (ENNReal.div_mul_cancel (by norm_num) (by simp)).symm)
      _ ≤ 2 * (2 * S (ladderScale g₀ h b)) := mul_le_mul' le_rfl
        (hist.1.trans ((le_max_left _ _).trans (hist.2 b b le_rfl (Nat.sub_le ..)).1))
      _ = _ := by rw [← mul_assoc]; norm_num
  have hSfin : S L' < ⊤ := by
    rw [hLb]
    exact ENNReal.lt_top_of_mul_ne_top_right (hist.2 b b le_rfl (Nat.sub_le ..)).2.ne (by norm_num)
  have hSj : S j < ⊤ := by
    rcases hg.1 with hbase | ⟨a, ha, hja⟩
    · rw [show j = n + 2 from hbase]
      exact ((le_max_left _ _).trans (hist.2 b b le_rfl (Nat.sub_le ..)).1).trans_lt
        (hist.2 b b le_rfl (Nat.sub_le ..)).2
    · rw [show j = ladderScale g₀ h a from hja]
      exact ENNReal.lt_top_of_mul_ne_top_right (hist.2 a a le_rfl
        (ha.trans (Nat.sub_le ..))).2.ne (by norm_num)
  let μ := M.P.toMeasure
  let Hₘ (x : Vec d) (m : ℤ) := observationMatrix M n e' obs p x m
  have hzero (m : ℤ) : (3 : ℝ) ^ (m - 2) • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
    simp only [Pi.zero_apply, Int.cast_zero]
    exact smul_zero _
  have hmeas (m : ℤ) (hm : n + 2 ≤ m) : Measurable (Hₘ 0 m) := by
    apply measurable_observationMatrix_of_readouts M n m hm p hp e' 0 obs inferInstance
    intro b
    let y : Vec d := (3 : ℝ) ^ n • fun i ↦ (b.val i : ℝ)
    have hy : y ∈ cube 0 (m - 2) := by rw [cube, zero_vadd]; exact b.property
    have ho := hobs M γ cstar hM n m 0 y e' hm ⟨0, (hzero m).symm⟩ ⟨b.val, rfl⟩ hy
    simpa only [zero_add] using And.intro ho.1 (fun r hr ↦ ((ho.2.2 he').2 r hr).1)
  have hI₀ (m : ℤ) (hm : n + 2 ≤ m) (hmom : S m < ⊤) : Integrable (Hₘ 0 m) μ := by
    have hI := integrable_observationMatrix_of_moment_lt_top M n m hm p hp e' obs 0 hmom
    dsimp only at hI
    rw [hzero] at hI
    exact hI (hmeas m hm).aemeasurable
  have hmp (x : Vec d) : MeasurePreserving (ShellField.translateSequence x) μ μ :=
    (shellLaw_invariant M hR x 1 (Matrix.orthogonalGroup (Fin d) ℝ).one_mem).1
  have hshift (x : Vec d) (m : ℤ) (hm : n + 2 ≤ m) :
      Hₘ x m = Hₘ 0 m ∘ ShellField.translateSequence x := by
    funext ω
    simp only [Hₘ, Function.comp_apply, observationMatrix_eq_latticeAverage]
    exact observation_matrix_cube_translate M hR n m hm x e' he' obs p ω
  let α := cellIndex d (j - 2) (L' - 2)
  have hα : α.Finite := Set.finite_of_ncard_ne_zero (by
    change (cellIndex d (j - 2) (L' - 2)).ncard ≠ 0
    rw [Prelim.ncard_cellIndex (by omega : j - 2 ≤ L' - 2)]; positivity)
  let := hα.fintype
  let x (a : α) : Vec d := (3 : ℝ) ^ (j - 2) • fun i ↦ (a.val i : ℝ)
  let X := Hₘ 0 L'
  let Y (ω : ℤ → ShellField d) : Mat d := fun l i ↦ latticeAverage 0 (j - 2) (L' - 2)
    (fun z ↦ Hₘ z j ω l i)
  let A (ω : ℤ → ShellField d) : Mat d := fun l i ↦ latticeAverage 0 (j - 2) (L' - 2)
    (fun z ↦ (Hₘ z j ω - ∫ ω', Hₘ z j ω' ∂μ) l i)
  have hX : Integrable X μ := hI₀ L' hL hSfin
  have hIz (a : α) : Integrable (Hₘ (x a) j) μ :=
    (hshift _ _ hj) ▸ (hmp _).integrable_comp_of_integrable (hI₀ j hj hSj)
  have hYeq : Y = (fun ω ↦ (Fintype.card α : ℝ)⁻¹ • ∑ a : α, Hₘ (x a) j ω) := by
    funext ω
    ext l i
    simp only [Y, latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, div_eq_inv_mul, Set.fintypeCard_eq_ncard,
      α, x, zero_add]
  have hA (ω) : A ω = Y ω - ∫ ω', Y ω' ∂μ := by
    rw [congrFun hYeq ω, hYeq, integral_smul, integral_finsetSum _ (fun a _ ↦ hIz a)]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    ext l i
    simp only [A, latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, div_eq_inv_mul, Set.fintypeCard_eq_ncard,
      α, x, zero_add]
  have hY : Integrable Y μ := by
    rw [hYeq]
    have hs : Integrable (fun ω ↦ ∑ a : α, Hₘ (x a) j ω) μ :=
      integrable_finsetSum _ fun a _ ↦ hIz a
    exact hs.smul ((Fintype.card α : ℝ)⁻¹)
  have htrans : (∫⁻ ω, ENNReal.ofReal ‖H ω - ∫ ω', H ω' ∂μ‖ ∂μ) =
      ∫⁻ ω, ENNReal.ofReal ‖X ω - ∫ ω', X ω' ∂μ‖ ∂μ := by
    have hmap (z : Vec d) : (∫ ω, X (ShellField.translateSequence z ω) ∂μ) = ∫ ω, X ω ∂μ := by
      have hh : AEStronglyMeasurable X (μ.map (ShellField.translateSequence z)) := by
        rw [(hmp z).map_eq]
        exact hX.aestronglyMeasurable
      calc
        _ = ∫ ω, X ω ∂μ.map (ShellField.translateSequence z) :=
          (integral_map (hmp z).measurable.aemeasurable hh).symm
        _ = _ := by rw [(hmp z).map_eq]
    change (∫⁻ ω, ENNReal.ofReal ‖Hₘ z L' ω - ∫ ω', Hₘ z L' ω' ∂μ‖ ∂μ) = _
    simp_rw [hshift z L' hL, Function.comp_apply]
    change (∫⁻ ω, ENNReal.ofReal ‖X (ShellField.translateSequence z ω) -
      ∫ ω', X (ShellField.translateSequence z ω') ∂μ‖ ∂μ) = _
    rw [hmap]
    have hm : Measurable (fun ω ↦ ENNReal.ofReal ‖X ω - ∫ ω', X ω' ∂μ‖) :=
      ((hmeas L' hL).sub measurable_const).norm.ennreal_ofReal
    exact (hmp z).lintegral_comp hm
  let t := p ^ (5 / 2 : ℝ) * (h : ℝ) * Real.sqrt γ
  have hf := band_fluctuation_prefactors (γ := γ) hp (show 1 ≤ (h : ℝ) by exact_mod_cast (show 1 ≤ h by omega))
  have hpₘ := hrange.trans (inv_anti₀ hm₀ ((le_max_left _ _).trans (le_max_right _ _)))
  have hcmp := hcomp γ hγ hγₘ p hp hpₘ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist
  have hcmp' : (∫⁻ ω, ENNReal.ofReal ‖X ω - Y ω‖ ∂μ) ≤ ENNReal.ofReal (2 * Cₘ * t) * S L' := by
    have hcm : (∫⁻ ω, ENNReal.ofReal ‖X ω - Y ω‖ ∂μ) ≤
        ENNReal.ofReal (Cₘ * p ^ (3 / 2 : ℝ) * (p + (h : ℝ)) * Real.sqrt γ) * S L' := by
      simpa only [X, Y, Hₘ, observationMatrix_eq_latticeAverage] using hcmp
    refine hcm.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    calc
      _ = Cₘ * (p ^ (3 / 2 : ℝ) * (p + (h : ℝ)) * Real.sqrt γ) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hf.1 hCₘ.le).trans_eq (by dsimp only [t]; ring)
  have hlow : (∫⁻ ω, ENNReal.ofReal ‖A ω‖ ∂μ) ≤ ENNReal.ofReal ((4 * Cᵦ + 1) * t) * S L' := by
    rcases eq_or_lt_of_le hj with hj | hj
    · have hpᵦ := hrange.trans (inv_anti₀ hb₀
        ((le_max_right _ _).trans (le_max_right _ _)))
      have hz := hbase γ hγ hγᵦ p hp hpᵦ M hM hR n e' he' obs L' hL
      dsimp only at hz
      have hbnd : (∫⁻ ω, ENNReal.ofReal ‖A ω‖ ∂μ) ≤ ENNReal.ofReal (Cᵦ * p * Real.sqrt γ) := by
        have hlow := ENNReal.ofReal_le_ofReal (hz.2.1.trans hz.2.2)
        rw [ofReal_integral_eq_lintegral_ofReal hz.1 (ae_of_all _ fun _ ↦ norm_nonneg _)] at hlow
        simpa only [A, Hₘ, ← hj, observationMatrix_eq_latticeAverage, show n + 2 - 2 = n by omega]
          using hlow
      refine hbnd.trans ?_
      calc
        _ ≤ ENNReal.ofReal (Cᵦ * t) * (4 * S L') := by
          conv_lhs => rw [← mul_one (ENNReal.ofReal _)]
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hS
          dsimp only [t]
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hf.2.1 hCᵦ.le
        _ = ENNReal.ofReal ((4 * Cᵦ) * t) * S L' := by
          rw [← mul_assoc, ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
        _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (by dsimp only [t]; gcongr; linarith)) le_rfl
    · have hpᵢ := hrange.trans (inv_anti₀ hi₀ (le_max_left _ _))
      have hi := hinter γ hγ hγᵢ p hp hpᵢ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist hj
      refine (show (∫⁻ ω, ENNReal.ofReal ‖A ω‖ ∂μ) ≤ _ by
        simpa only [A, Hₘ, observationMatrix_eq_latticeAverage] using hi).trans ?_
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hf.2.2.trans ?_)) le_rfl
      exact le_mul_of_one_le_left (by positivity) (by linarith)
  rw [htrans]
  calc
    _ ≤ 2 * (∫⁻ ω, ENNReal.ofReal ‖X ω - Y ω‖ ∂μ) + (∫⁻ ω, ENNReal.ofReal ‖A ω‖ ∂μ) := by
      simp only [hA]
      exact lintegral_centered_norm_le_of_comparison μ hX hY
    _ ≤ 2 * (ENNReal.ofReal (2 * Cₘ * t) * S L') + ENNReal.ofReal ((4 * Cᵦ + 1) * t) * S L' :=
      add_le_add (mul_le_mul' le_rfl hcmp') hlow
    _ = _ := by
      rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      dsimp only [t]
      ring

end

end AZCondensed.Slopes
