module

public import AZCondensed.Slopes.BandRowA2.ComparisonMean
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.threeScaleLadder
public import AZCondensed.Frozen.Defs.observationTilt
public import AZCondensed.Frozen.Defs.twoLevelSigmaLin
public import AZCondensed.Frozen.Defs.defectObservation
import AZCondensed.Slopes.BandRowA2.SlopeMeanAlgebra
import AZCondensed.Slopes.BandRowA2.SlopeStatistics
import AZCondensed.Slopes.BandRowA2.FreshAverage
import AZCondensed.Slopes.BandRowB.Stationarity
import AZCondensed.Slopes.Conditional.Density
import AZCondensed.Model.Obs.CellTransport
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.Grid.Partition
public import AZCondensed.Slopes.BandRowA.Assembly
import AZCondensed.TwoLevel.StartupB.Measurable
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! The quantitative mean slope estimate and the gap of the scalar biases. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem band_row_unit_basis (i : Fin d) : vecNorm (Pi.single i (1 : ℝ)) = 1 := by
  change ‖PiLp.single 2 (β := fun _ : Fin d ↦ ℝ) i 1‖ = 1
  rw [PiLp.norm_single, norm_one]

omit [NeZero d] in
private theorem band_row_center_mem (z : Vec d) (m : ℤ) : z ∈ cube z m := by
  rw [Prelim.mem_cube_iff_coord]
  intro i
  rw [sub_self, abs_zero]
  positivity

omit [NeZero d] in
private theorem band_row_basis_dot (i : Fin d) (v : Vec d) : vecDot (Pi.single i 1) v = v i := by
  change Pi.single i (1 : ℝ) ⬝ᵥ v = v i
  rw [single_dotProduct, one_mul]

omit [NeZero d] in
private theorem centered_observation_moment_translate (M : ABKModel d) (hR : IsRotationInvariant M)
    (c : ℤ) (i : Fin d) (z : Vec d) (C : ℝ≥0∞)
    (h : eLpNorm (fun ω ↦ vecNorm (observationVector M (c - 2)
      (Pi.single i 1) none 0 c 0 ω - Pi.single i 1)) 2 M.P.toMeasure ≤ C) :
    AEMeasurable (observationVector M (c - 2) (Pi.single i 1) none z c z) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ vecNorm (observationVector M (c - 2)
      (Pi.single i 1) none z c z ω - Pi.single i 1)) 2 M.P.toMeasure ≤ C := by
  let e : Vec d := Pi.single i 1
  have he := band_row_unit_basis i
  have hObs (x : Vec d) := TwoLevel.measurable_startup_observation_of_inner M (c - 2) c x x e none
    (by omega) (band_row_center_mem x (c - 2)) he
  refine ⟨(hObs z).aemeasurable, ?_⟩
  let F (ω : ℤ → ShellField d) := vecNorm (observationVector M (c - 2) e none 0 c 0 ω - e)
  have heq (ω : ℤ → ShellField d) :
      vecNorm (observationVector M (c - 2) e none z c z ω - e) =
        F (ShellField.translateSequence z ω) := by
    have H := observationVector_cube_translate M hR (c - 2) c (by omega) z 0 e he
      (band_row_center_mem 0 (c - 2)) none ω
    rw [zero_add] at H
    exact congrArg (fun v ↦ vecNorm (v - e)) H
  have hmp : MeasurePreserving (ShellField.translateSequence z) M.P.toMeasure M.P.toMeasure :=
    (shellLaw_invariant M hR z (1 : Mat d) (one_mem _)).1
  have hm : AEStronglyMeasurable F M.P.toMeasure :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable.comp
      ((hObs 0).sub_const e)).aestronglyMeasurable
  have H := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞)) hm hmp
  have heq' : (fun ω ↦ vecNorm (observationVector M (c - 2) e none z c z ω - e)) =
      F ∘ ShellField.translateSequence z := funext heq
  rw [heq']
  exact H.trans_le h

section

variable
    (e_g_fresh_T_shells : ∀ (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ) (ω : ℤ → ShellField d),
      (freshTensor M z m g ω =ᵐ[volume.restrict (cube z m)]
      (fun x ↦ (sigmaBar M (m - g))⁻¹ •
        ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensor z m (ω k) x)) ∧
    Continuous (freshTensorAt M z m g ω) ∧
    (∀ᵐ x ∂volume.restrict (cube z m),
      ∀ hx : x ∈ cube z m, freshTensorAt M z m g ω ⟨x, hx⟩ = freshTensor M z m g ω x) ∧
    (∀ x : cube z m, freshTensorAt M z m g ω x =
      (sigmaBar M (m - g))⁻¹ •
        ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensorAt z m (ω k) x))
    (l_app_shell :
      let zpow_smul_mem_cube (z : Vec d) (m k : ℤ) (x : cube z m) :
          (3 : ℝ) ^ (-k) • x.1 ∈ cube ((3 : ℝ) ^ (-k) • z) (m - k) := by
        rw [Prelim.mem_cube_iff_coord]
        intro i
        have h := Prelim.mem_cube_iff_coord.1 x.2 i
        have hpos : 0 < (3 : ℝ) ^ (-k) := by positivity
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hpos]
        rw [show m - k = -k + m by omega, zpow_add₀ (by norm_num)]
        linarith only [mul_lt_mul_of_pos_left h hpos]
      ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m k : ℤ), k ≤ m →
    (∀ j : ShellField d,
      Continuous (oneShellTensorAt z m j) ∧
      (∀ᵐ x ∂volume.restrict (cube z m),
        ∀ hx : x ∈ cube z m, oneShellTensorAt z m j ⟨x, hx⟩ = oneShellTensor z m j x)) ∧
    (∀ x : cube z m,
      Measurable (fun j : ShellField d ↦ oneShellTensorAt z m j x) ∧
      Integrable (fun ω ↦ oneShellTensorAt z m (ω k) x) M.P.toMeasure ∧
      (∫ ω, oneShellTensorAt z m (ω k) x ∂M.P.toMeasure) = 0) ∧
    (∀ (ω : ℤ → ShellField d) (e : Vec d) (ψ : ZeroTraceSobolev (cube z m)),
      (∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
        (matVecMul (oneShellTensor z m (ω k) x) e)) =
      -(∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
        (matVecMul (ω k x) e))) ∧
    Measure.map (fun ω : ℤ → ShellField d ↦ fun x : cube z m ↦
        (3 : ℝ) ^ (-γ * k) • oneShellTensorAt z m (ω k) x) M.P.toMeasure =
      Measure.map (fun ω : ℤ → ShellField d ↦ fun x : cube z m ↦
        oneShellTensorAt ((3 : ℝ) ^ (-k) • z) (m - k) (ω 0)
          ⟨(3 : ℝ) ^ (-k) • x.1, zpow_smul_mem_cube z m k x⟩) M.P.toMeasure ∧
    (∀ x : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      ∀ q : ℝ, 1 ≤ q →
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (oneShellTensorAt z m (ω k) x))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k))) ∧
    (∀ x y : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (y.1 - a)) →
      ∀ q : ℝ, 1 ≤ q →
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm
        (oneShellTensorAt z m (ω k) x - oneShellTensorAt z m (ω k) y))
        (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k) * (3 : ℝ) ^ (-k) *
          Book.Ch02.vecNorm (x.1 - y.1))) ∧
    (∀ x : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      ∀ (N : ℤ) (hQ : cube z m ⊆ cube (0 : Vec d) N) (q : ℝ), 1 ≤ q →
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm
        (oneShellTensorAt 0 N (ω k) ⟨x.1, hQ x.2⟩ - oneShellTensorAt z m (ω k) x))
        (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k) *
          (3 : ℝ) ^ (-(d : ℝ) * ((m : ℝ) - k) / 2))))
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
    (e_mean_scalar : ∀ (J : ℕ), 64 ≤ J → ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
      ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∃ b : ℤ → ℝ, ∀ j : ℤ,
      |b j| ≤ C * Real.sqrt γ ∧
      ∀ ξ : Vec d,
        Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ)) M.P.toMeasure ∧
        (∫ ω, volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) =
          (1 + b j) • ξ)
    (e_obs_direct : ∀ (J : ℕ), 64 ≤ J → ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
      ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      let m : ℤ := n + 2 + g
      ∀ k ∈ cellIndex d n (m - 2),
        let y : Vec d := (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)
        let D := fun ω ↦ observationVector M n e' obs 0 m y ω -
          matVecMul (matTranspose (1 + volumeAverageMat (cube y n) (freshTensor M 0 m g ω))) e'
        AEMeasurable D M.P.toMeasure ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
          (∫⁻ ω, (ENNReal.ofReal (Book.Ch02.vecNorm (D ω))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ)))
    (p_second_remainder : ∀ (J : ℕ), 64 ≤ J → ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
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
    (∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
      AEMeasurable (fun ω ↦ volumeAverageVec (cube z' (c - 2))
        (threeScaleRemainderGrad M m L c z z' ω e)) M.P.toMeasure ∧
      (∫⁻ ω, ENNReal.ofReal |vecDot e' (volumeAverageVec (cube z' (c - 2))
          (threeScaleRemainderGrad M m L c z z' ω e))| ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C * p * γ)) ∧
    (∀ yi ∈ cellIndex d n (c - 2), AEMeasurable (defectObservation M n e' obs m L c z z'
      (z' + (3 : ℝ) ^ n • fun i ↦ (yi i : ℝ))) M.P.toMeasure) ∧
    (maximalHistory S n g₀ (blockLength γ) (k - 1) →
      (∫⁻ ω, ENNReal.ofReal (latticeAverage z' n (c - 2) (fun y ↦
        Book.Ch02.vecNorm (defectObservation M n e' obs m L c z z' y ω) ^ p))
        ∂M.P.toMeasure) ≤ ENNReal.ofReal ((C * p * γ) ^ p) * S c))
    (p_conditional_slopes : ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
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
      C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt p) ≤ C * Real.sqrt (γ / blockLength γ)))

include e_g_fresh_T_shells l_app_shell l_obs e_mean_scalar e_obs_direct
  p_second_remainder p_conditional_slopes in
/-- Equation (8.36). The mean slope matrix differs from the scalar bias by at most (Cpγ).
Proposition 8.4 (bias gap) bounds the same scalar bias gap by (C√(γ/h)). -/
theorem mean_slope_average_and_bias_gap_of_inputs :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∃ b : ℤ → ℝ,
      (∀ j : ℤ, ∀ ξ : Vec d,
        Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ)) M.P.toMeasure ∧
        (∫ ω, volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) = (1 + b j) • ξ) ∧
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let h := blockLength γ
    let S := fun j ↦ observationMoment M n e' obs p j 0
    maximalHistory S n g₀ h (k - 1) →
    let m := ladderScale g₀ h k
    let L := m - h
    let c := m - ((J : ℤ) + 1) * h
    let V : Mat d := fun i j ↦ latticeAverage 0 (L - 2) (m - 2) (fun z ↦ latticeAverage z (c - 2)
      (L - 2) (fun z' ↦ (∫ ω, twoLevelSigma M m L c z z' ω ∂M.P.toMeasure) i j))
    (∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b' ∈ cellIndex d (c - 2) (L - 2),
      let z := triadicLatticePoint (L - 2) a
      let z' := z + triadicLatticePoint (c - 2) b'
      Integrable (twoLevelSigma M m L c z z') M.P.toMeasure) ∧
    matrixOperatorNorm (V - (b m - b L) • (1 : Mat d)) ≤ C * p * γ ∧
      |b m - b L| ≤ C * Real.sqrt (γ / h) := by
  obtain ⟨J₀, hJ₀, Hs⟩ := p_conditional_slopes
  refine ⟨J₀, hJ₀, ?_⟩
  intro J hJ cstar hcstar
  have hJ' := hJ₀.trans hJ
  obtain ⟨Cs₀, hs₀, Cs, γs, hCs, hγs, _, HS⟩ := Hs J hJ cstar hcstar
  obtain ⟨Cr₀, hr₀, Cr, γr, hCr, hγr, _, HR⟩ := p_second_remainder J hJ' cstar hcstar
  obtain ⟨Co₀, ho₀, Co, γo, hCo, hγo, _, HO⟩ := e_obs_direct J hJ' cstar hcstar
  obtain ⟨γm, hγm, hγm₄, HM⟩ := comparison_gradient_mean_identities_of_inputs J cstar hcstar
    e_g_fresh_T_shells l_app_shell l_obs (e_mean_scalar J hJ' cstar hcstar)
  let C₀ := max Cs₀ (max Cr₀ Co₀)
  have hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀ := hs₀.trans (le_max_left _ _)
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 256)
    ((le_max_left _ _).trans hC₀)
  let γ₀ := min (min γm γs) (min (min γr γo) C₀⁻¹)
  have hγ₀ : 0 < γ₀ := lt_min (lt_min hγm hγs) (lt_min (lt_min hγr hγo) (inv_pos.mpr hC₀pos))
  let K := Co * Cs + Cr
  let C := (d : ℝ) ^ 2 * K + (K + Cs) + 1
  have hK : 0 ≤ K := add_nonneg (mul_nonneg (zero_le_one.trans hCo) (zero_le_one.trans hCs))
    (zero_le_one.trans hCr)
  have hC : 1 ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C₀, hC₀, C, γ₀, hC, hγ₀, (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro γ hγ hγle M hM hR
  have hγm' : γ ≤ γm := hγle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγs' : γ ≤ γs := hγle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγr' : γ ≤ γr := hγle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hγo' : γ ≤ γo := hγle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨b, hb, Hm⟩ := HM γ hγ hγm' M hM hR
  refine ⟨b, hb, ?_⟩
  intro p hp hlocal n e' he' obs g₀ hg₀ hg₁ k hk h S hhist m L c V
  have hh : 0 < h := Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith only [hγm', hγm₄])).ne))
  have hhR : 0 < (h : ℝ) := Int.cast_pos.2 hh
  have hs : p ^ 2 * γ * h ≤ Cs₀⁻¹ := hlocal.trans
    (inv_anti₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 256) ((le_max_left _ _).trans hs₀)) (le_max_left _ _))
  have hr : p ^ 2 * γ * h ≤ Cr₀⁻¹ := hlocal.trans (inv_anti₀
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 256) ((le_max_left _ _).trans hr₀))
    ((le_max_left _ _).trans (le_max_right _ _)))
  have ho : p ^ 2 * γ * h ≤ Co₀⁻¹ := hlocal.trans (inv_anti₀
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 256) ((le_max_left _ _).trans ho₀))
    ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨htop, hmid, hfine⟩ := band_row_top_triple n g₀ h J k hJ' hk hh.le hg₀
  have htriple : ∃ t : ℕ,
      (threeScaleLadder n g₀ h J k)[t]? = some m ∧
      (threeScaleLadder n g₀ h J k)[t + 1]? = some L ∧
      (threeScaleLadder n g₀ h J k)[t + 2]? = some c := ⟨0, htop, hmid, hfine⟩
  have hCL : c ≤ L := by
    dsimp only [c, L]
    linarith only [mul_nonneg (show (0 : ℤ) ≤ J by positivity) hh.le]
  have hLM : L ≤ m := sub_le_self _ hh.le
  let δ := b m - b L
  let P := M.P.toMeasure
  have hEta (i : Fin d) (z' : Vec d) :
      AEMeasurable (observationVector M (c - 2) (Pi.single i 1) none z' c z') P ∧
      eLpNorm (fun ω ↦ vecNorm (observationVector M (c - 2) (Pi.single i 1) none z' c z' ω -
        Pi.single i 1)) 2 P ≤ ENNReal.ofReal (Co * Real.sqrt (2 * γ)) := by
    let ei : Vec d := Pi.single i 1
    have hzero : (0 : Fin d → ℤ) ∈ cellIndex d (c - 2) (c - 2 + 2 + (0 : ℕ) - 2) := by
      change ((3 : ℝ) ^ (c - 2) • fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) ∈
        openCubeSet (originCube d (c - 2 + 2 + (0 : ℕ) - 2))
      simp only [Pi.zero_apply, Int.cast_zero, ← Pi.zero_def, smul_zero, sub_add_cancel, Nat.cast_zero, add_zero]
      have H := band_row_center_mem (0 : Vec d) (c - 2)
      change (0 : Vec d) ∈ (0 : Vec d) +ᵥ openCubeSet (originCube d (c - 2)) at H
      rwa [zero_vadd] at H
    have h := HO γ hγ hγo' p hp ho M hM hR (c - 2) ei (band_row_unit_basis i)
      none 0 (by positivity) 0 hzero
    have hsub : cube (0 : Vec d) (c - 2) ⊆ cube 0 c :=
      (Prelim.cube_subset_cube_iff (by omega) _ _).2 (by
        simp only [sub_self, norm_zero, mul_zero, sub_nonneg]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega))
    have hF0 (ω : ℤ → ShellField d) :
        volumeAverageMat (cube (0 : Vec d) (c - 2)) (freshTensor M 0 c 0 ω) = 0 := by
      rw [freshTensor_volumeAverage_eq_sum M 0 c 0 ω hsub (e_g_fresh_T_shells M 0 c 0 ω).1]
      simp only [Nat.cast_zero, sub_zero, Finset.Ioc_self, Finset.sum_empty, smul_zero]
    have hOne : matVecMul (1 : Mat d) ei = ei := Matrix.one_mulVec ei
    dsimp only at h
    simp only [Pi.zero_apply, Int.cast_zero, ← Pi.zero_def, smul_zero, sub_add_cancel,
      Nat.cast_zero, add_zero, hF0, matTranspose, Matrix.transpose_one, hOne] at h
    let X (ω : ℤ → ShellField d) :=
      vecNorm (observationVector M (c - 2) ei none 0 c 0 ω - ei)
    have hXm : AEStronglyMeasurable X P :=
      ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable.comp_aemeasurable h.1).aestronglyMeasurable
    have hX₂ : eLpNorm X 2 P ≤ ENNReal.ofReal (Co * Real.sqrt (2 * γ)) := by
      rw [band_row_eLpNorm_norm_two_eq hXm (fun _ ↦ vecNorm_nonneg _)]
      exact h.2 2 (by norm_num) (by linarith only [hp])
    exact centered_observation_moment_translate M hR c i z' _ hX₂
  have hcells (a : Fin d → ℤ) (ha : a ∈ cellIndex d (L - 2) (m - 2))
      (bb : Fin d → ℤ) (hbb : bb ∈ cellIndex d (c - 2) (L - 2)) :
      let z := triadicLatticePoint (L - 2) a
      let z' := z + triadicLatticePoint (c - 2) bb
      let Sigma := twoLevelSigma M m L c z z'
      AEMeasurable Sigma P ∧
        eLpNorm (fun ω ↦ matrixOperatorNorm (Sigma ω)) 2 P ≤ ENNReal.ofReal (Cs * Real.sqrt (2 * γ)) ∧
      ∀ i j : Fin d,
        let eta := observationVector M (c - 2) (Pi.single i 1) none z' c z'
        let R := fun ω ↦ volumeAverage (cube z' (c - 2))
          (fun x ↦ threeScaleRemainderGrad M m L c z z' ω (Pi.single j 1) x i)
        AEMeasurable eta P ∧
          eLpNorm (fun ω ↦ vecNorm (eta ω - Pi.single i 1)) 2 P ≤ ENNReal.ofReal (Co * Real.sqrt (2 * γ)) ∧
          Integrable R P ∧ (∫ ω, |R ω| ∂P) ≤ Cr * p * γ ∧
          |∫ ω, Sigma ω i j ∂P| ≤ Cs * Real.sqrt (γ / h) := by
    intro z z' Sigma
    obtain ⟨⟨Sr, hSr, heq, _⟩, hSigma, hZ, H⟩ :=
      HS γ hγ hγs' p hp hs M hM hR n e' he' obs g₀ hg₀ hg₁ k hk m L c htriple a ha bb hbb
    obtain ⟨hweight, hDweight, hDb⟩ := H hhist
    let Z := observationTilt M n e' obs p z' c
    let Lin := twoLevelSigmaLin M m L c z z'
    have hZpos (ω : ℤ → ShellField d) : 0 ≤ Z ω := observationTilt_nonneg M n e' obs p z' c ω
    have hnorm := ShellField.continuous_matrixOperatorNorm (d := d)
    have hSigmaM : AEStronglyMeasurable (fun ω ↦ matrixOperatorNorm (Sigma ω)) P :=
      (hnorm.measurable.comp_aemeasurable hSigma).aestronglyMeasurable
    refine ⟨hSigma, (band_row_eLpNorm_two_le_weighted hSigmaM (fun _ ↦ matrixOperatorNorm_nonneg _) hZpos).trans
      (hweight 2 (by norm_num) (by linarith)), ?_⟩
    have hLin : AEMeasurable Lin P := by
      apply aemeasurable_pi_iff.2
      intro i
      apply aemeasurable_pi_iff.2
      intro j
      have ht (r : ℤ) (hr : r ∈ Finset.Ioc c m) : Measurable (fun ω : ℤ → ShellField d ↦ Sr r (ω r) i j) :=
        (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          ((hSr r hr).1.comp (ShellField.measurable_shellCoordinate r)))
      refine ((Finset.measurable_sum _ ht).aemeasurable).congr ?_
      filter_upwards [heq] with ω hω
      change Lin ω = _ at hω
      simpa only [Matrix.sum_apply] using (congrFun (congrFun hω i) j).symm
    have hD : AEMeasurable (fun ω ↦ Sigma ω - Lin ω) P := by
      refine aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦ ?_
      change AEMeasurable (fun ω ↦ Sigma ω i j - Lin ω i j) P
      exact ((measurable_pi_apply j).comp_aemeasurable
        ((measurable_pi_apply i).comp_aemeasurable hSigma)).sub
        ((measurable_pi_apply j).comp_aemeasurable ((measurable_pi_apply i).comp_aemeasurable hLin))
    have hDm := (hnorm.measurable.comp_aemeasurable hD).aestronglyMeasurable
    have hD₂ : eLpNorm (fun ω ↦ matrixOperatorNorm (Sigma ω - Lin ω)) 2 P ≤
        ENNReal.ofReal (Cs * Real.sqrt (γ / h)) :=
      (band_row_eLpNorm_two_le_weighted hDm (fun _ ↦ matrixOperatorNorm_nonneg _) hZpos).trans
        (hDweight.trans (ENNReal.ofReal_le_ofReal hDb))
    intro i j eta R
    obtain ⟨heta, heta₂⟩ := hEta i z'
    have hRem := (HR γ hγ hγr' p hp hr M hM hR n (Pi.single i 1) (band_row_unit_basis i) none
      g₀ hg₀ hg₁ k hk m L c htriple a ha bb hbb).1 (Pi.single j 1) (band_row_unit_basis j)
    have hdot (v : Vec d) : vecDot (Pi.single i 1) v = v i := band_row_basis_dot i v
    have hRen : (∫⁻ ω, ENNReal.ofReal |R ω| ∂P) ≤ ENNReal.ofReal (Cr * p * γ) := by
      have H := hRem.2
      simp only [hdot, volumeAverageVec] at H
      exact H
    have hRi : Integrable R P := by
      refine ⟨((measurable_pi_apply i).comp_aemeasurable hRem.1).aestronglyMeasurable,
        hasFiniteIntegral_iff_enorm.2 ?_⟩
      simpa only [Real.enorm_eq_ofReal_abs] using hRen.trans_lt ENNReal.ofReal_lt_top
    have hRe : (∫ ω, |R ω| ∂P) ≤ Cr * p * γ := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
      rw [ofReal_integral_eq_lintegral_ofReal hRi.abs (.of_forall fun _ ↦ abs_nonneg _)]
      exact hRen
    refine ⟨heta, heta₂, hRi, hRe, ?_⟩
    exact band_row_abs_integral_matrix_entry_le (by positivity)
      (band_row_integral_entry_eq_zero_of_ae_sum (μ := P) (Finset.Ioc c m)
        (fun r (ω : ℤ → ShellField d) ↦ Sr r (ω r)) Lin (fun r hr ↦ (hSr r hr).2) heq)
      hD hD₂ i j
  have hI (a : Fin d → ℤ) (ha : a ∈ cellIndex d (L - 2) (m - 2))
      (bb : Fin d → ℤ) (hbb : bb ∈ cellIndex d (c - 2) (L - 2)) :
      let z := triadicLatticePoint (L - 2) a
      let z' := z + triadicLatticePoint (c - 2) bb
      Integrable (twoLevelSigma M m L c z z') P := by
    intro z z'
    let Sigma := twoLevelSigma M m L c z z'
    obtain ⟨hm, h₂, _⟩ := hcells a ha bb hbb
    have hX : MemLp (fun ω ↦ matrixOperatorNorm (Sigma ω)) 2 P := h₂.trans_lt ENNReal.ofReal_lt_top
    refine Integrable.of_eval fun i ↦ Integrable.of_eval fun j ↦ ?_
    have hij := (measurable_pi_apply j).comp_aemeasurable ((measurable_pi_apply i).comp_aemeasurable hm)
    exact (hX.integrable (by norm_num)).mono' hij.aestronglyMeasurable
      (.of_forall fun ω ↦ abs_entry_le_matrixOperatorNorm (Sigma ω) i j)
  have heq : V = fun i j ↦ latticeAverage 0 (L - 2) (m - 2) (fun z ↦ latticeAverage z (c - 2)
      (L - 2) (fun z' ↦ ∫ ω, twoLevelSigma M m L c z z' ω i j ∂P)) := by
    funext i j
    change latticeAverage 0 (L - 2) (m - 2) _ = latticeAverage 0 (L - 2) (m - 2) _
    classical
    have hm : (cellIndex d (L - 2) (m - 2)).Finite :=
      Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex (by omega)]; positivity)
    have hc : (cellIndex d (c - 2) (L - 2)).Finite :=
      Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex (by omega)]; positivity)
    simp only [latticeAverage, finsum_mem_eq_finite_toFinset_sum _ hm,
      finsum_mem_eq_finite_toFinset_sum _ hc, zero_add]
    refine congrArg (· / _) (Finset.sum_congr rfl fun a ha ↦ ?_)
    refine congrArg (· / _) (Finset.sum_congr rfl fun bb hbb ↦ ?_)
    have H := hI a (hm.mem_toFinset.1 ha) bb (hc.mem_toFinset.1 hbb)
    exact (congrFun (eval_integral (fun r ↦ H.eval r) i) j).trans
      (eval_integral (fun r ↦ (H.eval i).eval r) j)
  have Hb := slope_average_bias_bound_of_cell_moments M m L c hCL hLM δ
    (Co * Real.sqrt (2 * γ)) (Cs * Real.sqrt (2 * γ)) (Cr * p * γ)
    (Cs * Real.sqrt (γ / h)) (by positivity) (by positivity) (Hm n g₀ hg₀ hg₁ k hk).2 hcells
  have hC₀₂ : (256 : ℝ) ≤ C₀ := (le_max_left _ _).trans hC₀
  have hsmall : p * γ ≤ Real.sqrt (γ / h) := band_row_p_gamma_le_sqrt_ratio
    (by linarith only [hp]) hγ hhR (by
      change p ^ 2 * γ * ↑(blockLength γ) ≤ 1
      exact hlocal.trans (inv_le_one_of_one_le₀ (by linarith only [hC₀₂])))
  have hprod : (Co * Real.sqrt (2 * γ)) * (Cs * Real.sqrt (2 * γ)) + Cr * p * γ ≤ K * (p * γ) := by
    rw [show (Co * Real.sqrt (2 * γ)) * (Cs * Real.sqrt (2 * γ)) =
      Co * Cs * (Real.sqrt (2 * γ)) ^ 2 by ring, Real.sq_sqrt (by positivity)]
    dsimp only [K]
    nlinarith only [mul_nonneg (show 0 ≤ Co * Cs * γ by positivity) (sub_nonneg.2 hp)]
  have hC₁ : (d : ℝ) ^ 2 * K ≤ C := by dsimp only [C]; linarith only [hK, hCs]
  have hC₂ : K + Cs ≤ C := by dsimp only [C]; linarith only [mul_nonneg (sq_nonneg (d : ℝ)) hK]
  refine ⟨hI, ?_, Hb.2.trans ?_⟩
  · rw [heq]
    calc
      _ ≤ (d : ℝ) ^ 2 * _ := Hb.1
      _ ≤ (d : ℝ) ^ 2 * (K * (p * γ)) := mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
      _ = ((d : ℝ) ^ 2 * K) * (p * γ) := by ring
      _ ≤ C * (p * γ) := mul_le_mul_of_nonneg_right hC₁ (mul_nonneg (by linarith only [hp]) hγ.le)
      _ = C * p * γ := by ring
  · calc
      _ ≤ K * (p * γ) + Cs * Real.sqrt (γ / h) := add_le_add hprod le_rfl
      _ ≤ K * Real.sqrt (γ / h) + Cs * Real.sqrt (γ / h) :=
        add_le_add (mul_le_mul_of_nonneg_left hsmall hK) le_rfl
      _ = (K + Cs) * Real.sqrt (γ / h) := (add_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₂ (Real.sqrt_nonneg _)

include e_g_fresh_T_shells l_app_shell l_obs e_mean_scalar e_obs_direct
  p_second_remainder p_conditional_slopes in
/-- Proposition 8.4. The signed first variation estimate and the scalar bias gap with the same bias
from the mean gradient identity. -/
theorem signed_first_variation_and_bias_gap_of_inputs (hd : 2 ≤ d)
    (signed_mean :
      ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
      ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
      ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ b : ℤ → ℝ,
      (∀ (j : ℤ) (ξ : Vec d),
        Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ))
          M.P.toMeasure ∧
        (∫ ω, volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) =
          (1 + b j) • ξ) ∧
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ k : ℕ, 3 * J ≤ k →
      let h := blockLength γ
      let S := fun j ↦ observationMoment M n e' obs p j 0
      maximalHistory S n g₀ h (k - 1) →
      let m := ladderScale g₀ h k
      let L := m - h
      let L' := m - ((J : ℤ) + 1) * h
      Integrable (firstVariationIntegrand M n e' obs p m L L') M.P.toMeasure ∧
      |firstVariation M n e' obs p m L L' -
          p * (b m - b L) * (S L').toReal| ≤ C * p ^ 2 * γ * (S L').toReal) :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∃ b : ℤ → ℝ,
    (∀ (j : ℤ) (ξ : Vec d),
      Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ))
        M.P.toMeasure ∧
      (∫ ω, volumeAverageVec (cube 0 (j - 2)) (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) =
        (1 + b j) • ξ) ∧
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let h := blockLength γ
    let S := fun j ↦ observationMoment M n e' obs p j 0
    maximalHistory S n g₀ h (k - 1) →
    let m := ladderScale g₀ h k
    let L := m - h
    let L' := m - ((J : ℤ) + 1) * h
    Integrable (firstVariationIntegrand M n e' obs p m L L') M.P.toMeasure ∧
    |firstVariation M n e' obs p m L L' -
        p * (b m - b L) * (S L').toReal| ≤ C * p ^ 2 * γ * (S L').toReal ∧
    |b m - b L| ≤ C * Real.sqrt (γ / h) := by
  apply AZCondensed.band_row_of_inputs d hd signed_mean
  obtain ⟨J₀, hJ₀, H⟩ := mean_slope_average_and_bias_gap_of_inputs
    e_g_fresh_T_shells l_app_shell l_obs e_mean_scalar e_obs_direct
    p_second_remainder p_conditional_slopes
  refine ⟨J₀, hJ₀, ?_⟩
  intro J hJ cstar hcstar
  obtain ⟨C₀, hC₀, C, γ₀, hC, hγ₀, hγ₀₀, H⟩ := H J hJ cstar hcstar
  refine ⟨C₀, hC₀, C, γ₀, hC, hγ₀, hγ₀₀, ?_⟩
  intro γ hγ hγle M hM hR
  obtain ⟨b, hb, H⟩ := H γ hγ hγle M hM hR
  refine ⟨b, hb, ?_⟩
  intro p hp hlocal n e' he' obs g₀ hg₀ hg₁ k hk h S hist m L
  exact (H p hp hlocal n e' he' obs g₀ hg₀ hg₁ k hk hist).2.2

end

end AZCondensed.Slopes
