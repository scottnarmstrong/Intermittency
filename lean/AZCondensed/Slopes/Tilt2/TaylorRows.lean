module

public import AZCondensed.Slopes.Tilt2.EnvelopeMoment
public import AZCondensed.Frozen.Defs.taylorRemainder
import AZCondensed.Slopes.Tilt2.TopReadout
import AZCondensed.Slopes.Tilt.QuadraticMoment
import AZCondensed.Slopes.Conditional.Ladder
import AZCondensed.Slopes.SecondRemainder.Geometry
import AZCondensed.TwoLevel.StartupB.Remainder
import AZCondensed.TwoLevel.StartupB.Integrability
import AZCondensed.TwoLevel.StartupB.Grid
import AZCondensed.Model.Meas.Observation
import AZCondensed.Slopes.Tilt2.LatticeMoment
import AZCondensed.Slopes.Tilt2.Ladder
import AZCondensed.Slopes.Tilt2.PastLaw

/-! # The linear and quadratic Taylor estimates and their total. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ}

section

variable
    (l_obs :
      let shellRestrictionSigma {d : ℕ} (L : ℤ) (U : Set (Vec d)) :
          MeasurableSpace (ℤ → ShellField d) :=
        ⨆ k ≤ L, ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance
      let completedShellRestrictionSigma {d : ℕ} (M : ABKModel d) (L : ℤ) (U : Set (Vec d)) :
          MeasurableSpace (ℤ → ShellField d) :=
        shellRestrictionSigma L U ⊔ MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      let observationNeighborhood {d : ℕ} (y : Vec d) (n : ℤ) : Set (Vec d) :=
        {x | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
      ∀ (d : ℕ) [NeZero d],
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

    (e_g_fresh_moments : ∀ (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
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
    (conditional_slopes :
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
      C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt p) ≤ C * Real.sqrt (γ / blockLength γ)))

variable (second_remainder :
    ∀ (J : ℕ), 64 ≤ J → ∀ cstar : ℝ, (0 < cstar ∧ cstar ≤ 3 / 2) →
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

variable (startup : ∀ (J : ℕ), 64 ≤ J → ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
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
            C * p * Real.sqrt γ))


private theorem tilt_top_scale_order {γ C₀ : ℝ} (hC₀ : 256 ≤ C₀)
    (hγ : 0 < γ) (hγ' : γ ≤ C₀⁻¹) {n g₀ : ℤ} {J k : ℕ}
    (hg₀ : n + 2 ≤ g₀) (hg₁ : g₀ ≤ n + blockLength γ + 1) (hJ : 64 ≤ J) (hk : 3 * J ≤ k) :
    let h := blockLength γ
    let m := ladderScale g₀ h k
    let L := m - h
    let c := m - ((J : ℤ) + 1) * h
    n + 2 ≤ c ∧ c ≤ L ∧ L ≤ m ∧
    ∃ i : ℕ, (threeScaleLadder n g₀ h J k)[i]? = some m ∧
      (threeScaleLadder n g₀ h J k)[i + 1]? = some L ∧
      (threeScaleLadder n g₀ h J k)[i + 2]? = some c := by
  intro h m L c
  have hγ₄ : γ ≤ 1 / 4 := hγ'.trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ((by norm_num : (4 : ℝ) ≤ 256).trans hC₀))
  have hh := tilt_blockLength_pos hγ hγ₄
  obtain ⟨hm, hL, hc⟩ := tilt_first_triple hh hg₀ hg₁ hJ hk
  obtain ⟨hn, hu, hl, _⟩ := threeScaleLadder_triple_bounds hγ hγ₄ n g₀ hg₀ hg₁ J k hJ hk 0 hm hL hc
  have hJ' : (0 : ℤ) ≤ J := by positivity
  have hh' : 0 ≤ (J : ℤ) * h := mul_nonneg hJ' hh.le
  change h ≤ m - L at hu
  change (J : ℤ) * h ≤ L - c at hl
  exact ⟨hn, by omega, by omega, 0, hm, hL, hc⟩

include l_obs e_g_fresh_moments conditional_slopes second_remainder startup in
/-- Equation (8.27). The quadratic contribution is bounded by the fine observation moment times γ. -/
theorem top_quadratic_remainder_moment_of_inputs :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let S := fun j ↦ observationMoment M n e' obs p j 0
    maximalHistory S n g₀ (blockLength γ) (k - 1) →
    let m := ladderScale g₀ (blockLength γ) k
    let L := m - blockLength γ
    let c := m - ((J : ℤ) + 1) * blockLength γ
    ∀ a ∈ cellIndex d (L - 2) (m - 2),
    let z := triadicLatticePoint (L - 2) a
    let Q (ω : ℤ → ShellField d) := latticeAverage z (c - 2) (L - 2) fun z' ↦
      latticeAverage z' n (c - 2) fun y ↦
        let a := vecNorm (topObservationA M n e' obs m L c z z' y ω)
        let Y := topRemainderY M n e' obs m L c z z' y ω
        (a + Y) ^ (p - 2) * Y ^ 2
    AEMeasurable Q M.P.toMeasure ∧
    (∫⁻ ω, ENNReal.ofReal (Q ω) ∂M.P.toMeasure) ≤ ENNReal.ofReal (C * γ) * S c := by
  obtain ⟨J₀, hJ₀, H⟩ := top_normalized_power_moment_of_inputs (l_obs d)
    e_g_fresh_moments conditional_slopes second_remainder startup
  refine ⟨J₀, hJ₀, ?_⟩
  intro J hJ' cstar hcstar
  obtain ⟨C₀, K, γ₀, hC₀, hK, hγ₀, hγ₀', H⟩ := H J hJ' cstar hcstar
  obtain ⟨C, hC, HC⟩ := quadratic_taylor_moment_of_inputs (d := d) K hK.le
  refine ⟨C₀, C, γ₀, hC₀, hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγmax p hp hr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk S hist m L c a ha z Q
  have hC₀' := (le_max_left _ _).trans hC₀
  have hγC₀ := hγmax.trans hγ₀'
  obtain ⟨hn, hl, hm, _⟩ := tilt_top_scale_order hC₀' hγ hγC₀ hg₀ hg₁ (hJ₀.trans hJ') hk
  refine ⟨?_, HC M n e' obs γ p C₀ hC₀' hγ hγC₀ hp hr m L c hn hl z
    (H γ hγ hγmax p hp hr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist a ha)⟩
  apply tilt_latticeAverage_aemeasurable (by omega)
  intro b hb
  apply tilt_latticeAverage_aemeasurable (by omega)
  intro j hj
  obtain ⟨ha', hY⟩ := tilt_top_readout_aemeasurable M n m L c hn hl hm e' he' obs a b j ha hb hj
  have hnorm := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable
  exact (((hnorm.comp_aemeasurable ha').add hY).pow_const _).mul (hY.pow_const _)

include l_obs e_g_fresh_moments conditional_slopes second_remainder startup in
/-- Equation (8.28). The linear second-remainder contribution is controlled by `Cpγ` times the fine
observation moment. -/
theorem top_linear_remainder_moment_of_inputs :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let S := fun j ↦ observationMoment M n e' obs p j 0
    maximalHistory S n g₀ (blockLength γ) (k - 1) →
    let m := ladderScale g₀ (blockLength γ) k
    let L := m - blockLength γ
    let c := m - ((J : ℤ) + 1) * blockLength γ
    ∀ a ∈ cellIndex d (L - 2) (m - 2),
    let z := triadicLatticePoint (L - 2) a
    let F (ω : ℤ → ShellField d) := latticeAverage z (c - 2) (L - 2) fun z' ↦
      latticeAverage z' n (c - 2) fun y ↦
        vecNorm (topObservationA M n e' obs m L c z z' y ω) ^ (p - 1) *
          vecNorm (defectObservation M n e' obs m L c z z' y ω)
    AEMeasurable F M.P.toMeasure ∧
    (∫⁻ ω, ENNReal.ofReal (F ω) ∂M.P.toMeasure) ≤ ENNReal.ofReal (C * p * γ) * S c := by
  obtain ⟨J₀, hJ₀, H⟩ := top_normalized_power_moment_of_inputs (l_obs d)
    e_g_fresh_moments conditional_slopes second_remainder startup
  refine ⟨J₀, hJ₀, ?_⟩
  intro J hJ' cstar hcstar
  have hJ := hJ₀.trans hJ'
  obtain ⟨A₀, K, δ, hA₀, hK, hδ, _, H⟩ := H J hJ' cstar hcstar
  obtain ⟨B₀, hB₀, D, δ', hD, hδ', _, HD⟩ := second_remainder J hJ cstar hcstar
  obtain ⟨C, hC, HC⟩ := linear_taylor_moment_of_inputs (d := d) K D hK.le (by linarith)
  let C₀ := max A₀ B₀
  have hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀ := hA₀.trans (le_max_left _ _)
  have hA := inv_anti₀ ((by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hA₀))
    (le_max_left A₀ B₀)
  have hB := inv_anti₀ ((by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hB₀))
    (le_max_right A₀ B₀)
  have hCpos : 0 < C₀ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hC₀)
  refine ⟨C₀, C, min δ (min δ' C₀⁻¹), hC₀, hC, lt_min hδ (lt_min hδ' (inv_pos.mpr hCpos)),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro γ hγ hγmax p hp hr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk S hist m L c a ha z F
  have hγC₀ := hγmax.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hn, hl, hm, ht⟩ := tilt_top_scale_order ((le_max_left _ _).trans hC₀)
    hγ hγC₀ hg₀ hg₁ hJ hk
  have HB (b : Fin d → ℤ) (hb : b ∈ cellIndex d (c - 2) (L - 2)) :=
    (HD γ hγ (hγmax.trans ((min_le_right _ _).trans (min_le_left _ _))) p hp (hr.trans hB)
      M hM hR n e' he' obs g₀ hg₀ hg₁ k hk m L c ht a ha b hb).2
  refine ⟨?_, HC M n e' obs γ p hγ hp m L c hn hl z
    (H γ hγ (hγmax.trans (min_le_left _ _)) p hp (hr.trans hA)
      M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist a ha)
    (fun b hb ↦ ⟨(HB b hb).1, (HB b hb).2 hist⟩)⟩
  apply tilt_latticeAverage_aemeasurable (by omega)
  intro b hb
  apply tilt_latticeAverage_aemeasurable (by omega)
  intro j hj
  have ha' := (tilt_top_readout_aemeasurable M n m L c hn hl hm e' he' obs a b j ha hb hj).1
  have hnorm := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable
  exact ((hnorm.comp_aemeasurable ha').pow_const _).mul (hnorm.comp_aemeasurable ((HB b hb).1 j hj))


private theorem tilt_top_inc_vector :
    ∀ {d : ℕ} (M : ABKModel d)
      (n m : ℤ) (z y e' ξ : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2))
      (obs : Observation d n)
      (_he : obs.isSome → Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d),
      vecDot (observationVector M n e' obs z m y ω) ξ =
        observationValue n e' obs y
          (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
          (harmonicCubeGrad M z m ω ξ) := by
  intro d' M n m z y e' ξ hm hz hy hyz obs he' ω
  exact Model.observationVector_dot M n m hm z y e' hz hy hyz obs
    (fun hs ↦ by rw [← vecNorm_sq_eq_vecNormSq, he' hs, one_pow]) ω ξ

include l_obs in
private theorem tilt_top_observation_oscillation [NeZero d] :
    let observationNeighborhood (y : Vec d) (n : ℤ) : Set (Vec d) :=
        {x | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
      ∃ C : ℝ, 0 < C ∧
      ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ u : H1Function (cube z m), ContinuousOn u.toFun (cube z m) →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max |vecDot e' (volumeAverageVec (cube y n) u.grad)| (|u (yυ + r • e') - u yυ| / r) ≤
        C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K)) := by
  obtain ⟨C, hC, _, _, H, _⟩ := l_obs d
  exact ⟨C, hC, H⟩

include l_obs in
private theorem tilt_top_observation_moment :
    ∀ (d : ℕ) (γ cstar : ℝ) (M : ABKModel d)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (n m : ℤ) (_hm : n + 2 ≤ m) (p : ℝ) (_hp : 2 ≤ p)
      (_hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
      (e' : Vec d) (_he' : Book.Ch02.vecNorm e' = 1)
      (obs : Observation d n) (z : Fin d → ℤ),
      observationMoment M n e' obs p m z = observationMoment M n e' obs p m 0 ∧
      (∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
        observationMoment M n e' none p m z = structureFunction M n e e' p m) := by
  intro d' γ cstar M hM hR n m hm p hp _ e' he' ob a
  let _ := neZero_of_model M
  refine ⟨tilt_observationMoment_stationary M hR n m hm e' he' ob p a, ?_⟩
  intro e he
  obtain ⟨_, _, _, H, _, _⟩ := l_obs d'
  have hn : e' ≠ 0 := by
    intro h
    simp [h, vecNorm] at he'
  simpa only [he', Real.one_rpow, ENNReal.ofReal_one, one_mul] using
    H M γ cstar hM hR n m a e e' hm he hn p (by linarith)

private theorem tilt_triple_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m L c : ℤ} (hn : n + 2 ≤ c) (hl : c ≤ L) (hm : L ≤ m)
    (F : Ω → Vec d → Vec d → Vec d → ℝ)
    (hF : ∀ ω z z' y, 0 ≤ F ω z z' y)
    (hint : Integrable (fun ω ↦ tripleAverage n m L c (F ω)) μ)
    {B : ℝ} (hB : 0 ≤ B) {S : ℝ≥0∞} (hS : S < ⊤)
    (H : ∀ a ∈ cellIndex d (L - 2) (m - 2),
      let z := triadicLatticePoint (L - 2) a
      let Fz ω := latticeAverage z (c - 2) (L - 2) fun z' ↦
        latticeAverage z' n (c - 2) fun y ↦ F ω z z' y
      AEMeasurable Fz μ ∧ (∫⁻ ω, ENNReal.ofReal (Fz ω) ∂μ) ≤ ENNReal.ofReal B * S) :
    (∫ ω, tripleAverage n m L c (F ω) ∂μ) ≤ B * S.toReal := by
  let G (ω : Ω) (z : Vec d) := latticeAverage z (c - 2) (L - 2) fun z' ↦
    latticeAverage z' n (c - 2) fun y ↦ F ω z z' y
  have hG (ω : Ω) (z : Vec d) : 0 ≤ G ω z :=
    tilt_latticeAverage_nonneg (by omega) z fun z' ↦
      tilt_latticeAverage_nonneg (by omega) z' (hF ω z z')
  have hj : (∫⁻ ω, ENNReal.ofReal (tripleAverage n m L c (F ω)) ∂μ) ≤ ENNReal.ofReal B * S :=
    lintegral_latticeAverage_le (by omega) 0 G hG fun a ha ↦ by
      simpa only [zero_add] using H a ha
  have hG' (ω : Ω) : 0 ≤ tripleAverage n m L c (F ω) :=
    tilt_latticeAverage_nonneg (by omega) 0 (hG ω)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hG') hint.1]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS.ne) hj

include l_obs e_g_fresh_moments in
private theorem tilt_top_vector_bound [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n m L c : ℤ), n + 2 ≤ c → c ≤ L → L ≤ m →
    ∀ p : ℝ, 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
    ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      |taylorRemainder M n e' obs p m L c| ≤
        p * (∫ ω, TwoLevel.topDefectIntegrand M n e' obs p m L c ω ∂M.P.toMeasure) +
        p ^ 2 * (∫ ω, TwoLevel.topQuadraticIntegrand M n e' obs p m L c ω ∂M.P.toMeasure) := by
  exact TwoLevel.abs_top_taylor_remainder_le_of_inputs cstar (tilt_top_observation_moment l_obs)
    (tilt_top_observation_oscillation (d := d) l_obs) tilt_top_inc_vector (e_g_fresh_moments cstar hcstar)

private theorem tilt_top_power_integral_eq (M : ABKModel d) (n m L c : ℤ)
    (hn : n + 2 ≤ c) (hl : c ≤ L) (hm : L ≤ m) (p : ℝ)
    (e' : Vec d) (obs : Observation d n) :
    observationMoment M n e' obs p m 0 =
      ∫⁻ ω, ENNReal.ofReal (TwoLevel.topPowerIntegrand M n e' obs p m L c ω) ∂M.P.toMeasure := by
  unfold observationMoment TwoLevel.topPowerIntegrand tripleAverage TwoLevel.topObservationBeta
  have hzero : (3 : ℝ) ^ (m - 2) • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) =
      (0 : Vec d) := by
    funext i
    simp
  simp only [hzero, add_sub_cancel]
  simp_rw [TwoLevel.latticeAverage_nested (show n ≤ c - 2 by omega) (show c - 2 ≤ L - 2 by omega)]
  apply lintegral_congr
  intro ω
  congr 1
  exact (TwoLevel.latticeAverage_nested (show n ≤ L - 2 by omega) (show L - 2 ≤ m - 2 by omega) 0
    (fun y ↦ Book.Ch02.vecNorm (observationVector M n e' obs 0 m y ω) ^ p)).symm

private theorem tilt_top_power_lt_top (M : ABKModel d) (n m L c : ℤ)
    (hn : n + 2 ≤ c) (hl : c ≤ L) (hm : L ≤ m) (p : ℝ)
    (e' : Vec d) (obs : Observation d n)
    (hPow : Integrable (TwoLevel.topPowerIntegrand M n e' obs p m L c) M.P.toMeasure) :
    observationMoment M n e' obs p m 0 < ⊤ := by
  rw [tilt_top_power_integral_eq M n m L c hn hl hm p e' obs]
  apply (hasFiniteIntegral_iff_ofReal ?_).1 hPow.2
  apply ae_of_all
  intro ω
  unfold TwoLevel.topPowerIntegrand tripleAverage
  apply tilt_latticeAverage_nonneg (show L - 2 ≤ m - 2 by omega)
  intro z
  apply tilt_latticeAverage_nonneg (show c - 2 ≤ L - 2 by omega)
  intro z'
  apply tilt_latticeAverage_nonneg (show n ≤ c - 2 by omega)
  intro y
  exact Real.rpow_nonneg (vecNorm_nonneg _) _

include l_obs e_g_fresh_moments in
private theorem tilt_top_expansion_data [NeZero d]
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ δ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n m L c : ℤ), n + 2 ≤ c → c ≤ L → L ≤ m →
    ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
    ∀ (e' : Vec d), vecNorm e' = 1 → ∀ (obs : Observation d n),
    let μ := M.P.toMeasure
    let B₁ := TwoLevel.topDefectIntegrand M n e' obs p m L c
    let B₂ := TwoLevel.topQuadraticIntegrand M n e' obs p m L c
    observationMoment M n e' obs p m 0 < ⊤ ∧
    Integrable (topMeanIntegrand M n e' obs p m L c) μ ∧
    Integrable (firstVariationIntegrand M n e' obs p m L c) μ ∧
    Integrable B₁ μ ∧ Integrable B₂ μ ∧
    |taylorRemainder M n e' obs p m L c| ≤ p * (∫ ω, B₁ ω ∂μ) + p ^ 2 * (∫ ω, B₂ ω ∂μ) := by
  have hosc := tilt_top_observation_oscillation (d := d) l_obs
  obtain ⟨δI, hδI, HI⟩ := TwoLevel.top_expansion_integrable_of_inputs cstar hosc
    tilt_top_inc_vector (e_g_fresh_moments cstar hcstar)
  obtain ⟨δR, hδR, HR⟩ := tilt_top_vector_bound l_obs e_g_fresh_moments cstar hcstar
  refine ⟨min δI δR, lt_min hδI hδR, ?_⟩
  intro γ hγ hγmax M hM hR n m L c hn hl hm p hp hp' e' he' obs μ B₁ B₂
  obtain ⟨hPow, hMean, hFirst, _, hLi, hQi⟩ := HI γ hγ (hγmax.trans (min_le_left _ _))
    M hM hR n m L c hn hl hm p hp e' he' obs
  have habs := HR γ hγ (hγmax.trans (min_le_right _ _)) M hM hR n m L c hn hl hm p hp hp' e' he' obs
  exact ⟨tilt_top_power_lt_top M n m L c hn hl hm p e' obs hPow, hMean, hFirst, hLi, hQi, habs⟩

private theorem tilt_top_p_range {γ p C₀ : ℝ} (hC₀ : 256 ≤ C₀)
    (hγ : 0 < γ) (hh : 0 < blockLength γ)
    (hr : p ^ 2 * γ * blockLength γ ≤ C₀⁻¹) :
    p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) := by
  have hprod : 0 < γ * (blockLength γ : ℝ) := mul_pos hγ (Int.cast_pos.2 hh)
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hprod.le, ← Real.sqrt_eq_rpow,
    ← one_div, le_div_iff₀ (Real.sqrt_pos.2 hprod)]
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow, Real.sq_sqrt hprod.le, one_pow, ← mul_assoc]
  exact hr.trans (inv_le_one_of_one_le₀ ((by norm_num : (1 : ℝ) ≤ 256).trans hC₀))

variable (d) in
include l_obs e_g_fresh_moments conditional_slopes second_remainder startup in
/-- Proposition 8.3. On the local range and under the prior history, the magnitude of the Taylor
remainder is bounded by `Cp²γ` times the fine observation moment. -/
theorem _root_.AZCondensed.tilt_stability_of_inputs (hd : 2 ≤ d) :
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
    let h := blockLength γ
    let S := fun j ↦ observationMoment M n e' obs p j 0
    maximalHistory S n g₀ h (k - 1) →
    let m := ladderScale g₀ h k
    let L := m - h
    let L' := m - ((J : ℤ) + 1) * h
    S m < ⊤ ∧
    Integrable (topMeanIntegrand M n e' obs p m L L') M.P.toMeasure ∧
    Integrable (firstVariationIntegrand M n e' obs p m L L') M.P.toMeasure ∧
    |taylorRemainder M n e' obs p m L L'| ≤ C * p ^ 2 * γ * (S L').toReal := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨J₀, hJ₀, HL⟩ :=
    top_linear_remainder_moment_of_inputs l_obs e_g_fresh_moments conditional_slopes second_remainder startup
  obtain ⟨J₁, hJ₁, HQ⟩ :=
    top_quadratic_remainder_moment_of_inputs l_obs e_g_fresh_moments conditional_slopes second_remainder startup
  refine ⟨max J₀ J₁, hJ₀.trans (le_max_left _ _), ?_⟩
  intro J hJ' cstar hcstar
  have hJ := hJ₁.trans ((le_max_right _ _).trans hJ')
  obtain ⟨A₀, A, δ, hA₀, hA, hδ, _, HL⟩ := HL J ((le_max_left _ _).trans hJ') cstar hcstar
  obtain ⟨B₀, B, δ', hB₀, hB, hδ', _, HQ⟩ := HQ J ((le_max_right _ _).trans hJ') cstar hcstar
  obtain ⟨δI, hδI, HI⟩ := tilt_top_expansion_data l_obs e_g_fresh_moments cstar hcstar
  let C₀ := max A₀ B₀
  let δ₀ := min (min δ δ') (min δI C₀⁻¹)
  have hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀ := hA₀.trans (le_max_left _ _)
  have hAi : C₀⁻¹ ≤ A₀⁻¹ := inv_anti₀ ((by norm_num : (0 : ℝ) < 256).trans_le
    ((le_max_left _ _).trans hA₀)) (le_max_left _ _)
  have hBi : C₀⁻¹ ≤ B₀⁻¹ := inv_anti₀ ((by norm_num : (0 : ℝ) < 256).trans_le
    ((le_max_left _ _).trans hB₀)) (le_max_right _ _)
  have hCpos : 0 < C₀ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hC₀)
  refine ⟨C₀, hC₀, 1 + A + B, δ₀, by linarith,
    lt_min (lt_min hδ hδ') (lt_min hδI (inv_pos.mpr hCpos)),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro γ hγ hγmax p hp hr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk h S hist m L c
  have hγC₀ := hγmax.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hC₀' := (le_max_left _ _).trans hC₀
  have hγ₄ : γ ≤ 1 / 4 := hγC₀.trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ((by norm_num : (4 : ℝ) ≤ 256).trans hC₀'))
  have hh := tilt_blockLength_pos hγ hγ₄
  obtain ⟨hn, hl, hm, _⟩ := tilt_top_scale_order hC₀' hγ hγC₀ hg₀ hg₁ hJ hk
  have hp' := tilt_top_p_range hC₀' hγ hh hr
  obtain ⟨hSm, hMean, hFirst, hLi, hQi, habs⟩ := HI γ hγ
    (hγmax.trans ((min_le_right _ _).trans (min_le_left _ _)))
    M hM hR n m L c hn hl hm p hp hp' e' he' obs
  obtain ⟨_, _, hthird⟩ := tilt_first_triple hh hg₀ hg₁ hJ hk
  have hSc : S c < ⊤ := (threeScaleLadder_moment_pos_finite hh hg₁ hJ hthird hist).2.2
  have hradius (z z' y : Vec d) (ω : ℤ → ShellField d) :
      TwoLevel.topObservationRadius M n e' obs m L c z z' y ω =
        topRemainderY M n e' obs m L c z z' y ω := rfl
  let F (ω : ℤ → ShellField d) z z' y :=
    vecNorm (topObservationA M n e' obs m L c z z' y ω) ^ (p - 1) *
      vecNorm (defectObservation M n e' obs m L c z z' y ω)
  let G (ω : ℤ → ShellField d) z z' y :=
    let Y := TwoLevel.topObservationRadius M n e' obs m L c z z' y ω
    (vecNorm (topObservationA M n e' obs m L c z z' y ω) + Y) ^ (p - 2) * Y ^ 2
  have hF (ω : ℤ → ShellField d) z z' y : 0 ≤ F ω z z' y :=
    mul_nonneg (Real.rpow_nonneg (vecNorm_nonneg _) _) (vecNorm_nonneg _)
  have hG (ω : ℤ → ShellField d) z z' y : 0 ≤ G ω z z' y := by
    dsimp only [G]
    rw [hradius]
    exact mul_nonneg (Real.rpow_nonneg (add_nonneg (vecNorm_nonneg _)
      (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))) _) (sq_nonneg _)
  have hLbound : (∫ ω, TwoLevel.topDefectIntegrand M n e' obs p m L c ω ∂M.P.toMeasure) ≤
      A * p * γ * (S c).toReal := by
    refine tilt_triple_integral_le hn hl hm F hF hLi (by positivity) hSc ?_
    intro a ha
    exact HL γ hγ (hγmax.trans ((min_le_left _ _).trans (min_le_left _ _)))
      p hp (hr.trans hAi) M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist a ha
  have hQbound : (∫ ω, TwoLevel.topQuadraticIntegrand M n e' obs p m L c ω ∂M.P.toMeasure) ≤
      B * γ * (S c).toReal := by
    refine tilt_triple_integral_le hn hl hm G hG hQi (by positivity) hSc ?_
    intro a ha
    simpa only [G, hradius] using HQ γ hγ (hγmax.trans ((min_le_left _ _).trans (min_le_right _ _)))
      p hp (hr.trans hBi) M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist a ha
  refine ⟨hSm, hMean, hFirst, habs.trans ?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left hLbound (by positivity))
    (mul_le_mul_of_nonneg_left hQbound (by positivity))).trans ?_
  nlinarith only [show 0 ≤ p ^ 2 * γ * (S c).toReal by positivity]

end

end AZCondensed.Slopes
