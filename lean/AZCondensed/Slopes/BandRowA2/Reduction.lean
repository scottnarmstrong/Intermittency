module

public import AZCondensed.Slopes.BandRowA2.MatrixRemoval
public import AZCondensed.Slopes.BandRowA2.ReductionAlgebra
import AZCondensed.Slopes.BandRowA2.SlopeStatistics
import AZCondensed.Slopes.Conditional2.Shells
import AZCondensed.Assembly.TwoLevel.FreshShells
import AZCondensed.Slopes.Tilt.QuadraticMoment
import AZCondensed.Induction.Step.FiniteAverages
import AZCondensed.Prelim.Grid.Partition
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Reduction of the signed first variation to the mean slope pairing. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ} [NeZero d]

/-- Equation (8.35). Replacing the fresh product by the observation matrix in the averaged first
variation costs at most a constant times p²γ after normalization. -/
theorem first_band_slope_reduction_of_inputs (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (e_slopes_matrix_norm : ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
    ∀ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ C₀⁻¹ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * (blockLength γ : ℝ) ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n g₀ : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let scales := threeScaleLadder n g₀ (blockLength γ) J k
    ∀ (i : ℕ) (m L c : ℤ), scales[i]? = some m → scales[i + 1]? = some L →
      scales[i + 2]? = some c →
    ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let T := fun ω ↦ freshPairMatrix M z z' L c ω - 1
    let P := freshPairMatrix M 0 z m L
    let μ := M.P.toMeasure
    eLpNorm (fun ω ↦ matrixOperatorNorm (T ω)) (ENNReal.ofReal q) μ +
      eLpNorm (fun ω ↦ matrixOperatorNorm (P ω - 1)) (ENNReal.ofReal q) μ +
      eLpNorm (fun ω ↦ matrixOperatorNorm ((1 + T ω) * P ω - 1)) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ * (blockLength γ : ℝ))) ∧
    C * Real.sqrt (q * γ * (blockLength γ : ℝ)) ≤ C * Real.sqrt q / p)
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
    (p_conditional_slopes :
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
      C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt p) ≤ C * Real.sqrt (γ / blockLength γ))) :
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
    let m := ladderScale g₀ h k
    let L := m - h
    let c := m - ((J : ℤ) + 1) * h
    let μ := M.P.toMeasure
    let H (z' : Vec d) := observationMatrix M n e' obs p z' c
    let sig := twoLevelSigma M m L c
    let U := latticeAverage 0 (L - 2) (m - 2) (fun z ↦ latticeAverage z (c - 2) (L - 2) (fun z' ↦
      ∫ ω, ∑ i : Fin d, ∑ j : Fin d, sig z z' ω i j * H z' ω i j ∂μ))
    Integrable (firstVariationIntegrand M n e' obs p m L c) μ ∧
      |firstVariation M n e' obs p m L c - p * U| / (S c).toReal ≤ C * p ^ 2 * γ := by
  obtain ⟨Ca, _, _, γa, hCa, _, _, hγa, _, HA⟩ :=
    first_band_fresh_data_of_inputs hd J hJ cstar hcstar e_slopes_matrix_norm l_obs
  obtain ⟨Ct, Kt, γt, hCt, hKt, hγt, _, HT⟩ :=
    first_band_shell_replacement_of_inputs hd J hJ cstar hcstar e_slopes_matrix_norm l_obs
  obtain ⟨Cn, Kn, γn, hCn, hKn, hγn, _, HN⟩ :=
    first_band_nonlinear_slope_replacement_of_inputs hd J hJ cstar hcstar
      e_slopes_matrix_norm l_obs p_conditional_slopes
  obtain ⟨Kl, hKl, Cl, hCl, γl, hγl, _, HL⟩ := linearSlope_shell_moments_of_inputs
    Assembly.TwoLevel.fresh_tensor_eq_sum_one_shell_tensor hd J hJ cstar hcstar
  obtain ⟨Cs, hCs, Ks, γs, hKs, hγs, _, HS⟩ := p_conditional_slopes
  let C₀ := max Ca (max Ct (max Cn (max Cl Cs)))
  have hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀ := hCa.trans (le_max_left _ _)
  have hcpos : 0 < C₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 256)
    ((le_max_left _ _).trans hC₀)
  let γ₀ := min (min γa γt) (min (min γn γl) (min γs C₀⁻¹))
  let C := Kn + Kt * Kl * Real.sqrt 2
  have hγ₀ : 0 < γ₀ := lt_min (lt_min hγa hγt) (lt_min (lt_min hγn hγl)
    (lt_min hγs (inv_pos.mpr hcpos)))
  refine ⟨C₀, C, γ₀, hC₀, by positivity, hγ₀,
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
  intro γ hγ hγle p hp hr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk h S hist m L c μ H sig U
  have hpr (C' : ℝ) (hC'₀ : max 256 (3 * (J : ℝ)) ≤ C') (hC' : C' ≤ C₀) :
      p ^ 2 * γ * ↑(blockLength γ) ≤ C'⁻¹ :=
    hr.trans (inv_anti₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 256)
      ((le_max_left _ _).trans hC'₀)) hC')
  have ha₀ := hpr Ca hCa (le_max_left _ _)
  have ht₀ := hpr Ct hCt ((le_max_left _ _).trans (le_max_right _ _))
  have hn₀ := hpr Cn hCn ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hl₀ := hpr Cl hCl ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))))
  have hs₀ := hpr Cs hCs ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))))
  obtain ⟨⟨ha', ht'⟩, ⟨hn', hl'⟩, hs', hγC⟩ : (γ ≤ γa ∧ γ ≤ γt) ∧ (γ ≤ γn ∧ γ ≤ γl) ∧
    γ ≤ γs ∧ γ ≤ C₀⁻¹ := by simpa only [γ₀, le_min_iff] using hγle
  have hγ₄ : γ ≤ 1 / 4 := hγC.trans
    ((inv_anti₀ (by norm_num) ((le_max_left _ _).trans hC₀)).trans (by norm_num))
  have hh : 0 < h := Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith only [hγ₄])).ne))
  obtain ⟨hm, hL, hc⟩ := band_row_top_triple n g₀ h J k hJ hk hh.le hg₀
  have ht : ∃ t : ℕ, (threeScaleLadder n g₀ h J k)[t]? = some m ∧
      (threeScaleLadder n g₀ h J k)[t + 1]? = some L ∧
      (threeScaleLadder n g₀ h J k)[t + 2]? = some c := ⟨0, hm, hL, hc⟩
  obtain ⟨hnc, hspos, hsfin⟩ := threeScaleLadder_moment_pos_finite hh hg₁ hJ hc hist
  let s := (S c).toReal
  have hs : 0 < s := ENNReal.toReal_pos hspos.ne' hsfin.ne
  have hp0 : 0 ≤ p := by linarith
  have hCL : c < L := by
    dsimp only [c, L]
    linarith only [mul_pos (show (0 : ℤ) < J by omega) hh]
  have hLM : L < m := sub_lt_self _ hh
  have hml : m - L = h := by dsimp only [L]; omega
  have hlc : L - c = (J : ℤ) * h := by dsimp only [L, c]; ring
  have hmc : m - c ≤ 3 * (J : ℤ) * h := by
    dsimp only [c]
    rw [sub_sub_cancel]
    exact mul_le_mul_of_nonneg_right (by omega) hh.le
  let D (z z' y : Vec d) (ω : ℤ → ShellField d) :=
    let v := observationVector M n e' obs z' c y ω
    let a := topObservationA M n e' obs m L c z z' y ω
    vecNorm a ^ (p - 2) • a - vecNorm v ^ (p - 2) • v
  let R (z z' : Vec d) (ω : ℤ → ShellField d) :=
    latticeAverage z' n (c - 2) (fun y ↦
      vecDot (D z z' y ω) (matVecMul (sig z z' ω).transpose (observationVector M n e' obs z' c y ω)))
  let V (z z' : Vec d) (ω : ℤ → ShellField d) := ∑ i : Fin d, ∑ j : Fin d, sig z z' ω i j * H z' ω i j
  have hcell (a : Fin d → ℤ) (ha : a ∈ cellIndex d (L - 2) (m - 2))
      (b : Fin d → ℤ) (hb : b ∈ cellIndex d (c - 2) (L - 2)) :
      let z := triadicLatticePoint (L - 2) a
      let z' := z + triadicLatticePoint (c - 2) b
      Integrable (V z z') μ ∧ Integrable (R z z') μ ∧ |∫ ω, R z z' ω ∂μ| ≤ C * p * γ * s := by
    intro z z'
    have hz : z ∈ cube 0 (m - 2) := by
      change z ∈ (0 : Vec d) +ᵥ openCubeSet (originCube d (m - 2))
      rwa [zero_vadd]
    have hz' : z' ∈ cube z (L - 2) := Set.mem_vadd_set.2 ⟨_, hb, rfl⟩
    obtain ⟨_, _, hη, _, _, _, hZmass, _, _, _, _⟩ :=
      HA γ hγ ha' p hp ha₀ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist a ha b hb
    obtain ⟨_, hSigma, _, hWeight⟩ :=
      HS γ hγ hs' p hp hs₀ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk m L c ht a ha b hb
    have hV : Integrable (V z z') μ := band_row_integrable_observation_pairing
      M n c hnc e' z' obs p hp (sig z z') hSigma hη (Ks * Real.sqrt (2 * γ)) (by positivity)
      hs hZmass ((hWeight hist).1 2 (by norm_num) (by linarith))
    refine ⟨hV, ?_⟩
    obtain ⟨hLin, _, hNorm⟩ := HL γ hγ hl' p hp hl₀ M hM hR m L c hml.ge hlc.ge hmc z z' hz hz'
    let sl (l : ℤ) (ω : ℤ → ShellField d) := linearSlopeShell M m L c z z' l (ω l)
    let Ls (ω : ℤ → ShellField d) := twoLevelSigmaLin M m L c z z' ω
    let F (ω : ℤ → ShellField d) := latticeAverage z' n (c - 2) (fun y ↦
      vecDot (D z z' y ω) (matVecMul (sig z z' ω - Ls ω).transpose (observationVector M n e' obs z' c y ω)))
    let T (l : ℤ) (ω : ℤ → ShellField d) := latticeAverage z' n (c - 2) (fun y ↦
      vecDot (D z z' y ω) (matVecMul (sl l ω).transpose (observationVector M n e' obs z' c y ω)))
    let w (l : ℤ) := eLpNorm (fun ω ↦ matrixOperatorNorm (sl l ω)) 2 μ
    have hT (l : ℤ) (hl : l ∈ Finset.Ioc c m) : w l < ⊤ ∧ Integrable (T l) μ ∧
        |∫ ω, T l ω ∂μ| / s ≤ Kt * p * Real.sqrt γ * (w l).toReal :=
      HT γ hγ ht' p hp ht₀ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist a ha b hb l hl
    have hF : Integrable F μ ∧ |∫ ω, F ω ∂μ| / s ≤ Kn * p * γ :=
      HN γ hγ hn' p hp hn₀ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist a ha b hb
    have hsum : R z z' = fun ω ↦ F ω + ∑ l ∈ Finset.Ioc c m, T l ω := by
      funext ω
      have he : sig z z' ω = (sig z z' ω - Ls ω) + ∑ l ∈ Finset.Ioc c m, sl l ω := by
        rw [← hLin ω, sub_add_cancel]
      dsimp only [R, F, T]
      exact congrArg (fun A : Mat d ↦ latticeAverage z' n (c - 2) (fun y ↦
        vecDot (D z z' y ω) (matVecMul A.transpose (observationVector M n e' obs z' c y ω)))) he |>.trans
          (band_row_expand_slope_pairing (by omega) z' _ _ _ _ _)
    have hSumI : Integrable (fun ω ↦ ∑ l ∈ Finset.Ioc c m, T l ω) μ :=
      integrable_finsetSum _ fun l hl ↦ (hT l hl).2.1
    rw [hsum]
    refine ⟨hF.1.add hSumI, (div_le_iff₀ hs).1 ?_⟩
    rw [integral_add hF.1 hSumI, integral_finsetSum _ (fun l hl ↦ (hT l hl).2.1)]
    have hw : (∑ l ∈ Finset.Ioc c m, (w l).toReal) ≤ Kl * Real.sqrt (2 * γ) := by
      rw [← ENNReal.toReal_sum (fun l hl ↦ (hT l hl).1.ne)]
      have H' := hNorm 2 (by norm_num)
      rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at H'
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H').trans_eq (ENNReal.toReal_ofReal (by positivity))
    calc
      _ ≤ (|∫ ω, F ω ∂μ| + ∑ l ∈ Finset.Ioc c m, |∫ ω, T l ω ∂μ|) / s :=
        div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))) hs.le
      _ ≤ Kn * p * γ + Kt * p * Real.sqrt γ * ∑ l ∈ Finset.Ioc c m, (w l).toReal := by
        rw [add_div, Finset.sum_div, Finset.mul_sum]
        exact add_le_add hF.2 (Finset.sum_le_sum fun l hl ↦ (hT l hl).2.2)
      _ ≤ Kn * p * γ + Kt * p * Real.sqrt γ * (Kl * Real.sqrt (2 * γ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (by positivity))
      _ = C * p * γ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hh' : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ.le
        dsimp only [C]
        linear_combination Kt * p * Kl * Real.sqrt 2 * hh'
  let A (G : Vec d → Vec d → ℝ) :=
    latticeAverage 0 (L - 2) (m - 2) (fun z ↦ latticeAverage z (c - 2) (L - 2) (G z))
  let R₀ (ω : ℤ → ShellField d) := A (fun z z' ↦ R z z' ω)
  let V₀ (ω : ℤ → ShellField d) := A (fun z z' ↦ V z z' ω)
  have hR₀ : Integrable R₀ μ ∧ |∫ ω, R₀ ω ∂μ| ≤ C * p * γ * s :=
    band_row_integral_average_error hCL.le hLM.le R (C * p * γ * s)
      (fun a ha b hb ↦ (hcell a ha b hb).2)
  have hV₁ (a : Fin d → ℤ) (ha : a ∈ cellIndex d (L - 2) (m - 2)) :=
    Induction.integral_latticeAverage_growth (by omega : c - 2 ≤ L - 2)
      (triadicLatticePoint (L - 2) a) (V (triadicLatticePoint (L - 2) a))
      (fun b hb ↦ (hcell a ha b hb).1)
  have hV₀ : Integrable V₀ μ ∧ (∫ ω, V₀ ω ∂μ) = U := by
    obtain ⟨hI, he⟩ := Induction.integral_latticeAverage_growth (by omega : L - 2 ≤ m - 2) (0 : Vec d)
      (fun z ω ↦ latticeAverage z (c - 2) (L - 2) (fun z' ↦ V z z' ω))
      (by simpa only [zero_add] using fun a ha ↦ (hV₁ a ha).1)
    refine ⟨hI, he.trans ?_⟩
    classical
    have hf : (cellIndex d (L - 2) (m - 2)).Finite :=
      Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex (by omega)]; positivity)
    dsimp only [U]
    simp only [latticeAverage, finsum_mem_eq_finite_toFinset_sum _ hf, zero_add]
    refine congrArg (· / _) (Finset.sum_congr rfl fun a ha ↦ ?_)
    exact (hV₁ a (hf.mem_toFinset.1 ha)).2
  have hM : firstVariationIntegrand M n e' obs p m L c = fun ω ↦ p * (R₀ ω + V₀ ω) := by
    funext ω
    have hRead (z z' y : Vec d) :
      let a := topObservationA M n e' obs m L c z z' y ω
      let v := observationVector M n e' obs z' c y ω
      let w := matVecMul (sig z z' ω).transpose v
      vecNorm a ^ (p - 2) * vecDot a w =
        vecDot (D z z' y ω) w + vecDot (vecNorm v ^ (p - 2) • v) w := by
      have hsub (x y w : Vec d) : vecDot (x - y) w = vecDot x w - vecDot y w :=
        sub_dotProduct _ _ _
      have hsmul (b : ℝ) (x w : Vec d) : vecDot (b • x) w = b * vecDot x w :=
        smul_dotProduct _ _ _
      simp only [D, hsub, hsmul, sub_add_cancel]
    have hLocal (z z' : Vec d) : latticeAverage z' n (c - 2) (fun y ↦
        let a := topObservationA M n e' obs m L c z z' y ω
        let v := observationVector M n e' obs z' c y ω
        vecNorm a ^ (p - 2) * vecDot a (matVecMul (sig z z' ω).transpose v)) =
        R z z' ω + V z z' ω := by
      calc
        _ = latticeAverage z' n (c - 2) (fun y ↦
            let v := observationVector M n e' obs z' c y ω
            let w := matVecMul (sig z z' ω).transpose v
            vecDot (D z z' y ω) w + vecDot (vecNorm v ^ (p - 2) • v) w) :=
          congrArg (latticeAverage z' n (c - 2)) (funext (hRead z z'))
        _ = _ := by
          rw [tilt_latticeAverage_add (by omega : n ≤ c - 2),
            ← band_row_observation_pairing_eq_latticeAverage M n c hnc e' z' obs p ω]
    change p * A (fun z z' ↦ latticeAverage z' n (c - 2) (fun y ↦
      let a := topObservationA M n e' obs m L c z z' y ω
      let v := observationVector M n e' obs z' c y ω
      vecNorm a ^ (p - 2) * vecDot a (matVecMul (sig z z' ω).transpose v))) = _
    simp_rw [hLocal]
    simp only [A, R₀, V₀, tilt_latticeAverage_add (by omega : c - 2 ≤ L - 2),
      tilt_latticeAverage_add (by omega : L - 2 ≤ m - 2)]
  refine ⟨hM ▸ (hR₀.1.add hV₀.1).const_mul p, ?_⟩
  rw [firstVariation, hM, integral_const_mul, integral_add hR₀.1 hV₀.1, hV₀.2,
    show p * ((∫ ω, R₀ ω ∂μ) + U) - p * U = p * (∫ ω, R₀ ω ∂μ) by ring,
    abs_mul, abs_of_nonneg hp0]
  exact (div_le_iff₀ hs).2 (by
    calc
      _ ≤ p * (C * p * γ * s) := mul_le_mul_of_nonneg_left hR₀.2 hp0
      _ = _ := by ring)

end AZCondensed.Slopes
