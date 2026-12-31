module

public import AZCondensed.Slopes.BandRowA2.Deletion
public import AZCondensed.Slopes.BandRowA2.MatrixReplacement
public import AZCondensed.Slopes.BandRowA2.ReplacementSupport
public import AZCondensed.Slopes.SecondRemainder.Tilt
public import AZCondensed.Slopes.Conditional2.ShellAlgebra
public import AZCondensed.Frozen.Defs.twoLevelSigmaLin
public import AZCondensed.Frozen.Defs.twoLevelSigma
import AZCondensed.Slopes.Conditional2.Shells
import AZCondensed.Assembly.TwoLevel.FreshShells
import AZCondensed.Fresh.AppShell.OneShell
import AZCondensed.Fresh.AppShell.ValueMoments
import AZCondensed.Local.ShellA2.Size
import AZCondensed.Slopes.BandRowA2.CenteredShell
import AZCondensed.Slopes.BandRowA2.ShellFactors
import AZCondensed.Slopes.BandRowA2.SlopeStatistics
import AZCondensed.Slopes.BandRowB.MatrixComparison
import AZCondensed.Slopes.Conditional.Density
import AZCondensed.Induction.Step2.ObservationMoment
import AZCondensed.Induction.Step.FiniteAverages
import AZCondensed.Slopes.Tilt.QuadraticMoment
import Mathlib.Probability.Independence.Integration
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.TwoLevel.StartupB.Measurable
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! The weighted matrix replacement estimate on the first band triple. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ} [NeZero d]

private theorem band_row_local_exponent {γ p h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (hp : 0 ≤ p)
    (hpr : p ^ 2 * γ * h ≤ 1) : p ≤ (γ * h) ^ (-1 / 2 : ℝ) := by
  have ht := mul_pos hγ hh
  have hs : 0 < Real.sqrt (γ * h) := Real.sqrt_pos.2 ht
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow,
    ← one_div, le_div_iff₀ hs]
  apply (sq_le_sq₀ (mul_nonneg hp hs.le) zero_le_one).1
  rw [mul_pow, Real.sq_sqrt ht.le, one_pow, ← mul_assoc]
  exact hpr

section

variable (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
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

include hd hJ hcstar e_slopes_matrix_norm l_obs in
/-- The probability and fresh-product bounds on the first band triple. -/
theorem first_band_fresh_data_of_inputs :
    ∃ C₀ K D γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < K ∧ 0 < D ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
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
    ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let P := topFreshProduct M z z' m L c
    let μ := M.P.toMeasure
    let Z := observationTilt M n e' obs p z' c
    n + 2 ≤ c ∧ 0 < (S c).toReal ∧
    (∀ j ∈ cellIndex d n (c - 2),
      Measurable (observationVector M n e' obs z' c (z' + triadicLatticePoint n j))) ∧
    Measurable Z ∧ Measurable[sigmaLE M c] Z ∧ Integrable Z μ ∧
    (∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ) = 1 ∧
    Indep (MeasurableSpace.comap Z inferInstance) (Cutoff.shellIndexSigma (Set.Ioi c)) μ ∧
    (∀ (I : Set ℤ) (a' : (ℤ → ShellField d) → ℤ → ShellField d),
      (∀ j ∈ Finset.Ioc c m, Measurable[Cutoff.shellIndexSigma I] (fun ω ↦ a' ω j)) →
      Measurable[Cutoff.shellIndexSigma I] (fun ω ↦ P (a' ω))) ∧
    (∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      eLpNorm (fun ω ↦ matrixOperatorNorm (P ω - 1)) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (K * Real.sqrt (q * γ * h)) ∧
      K * Real.sqrt (q * γ * h) ≤ K * Real.sqrt q / p) ∧
    ∀ l ∈ Finset.Ioc c m, ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      eLpNorm (fun ω ↦ matrixOperatorNorm (P ω - topFreshProductDeleteShell M z z' m L c l ω))
        (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (D * Real.sqrt (q * γ)) := by
  obtain ⟨C₀, hC₀, D, γd, hD, hγd, hγd₀, HD⟩ :=
    topFreshProduct_deletion_estimate_of_inputs J hJ cstar hcstar
      Assembly.TwoLevel.fresh_tensor_eq_sum_one_shell_tensor one_shell_tensor_spec
      eLpNorm_one_shell_tensor_le (Local.sigmaBar_comparison_on_local_gap d hd J cstar hcstar)
      e_slopes_matrix_norm
  obtain ⟨K, γm, hK, hγm, HM⟩ := e_slopes_matrix_norm
  have hC₀₂ : (256 : ℝ) ≤ C₀ := (le_max_left _ _).trans hC₀
  have hC₀₁ : C₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hC₀₂])
  have hquarter : C₀⁻¹ ≤ (1 : ℝ) / 4 := (inv_anti₀ (by norm_num) hC₀₂).trans (by norm_num)
  refine ⟨C₀, K, D, min γd γm, hC₀, hK, hD, lt_min hγd hγm, (min_le_left _ _).trans hγd₀, ?_⟩
  intro γ hγ hγle p hp hpr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk h S hhist m L c a ha b hb z z' P μ Z
  have hγd' := hγle.trans (min_le_left _ _)
  have hγm' := hγle.trans (min_le_right _ _)
  have hγ₄ : γ ≤ 1 / 4 := (hγd'.trans hγd₀).trans hquarter
  have hp0 : 0 < p := by linarith
  have hh : 0 < h := Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith only [hγ₄])).ne))
  have hhR : 0 < (h : ℝ) := Int.cast_pos.2 hh
  have hlarge : p ^ 2 * γ * (h : ℝ) ≤ 1 := hpr.trans hC₀₁
  obtain ⟨htop, hmid, hfine⟩ := band_row_top_triple n g₀ h J k hJ hk hh.le hg₀
  have ht : ∃ t : ℕ, (threeScaleLadder n g₀ h J k)[t]? = some m ∧
      (threeScaleLadder n g₀ h J k)[t + 1]? = some L ∧
      (threeScaleLadder n g₀ h J k)[t + 2]? = some c := ⟨0, htop, hmid, hfine⟩
  have hcL : c ≤ L := by
    dsimp only [c, L]
    linarith only [mul_nonneg (show (0 : ℤ) ≤ J by positivity) hh.le]
  have hLm : L ≤ m := sub_le_self _ hh.le
  have hnc : n + 2 ≤ c := by
    dsimp only [c, m, ladderScale]
    linarith only [hg₀, mul_nonneg (show 0 ≤ (k : ℤ) - ((J : ℤ) + 1) by omega) hh.le]
  have hz : z ∈ cube 0 (m - 2) := by
    change z ∈ (0 : Vec d) +ᵥ openCubeSet (originCube d (m - 2))
    rwa [zero_vadd]
  obtain ⟨hz', _, ⟨b', hb'⟩⟩ := band_grid_interior (by omega : c - 2 ≤ L - 2)
    (by omega : L - 2 ≤ m - 2) ha hb
  have hη (j : Fin d → ℤ) (hj : j ∈ cellIndex d n (c - 2)) :
      Measurable (observationVector M n e' obs z' c (z' + triadicLatticePoint n j)) :=
    TwoLevel.measurable_startup_observation_of_inner M n c z' _ e' obs hnc
      (Set.mem_vadd_set.2 ⟨_, hj, rfl⟩) he'
  have hZm : Measurable Z := by
    classical
    have hc : (cellIndex d n (c - 2)).Finite :=
      Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex (by omega)]; positivity)
    change Measurable (fun ω : ℤ → ShellField d ↦ latticeAverage z' n (c - 2)
      (fun y ↦ vecNorm (observationVector M n e' obs z' c y ω) ^ p) / (S c).toReal)
    simp only [latticeAverage, finsum_mem_eq_finite_toFinset_sum _ hc]
    refine ((Finset.measurable_sum hc.toFinset fun j hj ↦ ?_).div_const _).div_const _
    exact (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable.comp
      (hη j (hc.mem_toFinset.1 hj))).pow_const p)
  have htilt := observationTilt_normalization_of_inputs
    (fun _ _ _ N hN hRN n' m' hn' p' hp' hr' v hv ob idx ↦
      Induction.observationMoment_eq_at_lattice_center N hN hRN n' m' hn' p' hp' hr' v hv ob idx)
    l_obs J k hJ hk γ cstar hγ hγ₄ M hM hR n g₀ hg₀ hg₁ p hp
    (band_row_local_exponent hγ hhR hp0.le hlarge) e' he' obs m L c ht b' hhist
  have htilt' : 0 < S c ∧ S c < ⊤ ∧ (∀ ω, 0 ≤ Z ω) ∧ Measurable[sigmaLE M c] Z ∧
      Integrable Z μ ∧ (∫ ω, Z ω ∂μ) = 1 ∧
      Indep (MeasurableSpace.comap Z inferInstance) (Cutoff.shellIndexSigma (Set.Ioi c)) μ := by
    have H : 0 < S c ∧ S c < ⊤ ∧
        (∀ ω, 0 ≤ observationTilt M n e' obs p (triadicLatticePoint (c - 2) b') c ω) ∧
        Measurable[sigmaLE M c] (observationTilt M n e' obs p (triadicLatticePoint (c - 2) b') c) ∧
        Integrable (observationTilt M n e' obs p (triadicLatticePoint (c - 2) b') c) μ ∧
        (∫ ω, observationTilt M n e' obs p (triadicLatticePoint (c - 2) b') c ω ∂μ) = 1 ∧
        Indep (MeasurableSpace.comap (observationTilt M n e' obs p (triadicLatticePoint (c - 2) b') c)
          inferInstance) (Cutoff.shellIndexSigma (Set.Ioi c)) μ := htilt
    rw [hb'] at H
    exact H
  obtain ⟨hpos, hfin, hnZ, hZσ, hZi, hZE, hZind⟩ := htilt' 
  have hZmass : (∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hZi (.of_forall hnZ), hZE, ENNReal.ofReal_one]
  obtain ⟨_, _, Happ⟩ := one_shell_tensor_spec (d := d)
  obtain ⟨A, _, HA⟩ := eLpNorm_one_shell_tensor_le (d := d)
  have hav (x y : Vec d) (u v : ℤ) (hv : v ≤ u) (hy : y ∈ cube x (u - 2)) :
      Measurable (fun j : ShellField d ↦ volumeAverageMat (cube y (v - 2)) (oneShellTensor x u j)) :=
    (deletion_single_average M x y u v u hv hy 1 le_rfl A γ
      (Happ γ cstar M hM hR x u u le_rfl).1
      (fun t ↦ ((Happ γ cstar M hM hR x u u le_rfl).2.1 t).1)
      (fun t ht ↦ (HA γ cstar M hM hR x u u le_rfl t ht 1 le_rfl).2)).1
  have hF (I : Set ℤ) (a' : (ℤ → ShellField d) → ℤ → ShellField d)
      (ha' : ∀ j ∈ Finset.Ioc c m, Measurable[Cutoff.shellIndexSigma I] (fun ω ↦ a' ω j)) :
      Measurable[Cutoff.shellIndexSigma I] (fun ω ↦ topFreshProduct M z z' m L c (a' ω)) :=
    band_row_top_product_measurable M z z' m L c hcL hLm hz hz' _ a' ha'
      (hav 0 z m L hLm hz) (hav z z' L c hcL hz') (fun x u g ω ↦ (Assembly.TwoLevel.fresh_tensor_eq_sum_one_shell_tensor M x u g ω).1)
  have hPq (q : ℝ) (hq : 1 ≤ q) (hqp : q ≤ 4 * p) :
      eLpNorm (fun ω ↦ matrixOperatorNorm (P ω - 1)) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (K * Real.sqrt (q * γ * h)) ∧
        K * Real.sqrt (q * γ * h) ≤ K * Real.sqrt q / p := by
    obtain ⟨H, H'⟩ := HM C₀ hC₀ γ hγ hγm' (hγd'.trans hγd₀) p hp hpr M hM hR
      n g₀ hg₀ hg₁ k hk 0 m L c htop hmid hfine a ha b hb q hq hqp
    have h₀ : ∀ ω, (1 + (freshPairMatrix M z z' L c ω - 1)) * freshPairMatrix M 0 z m L ω = P ω := by
      intro ω
      rw [add_comm, sub_add_cancel]
      rfl
    let r := ENNReal.ofReal q
    change eLpNorm (fun ω ↦ matrixOperatorNorm (freshPairMatrix M z z' L c ω - 1)) r μ +
      eLpNorm (fun ω ↦ matrixOperatorNorm (freshPairMatrix M 0 z m L ω - 1)) r μ +
      eLpNorm (fun ω ↦ matrixOperatorNorm ((1 + (freshPairMatrix M z z' L c ω - 1)) *
        freshPairMatrix M 0 z m L ω - 1)) r μ ≤ _ at H
    simp only [h₀] at H
    have hnon : 0 ≤ eLpNorm (fun ω ↦ matrixOperatorNorm
        (freshPairMatrix M z z' L c ω - 1)) r μ + eLpNorm (fun ω ↦ matrixOperatorNorm
        (freshPairMatrix M 0 z m L ω - 1)) r μ := zero_le
    exact ⟨(le_add_of_nonneg_left hnon).trans H, H'⟩
  refine ⟨hnc, ENNReal.toReal_pos hpos.ne' hfin.ne, hη, hZm, hZσ, hZi, hZmass, hZind, hF, hPq, ?_⟩
  intro l hl q hq hqp
  exact (HD γ hγ hγd' p hp hpr M hM hR n g₀ hg₀ hg₁ k hk a ha b hb l
    (Finset.mem_Ioc.1 hl).1 (Finset.mem_Ioc.1 hl).2).2 q hq hqp

include hd hJ hcstar e_slopes_matrix_norm l_obs in
/-- Proposition 8.4 (matrix removal). Replacing the fresh product in the signed first variation
costs its sixth moment difference times the weighted second moment of the test matrix.
The bound is extended-valued and guarantees integrability when finite. -/
theorem first_band_matrix_replacement_of_inputs :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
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
    ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let P := topFreshProduct M z z' m L c
    let μ := M.P.toMeasure
    let Z := observationTilt M n e' obs p z' c
    ∀ (Q Θ : (ℤ → ShellField d) → Mat d), AEMeasurable Θ μ →
    (Q = (fun _ ↦ 1) ∨ Q = P ∨
      ∃ l ∈ Finset.Ioc c m, Q = topFreshProductDeleteShell M z z' m L c l) →
    let F (ω : ℤ → ShellField d) := latticeAverage z' n (c - 2) (fun y ↦
      let v := observationVector M n e' obs z' c y ω
      let a := topObservationA M n e' obs m L c z z' y ω
      let b := matVecMul (Q ω).transpose v
      vecDot (vecNorm a ^ (p - 2) • a - vecNorm b ^ (p - 2) • b) (matVecMul (Θ ω).transpose v))
    let W := ENNReal.ofReal (C * p) *
      (eLpNorm (fun ω ↦ matrixOperatorNorm (P ω - Q ω)) 6 μ *
        (∫⁻ ω, ENNReal.ofReal (Z ω) *
          (ENNReal.ofReal (matrixOperatorNorm (Θ ω))) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ))
    ENNReal.ofReal (|∫ ω, F ω ∂μ| / (S c).toReal) ≤ W ∧
      (W < ⊤ → Integrable F μ) := by
  obtain ⟨C₀, K, D, γ₀, hC₀, hK, hD, hγ₀, hγ₀₀, HD⟩ :=
    first_band_fresh_data_of_inputs hd J hJ cstar hcstar e_slopes_matrix_norm l_obs
  obtain ⟨B, hB, HB⟩ := exists_band_row_radial_power_bound (K + max K D) (by positivity)
  refine ⟨C₀, B, γ₀, hC₀, hB, hγ₀, hγ₀₀, ?_⟩
  intro γ hγ hγle p hp hpr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk h S hhist m L c a ha b hb z z' P μ Z Q Θ hΘ hQ F W
  obtain ⟨hnc, hS, hη, hZm, _, _, hZmass, hZind, hF, hPq', hDl⟩ :=
    HD γ hγ hγle p hp hpr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hhist a ha b hb
  have hp0 : 0 < p := by linarith
  have hC₀₂ : (256 : ℝ) ≤ C₀ := (le_max_left _ _).trans hC₀
  have hC₀₁ : C₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hC₀₂])
  have hγ₄ : γ ≤ 1 / 4 := hγle.trans (hγ₀₀.trans
    ((inv_anti₀ (by norm_num) hC₀₂).trans (by norm_num)))
  have hh : 0 < h := Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith only [hγ₄])).ne))
  have hh₁ : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hlarge : p ^ 2 * γ * (h : ℝ) ≤ 1 := hpr.trans hC₀₁
  have hroot : p * Real.sqrt γ ≤ 1 := by
    apply (sq_le_sq₀ (mul_nonneg hp0.le (Real.sqrt_nonneg _)) zero_le_one).1
    rw [mul_pow, Real.sq_sqrt hγ.le, one_pow]
    exact (le_mul_of_one_le_right (by positivity) hh₁).trans hlarge
  have hPq (q : ℝ) (hq : 1 ≤ q) (hqp : q ≤ 4 * p) :
      eLpNorm (fun ω ↦ matrixOperatorNorm (P ω - 1)) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (K * Real.sqrt q / p) :=
    (hPq' q hq hqp).1.trans (ENNReal.ofReal_le_ofReal (hPq' q hq hqp).2)
  have hPσ : Measurable[Cutoff.shellIndexSigma (Set.Ioi c)] P :=
    hF _ id fun j hj ↦ Cutoff.measurable_shellCoordinate_shellIndexSigma (Finset.mem_Ioc.1 hj).1
  have hDm : Measurable[Cutoff.shellIndexSigma (Set.Ioi c)] Q ∧
      ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
        eLpNorm (fun ω ↦ matrixOperatorNorm (P ω - Q ω)) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (max K D * Real.sqrt q / p) := by
    rcases hQ with rfl | rfl | ⟨l, hl, rfl⟩
    · exact ⟨measurable_const, fun q hq hqp ↦ (hPq q hq hqp).trans
        (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))⟩
    · refine ⟨hPσ, fun q _ _ ↦ ?_⟩
      have hzero : (fun ω ↦ matrixOperatorNorm (P ω - P ω)) = (0 : (ℤ → ShellField d) → ℝ) :=
        funext fun ω ↦ by simp only [sub_self, matrixOperatorNorm_zero, Pi.zero_apply]
      rw [hzero, eLpNorm_zero]
      exact zero_le
    · refine ⟨hF _ (fun ω ↦ Function.update ω l (ShellField.zero d)) fun j hj ↦
        band_row_update_coordinate_measurable l j _ (fun _ ↦ (Finset.mem_Ioc.1 hj).1), ?_⟩
      intro q hq hqp
      refine (hDl l hl q hq hqp).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.sqrt_mul (by linarith : 0 ≤ q)]
      calc
        _ = (D * Real.sqrt q) * Real.sqrt γ := (mul_assoc _ _ _).symm
        _ ≤ (D * Real.sqrt q) * (1 / p) := by
          refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hp0).2 ?_) (by positivity)
          rw [mul_comm]
          exact hroot
        _ ≤ _ := by
          rw [mul_one_div]
          gcongr
          exact le_max_right _ _
  let Y : (ℤ → ShellField d) → ℝ := fun ω ↦ matrixOperatorNorm (P ω - 1)
  let E : (ℤ → ShellField d) → ℝ := fun ω ↦ matrixOperatorNorm (P ω - Q ω)
  have hYσ : Measurable[Cutoff.shellIndexSigma (Set.Ioi c)] Y :=
    ShellField.continuous_matrixOperatorNorm.measurable.comp (hPσ.sub_const 1)
  have hEσ : Measurable[Cutoff.shellIndexSigma (Set.Ioi c)] E := by
    apply ShellField.continuous_matrixOperatorNorm.measurable.comp
    let _ := Cutoff.shellIndexSigma (d := d) (Set.Ioi c)
    refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
    change Measurable (fun ω ↦ P ω i j - Q ω i j)
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hPσ)).sub
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hDm.1))
  have hσ := Cutoff.shellIndexSigma_le_borel (d := d) (Set.Ioi c)
  have hY : Measurable Y := hYσ.mono hσ le_rfl
  have hE : Measurable E := hEσ.mono hσ le_rfl
  have hX : eLpNorm (fun ω ↦ (1 + Y ω + E ω) ^ (p - 2)) 3 μ ≤ ENNReal.ofReal B := by
    have hm (q : ℝ) (hq : 1 ≤ q) (hqp : q ≤ 4 * p) :
        eLpNorm (Y + E) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal ((K + max K D) * Real.sqrt q / p) := by
      refine (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hq)).trans ?_
      refine (add_le_add (hPq q hq hqp) (hDm.2 q hq hqp)).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have H := HB μ p hp (Y + E) (hY.add hE)
      (fun ω ↦ add_nonneg (matrixOperatorNorm_nonneg _) (matrixOperatorNorm_nonneg _)) hm
    simpa only [Pi.add_apply, ← add_assoc] using H
  let Z₀ := fun ω ↦ ENNReal.ofReal (Z ω)
  have hInd {X : (ℤ → ShellField d) → ℝ} (hX : Measurable[Cutoff.shellIndexSigma (Set.Ioi c)] X) : IndepFun Z₀ X μ := by
    have hz₀ : Measurable[MeasurableSpace.comap Z inferInstance] Z₀ :=
      (measurable_iff_comap_le.2 le_rfl : Measurable[MeasurableSpace.comap Z inferInstance] Z).ennreal_ofReal
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hZind hz₀.comap_le) hX.comap_le
  let Θ' := hΘ.mk Θ
  let F' (ω : ℤ → ShellField d) := latticeAverage z' n (c - 2) (fun y ↦
    let v := observationVector M n e' obs z' c y ω
    let a := topObservationA M n e' obs m L c z z' y ω
    let b := matVecMul (Q ω).transpose v
    vecDot (vecNorm a ^ (p - 2) • a - vecNorm b ^ (p - 2) • b) (matVecMul (Θ' ω).transpose v))
  have hΘn := ShellField.continuous_matrixOperatorNorm.measurable.comp hΘ.measurable_mk
  have hFm := band_row_replacementAverage_aemeasurable M n e' obs p z z' m L c hnc Q Θ'
    (hPσ.mono hσ le_rfl).aemeasurable (hDm.1.mono hσ le_rfl).aemeasurable hΘ.measurable_mk.aemeasurable
    (fun j hj ↦ (hη j hj).aemeasurable)
  have H := band_row_matrix_replacement_le M n e' obs p hp z z' m L c hnc Q Θ' B hS
    hZm.ennreal_ofReal hZmass ((hY.const_add 1).add hE) hE hΘn hFm.aestronglyMeasurable
    (hInd ((hYσ.const_add 1).add hEσ)) (hInd hEσ) hX
  have hw := band_row_weighted_norm_two (μ := μ) hΘn hZm (fun _ ↦ matrixOperatorNorm_nonneg _)
  let E₀ := ENNReal.ofReal (p * B) * (eLpNorm E 6 μ *
    eLpNorm (fun ω ↦ matrixOperatorNorm (Θ' ω)) 2 (μ.withDensity Z₀))
  change ENNReal.ofReal (|∫ ω, F' ω ∂μ| / (S c).toReal) ≤ E₀ ∧
    (E₀ < ⊤ → Integrable F' μ) at H
  have he : E₀ = W := by
    have hz : (∫⁻ ω, ENNReal.ofReal (Z ω) * (ENNReal.ofReal (matrixOperatorNorm (Θ' ω))) ^ (2 : ℝ) ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (Z ω) * (ENNReal.ofReal (matrixOperatorNorm (Θ ω))) ^ (2 : ℝ) ∂μ :=
      lintegral_congr_ae (hΘ.ae_eq_mk.mono fun ω hω ↦ by
        change Θ ω = Θ' ω at hω
        exact congrArg (fun A ↦ ENNReal.ofReal (Z ω) *
          (ENNReal.ofReal (matrixOperatorNorm A)) ^ (2 : ℝ)) hω.symm)
    have hn := hw.trans (congrArg (fun t : ℝ≥0∞ ↦ t ^ (1 / 2 : ℝ)) hz)
    exact (congrArg (fun t ↦ ENNReal.ofReal (p * B) * (eLpNorm E 6 μ * t)) hn).trans
      (congrArg (fun t : ℝ ↦ ENNReal.ofReal t * _) (mul_comm p B))
  have hf : F =ᵐ[μ] F' := hΘ.ae_eq_mk.mono fun ω hω ↦ by
    change Θ ω = Θ' ω at hω
    dsimp only [F, F']
    rw [hω]
  refine ⟨?_, fun hn ↦ (H.2 (by rwa [he])).congr hf.symm⟩
  rw [integral_congr_ae hf, ← he]
  exact H.1

include hd hJ hcstar e_slopes_matrix_norm l_obs in
/-- Proposition 8.4 (centered deletion). Replacing the fresh product by the identity or deleting the
contributing shell makes the expected signed readout of that shell zero. -/
theorem first_band_centered_deletion_of_inputs :
    ∃ C₀ γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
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
    ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let μ := M.P.toMeasure
    ∀ l ∈ Finset.Ioc c m, ∀ j ∈ cellIndex d n (c - 2),
    ∀ Q : (ℤ → ShellField d) → Mat d,
    (Q = (fun _ ↦ 1) ∨ Q = topFreshProductDeleteShell M z z' m L c l) →
    let Sl := linearSlopeShell M m L c z z' l
    let v := observationVector M n e' obs z' c (z' + triadicLatticePoint n j)
    let F (ω : ℤ → ShellField d) :=
      let b := matVecMul (Q ω).transpose (v ω)
      vecDot (vecNorm b ^ (p - 2) • b) (matVecMul (Sl (ω l)).transpose (v ω))
    Integrable F μ ∧ (∫ ω, F ω ∂μ) = 0 := by
  obtain ⟨C₀, K, D, γ₀, hC₀, _, _, hγ₀, hγ₀₀, HD⟩ :=
    first_band_fresh_data_of_inputs hd J hJ cstar hcstar e_slopes_matrix_norm l_obs
  refine ⟨C₀, γ₀, hC₀, hγ₀, hγ₀₀, ?_⟩
  intro γ hγ hγle p hp hr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk h S hist m L c a ha b hb z z' μ l hl j hj Q hQ Sl v F
  obtain ⟨hnc, hS, hη, _, _, hZi, _, _, hF, hPq, hDq⟩ :=
    HD γ hγ hγle p hp hr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist a ha b hb
  have hC₀₂ : (256 : ℝ) ≤ C₀ := (le_max_left _ _).trans hC₀
  have hγ₄ : γ ≤ 1 / 4 := hγle.trans (hγ₀₀.trans
    ((inv_anti₀ (by norm_num) hC₀₂).trans (by norm_num)))
  have hh : 0 < h := Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith only [hγ₄])).ne))
  have hLm : L < m := sub_lt_self _ hh
  have hcL : c < L := by
    dsimp only [c, L]
    linarith only [mul_pos (show (0 : ℤ) < J by omega) hh]
  have hz : z ∈ cube 0 (m - 2) := by
    change z ∈ (0 : Vec d) +ᵥ openCubeSet (originCube d (m - 2))
    rwa [zero_vadd]
  obtain ⟨hz', _, ⟨b', hb'⟩⟩ := band_grid_interior (by omega : c - 2 ≤ L - 2)
    (by omega : L - 2 ≤ m - 2) ha hb
  obtain ⟨hSm, hSI, hS₀⟩ := (linearSlope_shell_decomposition_of_inputs
    Assembly.TwoLevel.fresh_tensor_eq_sum_one_shell_tensor M hM hR hcL hLm z z' hz hz').2 l hl
  have hv : Measurable v := hη j hj
  have hvσ : Measurable[sigmaLE M c] v := by
    have H := band_row_observation_measurable_sigmaLE M n c hnc e' he' obs b' j hj
    change Measurable[sigmaLE M c] (observationVector M n e' obs
      (triadicLatticePoint (c - 2) b') c (triadicLatticePoint (c - 2) b' + triadicLatticePoint n j)) at H
    rwa [hb'] at H
  have hIv := band_row_integrable_readout_power M n c hnc e' z' obs p j hj hS hv hZi
  let P := topFreshProduct M z z' m L c
  have hP : MemLp (fun ω ↦ matrixOperatorNorm (P ω - 1)) (ENNReal.ofReal (p - 1)) μ :=
    ((hPq _ (by linarith) (by linarith)).1).trans_lt ENNReal.ofReal_lt_top
  have hQm : Measurable[Cutoff.shellIndexSigma (Set.Ioi c \ {l})] Q ∧
      MemLp (fun ω ↦ matrixOperatorNorm (P ω - Q ω)) (ENNReal.ofReal (p - 1)) μ := by
    rcases hQ with rfl | rfl
    · exact ⟨measurable_const, hP⟩
    · exact ⟨hF _ (fun ω ↦ Function.update ω l (ShellField.zero d)) (fun k' hk' ↦
        band_row_update_coordinate_measurable l k' _ (fun hne ↦
          ⟨(Finset.mem_Ioc.1 hk').1, hne⟩)),
      (hDq l hl _ (by linarith) (by linarith)).trans_lt ENNReal.ofReal_lt_top⟩
  have hIQ := band_row_integrable_matrix_power (by linarith : 0 < p - 1)
    (hQm.1.mono (Cutoff.shellIndexSigma_le_borel _) le_rfl) hP hQm.2
  exact band_row_cancel_single_shell M p hp (Finset.mem_Ioc.1 hl).1 hQm.1 hvσ hv hIQ hIv Sl hSm hSI hS₀


include hd hJ hcstar e_slopes_matrix_norm l_obs in
/-- Equation (8.33). The shell-deletion cancellations give the small signed error from replacing the
fresh product in the pairing with one shell of the linear slope. -/
theorem first_band_shell_replacement_of_inputs :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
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
    ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let μ := M.P.toMeasure
    ∀ l ∈ Finset.Ioc c m,
    let Sl (ω : ℤ → ShellField d) := linearSlopeShell M m L c z z' l (ω l)
    let F (ω : ℤ → ShellField d) := latticeAverage z' n (c - 2) (fun y ↦
      let v := observationVector M n e' obs z' c y ω
      let a := topObservationA M n e' obs m L c z z' y ω
      vecDot (vecNorm a ^ (p - 2) • a - vecNorm v ^ (p - 2) • v) (matVecMul (Sl ω).transpose v))
    let σ := eLpNorm (fun ω ↦ matrixOperatorNorm (Sl ω)) 2 μ
    σ < ⊤ ∧ Integrable F μ ∧ |∫ ω, F ω ∂μ| / (S c).toReal ≤ C * p * Real.sqrt γ * σ.toReal := by
  obtain ⟨Ca, _, D, γa, hCa₀, _, hD, hγa, _, HA⟩ :=
    first_band_fresh_data_of_inputs hd J hJ cstar hcstar e_slopes_matrix_norm l_obs
  obtain ⟨Cr, B, γr, hCr, hB, hγr, _, HR⟩ :=
    first_band_matrix_replacement_of_inputs hd J hJ cstar hcstar e_slopes_matrix_norm l_obs
  obtain ⟨Cc, γc, hCc₀, hγc, _, HC⟩ :=
    first_band_centered_deletion_of_inputs hd J hJ cstar hcstar e_slopes_matrix_norm l_obs
  obtain ⟨_, _, Cl, hCl₀, γl, hγl, _, HL⟩ := linearSlope_shell_moments_of_inputs
    Assembly.TwoLevel.fresh_tensor_eq_sum_one_shell_tensor hd J hJ cstar hcstar
  let C₀ := max Cr (max Ca (max Cc Cl))
  have hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀ := hCr.trans (le_max_left _ _)
  have hCa : Ca ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hCr' : Cr ≤ C₀ := le_max_left _ _
  have hCc : Cc ≤ C₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCl : Cl ≤ C₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let C := B * D * Real.sqrt 6
  let γ₀ := min (min γa γr) (min (min γc γl) C₀⁻¹)
  have hC₀p : 0 < C₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 256)
    ((le_max_left _ _).trans hC₀)
  have hγ₀ : 0 < γ₀ := lt_min (lt_min hγa hγr) (lt_min (lt_min hγc hγl) (inv_pos.mpr hC₀p))
  refine ⟨C₀, C, γ₀, hC₀, by positivity, hγ₀, (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro γ hγ hγle p hp hr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk h S hist m L c a ha b hb z z' μ l hl Sl F σ
  have Ha : γ ≤ γa := hγle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have Hr : γ ≤ γr := hγle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have Hc : γ ≤ γc := hγle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have Hℓ : γ ≤ γl := hγle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hpr (C' : ℝ) (hC'₀ : max 256 (3 * (J : ℝ)) ≤ C') (hC' : C' ≤ C₀) :
      p ^ 2 * γ * ↑(blockLength γ) ≤ C'⁻¹ :=
    hr.trans (inv_anti₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 256)
      ((le_max_left _ _).trans hC'₀)) hC')
  have hγ₄ : γ ≤ 1 / 4 := hγle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((inv_anti₀ (by norm_num) ((le_max_left _ _).trans hC₀)).trans (by norm_num))))
  have hh : 0 < h := Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith only [hγ₄])).ne))
  have hLm : L < m := sub_lt_self _ hh
  have hcL : c < L := by
    dsimp only [c, L]
    linarith only [mul_pos (show (0 : ℤ) < J by omega) hh]
  have hml : m - L = h := by dsimp only [L]; omega
  have hlc : L - c = (J : ℤ) * h := by dsimp only [L, c]; ring
  have hmc : m - c ≤ 3 * (J : ℤ) * h := by
    dsimp only [c]
    rw [sub_sub_cancel]
    exact mul_le_mul_of_nonneg_right (by omega) hh.le
  have hz : z ∈ cube 0 (m - 2) := by
    change z ∈ (0 : Vec d) +ᵥ openCubeSet (originCube d (m - 2))
    rwa [zero_vadd]
  have hz' : z' ∈ cube z (L - 2) := Set.mem_vadd_set.2 ⟨_, hb, rfl⟩
  obtain ⟨_, hlin, hsum⟩ := HL γ hγ Hℓ p hp (hpr Cl hCl₀ hCl) M hM hR m L c
    hml.ge hlc.ge hmc z z' hz hz'
  let w (r : ℤ) := eLpNorm (fun ω : ℤ → ShellField d ↦
    matrixOperatorNorm (linearSlopeShell M m L c z z' r (ω r))) 2 μ
  have hσ : σ < ⊤ := by
    have H := hsum 2 (by norm_num)
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at H
    have hfin : (∑ r ∈ Finset.Ioc c m, w r) < ⊤ :=
      H.trans_lt ENNReal.ofReal_lt_top
    have hle : w l ≤ ∑ r ∈ Finset.Ioc c m, w r := Finset.single_le_sum (fun r _ ↦ zero_le (a := w r)) hl
    exact hle.trans_lt hfin
  obtain ⟨hnc, hS, _, hZm, hZσ, _, hZmass, _, _, _, hDq⟩ :=
    HA γ hγ Ha p hp (hpr Ca hCa₀ hCa) M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist a ha b hb
  let Z := observationTilt M n e' obs p z' c
  let T (ω : ℤ → ShellField d) := matrixOperatorNorm (Sl ω)
  have hTσ : Measurable[Cutoff.shellIndexSigma ({l} : Set ℤ)] T :=
    ShellField.continuous_matrixOperatorNorm.measurable.comp
      ((hlin l hl).1.comp (Cutoff.measurable_shellCoordinate_shellIndexSigma (Set.mem_singleton l)))
  have hT : Measurable T := hTσ.mono (Cutoff.shellIndexSigma_le_borel _) le_rfl
  have hi := band_row_indep_fresh_past M (show ({l} : Set ℤ) ⊆ Set.Ioi c from
    Set.singleton_subset_iff.2 (Finset.mem_Ioc.1 hl).1) hTσ hZσ
  have hweight : (∫⁻ ω, ENNReal.ofReal (Z ω) * (ENNReal.ofReal (T ω)) ^ (2 : ℝ) ∂μ) ^
      (1 / 2 : ℝ) = σ := by
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      hZm.ennreal_ofReal.aemeasurable (hT.ennreal_ofReal.pow_const _).aemeasurable
      (hi.symm.comp ENNReal.measurable_ofReal (ENNReal.measurable_ofReal.pow_const _)), hZmass, one_mul]
    exact (band_row_eLpNorm_norm_two_eq hT.aestronglyMeasurable (fun _ ↦ matrixOperatorNorm_nonneg _)).symm
  let Q := topFreshProductDeleteShell M z z' m L c l
  let P := topFreshProduct M z z' m L c
  let Δ := eLpNorm (fun ω ↦ matrixOperatorNorm (P ω - Q ω)) 6 μ
  have hΔ : Δ ≤ ENNReal.ofReal (D * Real.sqrt (6 * γ)) := by
    have H := hDq l hl 6 (by norm_num) (by linarith)
    rwa [show ENNReal.ofReal (6 : ℝ) = 6 by norm_num] at H
  have hmSl : Measurable Sl := (hlin l hl).1.comp (ShellField.measurable_shellCoordinate l)
  have H := HR γ hγ Hr p hp (hpr Cr hCr hCr') M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist a ha b hb
    Q Sl hmSl.aemeasurable (Or.inr (Or.inr ⟨l, hl, rfl⟩))
  change n + 2 ≤ c at hnc
  have hnc' : n ≤ c - 2 := by omega
  let v (y : Vec d) := observationVector M n e' obs z' c y
  let r (B' : (ℤ → ShellField d) → Mat d) (y : Vec d) (ω : ℤ → ShellField d) :=
    let b' := matVecMul (B' ω).transpose (v y ω)
    vecDot (vecNorm b' ^ (p - 2) • b') (matVecMul (Sl ω).transpose (v y ω))
  let G (ω : ℤ → ShellField d) := latticeAverage z' n (c - 2) (fun y ↦
    let a' := topObservationA M n e' obs m L c z z' y ω
    let b' := matVecMul (Q ω).transpose (v y ω)
    vecDot (vecNorm a' ^ (p - 2) • a' - vecNorm b' ^ (p - 2) • b') (matVecMul (Sl ω).transpose (v y ω)))
  let W := ENNReal.ofReal (B * p) * (Δ * σ)
  have H' : ENNReal.ofReal (|∫ ω, G ω ∂μ| / (S c).toReal) ≤ W ∧
      (W < ⊤ → Integrable G μ) := by
    change ENNReal.ofReal (|∫ ω, G ω ∂μ| / (S c).toReal) ≤ ENNReal.ofReal (B * p) *
      (Δ * (∫⁻ ω, ENNReal.ofReal (Z ω) * (ENNReal.ofReal (T ω)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ∧ _ at H
    rw [hweight] at H
    exact H
  have hW : W < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (hΔ.trans_lt ENNReal.ofReal_lt_top) hσ)
  have hGI := H'.2 hW
  have hcancel := HC γ hγ Hc p hp (hpr Cc hCc₀ hCc) M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist a ha b hb l hl
  have hCint (B' : (ℤ → ShellField d) → Mat d)
      (hB' : B' = (fun _ ↦ 1) ∨ B' = Q) :
      Integrable (fun ω ↦ latticeAverage z' n (c - 2) (fun y ↦ r B' y ω)) μ ∧
        (∫ ω, latticeAverage z' n (c - 2) (fun y ↦ r B' y ω) ∂μ) = 0 := by
    classical
    obtain ⟨hI, he⟩ := Induction.integral_latticeAverage_growth hnc' z' (r B')
      (fun j hj ↦ (hcancel j hj B' hB').1)
    refine ⟨hI, he.trans ?_⟩
    have hf : (cellIndex d n (c - 2)).Finite :=
      Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex hnc']; positivity)
    simp only [latticeAverage, finsum_mem_eq_finite_toFinset_sum _ hf, div_eq_zero_iff]
    exact Or.inl (Finset.sum_eq_zero fun j hj ↦ (hcancel j (hf.mem_toFinset.1 hj) B' hB').2)
  obtain ⟨hQI, hQE⟩ := hCint Q (Or.inr rfl)
  obtain ⟨hIdI, hIdE⟩ := hCint (fun _ ↦ 1) (Or.inl rfl)
  have hF : F = fun ω ↦ G ω + latticeAverage z' n (c - 2) (fun y ↦ r Q y ω) +
      latticeAverage z' n (c - 2) (fun y ↦ -r (fun _ ↦ 1) y ω) := by
    funext ω
    have hpoint (y : Vec d) :
      let a' := topObservationA M n e' obs m L c z z' y ω
      let b' := matVecMul (Q ω).transpose (v y ω)
      vecDot (vecNorm a' ^ (p - 2) • a' - vecNorm (v y ω) ^ (p - 2) • v y ω)
          (matVecMul (Sl ω).transpose (v y ω)) =
        vecDot (vecNorm a' ^ (p - 2) • a' - vecNorm b' ^ (p - 2) • b') (matVecMul (Sl ω).transpose (v y ω)) +
        r Q y ω + -r (fun _ ↦ 1) y ω := by
      dsimp only [r]
      have hOne : matVecMul (1 : Mat d) (v y ω) = v y ω := Matrix.one_mulVec _
      have hs (x y w : Vec d) : vecDot (x - y) w = vecDot x w - vecDot y w := sub_dotProduct _ _ _
      simp only [Matrix.transpose_one, hOne, hs]
      ring
    change latticeAverage z' n (c - 2) (fun y ↦
      let a' := topObservationA M n e' obs m L c z z' y ω
      vecDot (vecNorm a' ^ (p - 2) • a' - vecNorm (v y ω) ^ (p - 2) • v y ω)
        (matVecMul (Sl ω).transpose (v y ω))) = _
    simp_rw [hpoint, tilt_latticeAverage_add hnc']
    rfl
  have heNeg (ω : ℤ → ShellField d) :
      latticeAverage z' n (c - 2) (fun y ↦ -r (fun _ ↦ 1) y ω) =
        -(latticeAverage z' n (c - 2) (fun y ↦ r (fun _ ↦ 1) y ω)) := by
    classical
    have hf : (cellIndex d n (c - 2)).Finite :=
      Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex hnc']; positivity)
    simp only [latticeAverage, finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_neg_distrib, neg_div]
  simp_rw [heNeg] at hF
  rw [hF]
  refine ⟨hσ, (hGI.add hQI).add hIdI.neg, ?_⟩
  have hInt : (∫ ω, (G ω + latticeAverage z' n (c - 2) (fun y ↦ r Q y ω)) +
        -(latticeAverage z' n (c - 2) (fun y ↦ r (fun _ ↦ 1) y ω)) ∂μ) = ∫ ω, G ω ∂μ := by
    calc
      _ = ((∫ ω, G ω + latticeAverage z' n (c - 2) (fun y ↦ r Q y ω) ∂μ) +
          ∫ ω, -(latticeAverage z' n (c - 2) (fun y ↦ r (fun _ ↦ 1) y ω)) ∂μ) :=
        integral_add (hGI.add hQI) hIdI.neg
      _ = _ := by
        rw [integral_add hGI hQI, integral_neg, hQE, hIdE, neg_zero, add_zero, add_zero]
  rw [hInt]
  have hb₀ : 0 ≤ C * p * Real.sqrt γ * σ.toReal := by positivity
  apply (ENNReal.ofReal_le_ofReal_iff hb₀).1
  refine H'.1.trans ((mul_le_mul' le_rfl (mul_le_mul' hΔ le_rfl)).trans_eq ?_)
  rw [← ENNReal.ofReal_toReal hσ.ne, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
  congr 1
  simp only [C, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  ring


include hd hJ hcstar e_slopes_matrix_norm l_obs in
/-- Equation (8.34). Replacing the fresh product against the nonlinear slope defect costs at most a
constant times pγ after division by the fine observation moment. -/
theorem first_band_nonlinear_slope_replacement_of_inputs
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
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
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
    ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let μ := M.P.toMeasure
    let Θ (ω : ℤ → ShellField d) := twoLevelSigma M m L c z z' ω - twoLevelSigmaLin M m L c z z' ω
    let F (ω : ℤ → ShellField d) := latticeAverage z' n (c - 2) (fun y ↦
      let v := observationVector M n e' obs z' c y ω
      let a := topObservationA M n e' obs m L c z z' y ω
      vecDot (vecNorm a ^ (p - 2) • a - vecNorm v ^ (p - 2) • v) (matVecMul (Θ ω).transpose v))
    Integrable F μ ∧ |∫ ω, F ω ∂μ| / (S c).toReal ≤ C * p * γ := by
  obtain ⟨Ca, K, _, γa, hCa, hK, _, hγa, _, HA⟩ :=
    first_band_fresh_data_of_inputs hd J hJ cstar hcstar e_slopes_matrix_norm l_obs
  obtain ⟨Cr, B, γr, hCr, hB, hγr, _, HR⟩ :=
    first_band_matrix_replacement_of_inputs hd J hJ cstar hcstar e_slopes_matrix_norm l_obs
  obtain ⟨Cs, hCs, E, γs, hE, hγs, _, HS⟩ := p_conditional_slopes
  let C₀ := max Ca (max Cr Cs)
  have hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀ := hCa.trans (le_max_left _ _)
  have h256 := (le_max_left (256 : ℝ) (3 * (J : ℝ))).trans hC₀
  let C := B * K * E * Real.sqrt 6
  let γ₀ := min (min γa γr) (min γs C₀⁻¹)
  have hC₀p : 0 < C₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 256) h256
  have hγ₀ : 0 < γ₀ := lt_min (lt_min hγa hγr) (lt_min hγs (inv_pos.mpr hC₀p))
  refine ⟨C₀, C, γ₀, hC₀, by positivity, hγ₀, (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro γ hγ hγle p hp hr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk h S hist m L c a ha b hb z z' μ Θ F
  have hpr (C' : ℝ) (hC'₀ : max 256 (3 * (J : ℝ)) ≤ C') (hC' : C' ≤ C₀) :
      p ^ 2 * γ * ↑(blockLength γ) ≤ C'⁻¹ :=
    hr.trans (inv_anti₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 256)
      ((le_max_left _ _).trans hC'₀)) hC')
  have ha₀ := hpr Ca hCa (le_max_left _ _)
  have hr₀ := hpr Cr hCr ((le_max_left _ _).trans (le_max_right _ _))
  have hs₀ := hpr Cs hCs ((le_max_right _ _).trans (le_max_right _ _))
  have Ha : γ ≤ γa := hγle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have Hr : γ ≤ γr := hγle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have Hs : γ ≤ γs := hγle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ₄ : γ ≤ 1 / 4 := hγle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((inv_anti₀ (by norm_num) h256).trans (by norm_num))))
  have hh : 0 < h := Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith only [hγ₄])).ne))
  have hhR : 0 < (h : ℝ) := Int.cast_pos.2 hh
  obtain ⟨htop, hmid, hfine⟩ := band_row_top_triple n g₀ h J k hJ hk hh.le hg₀
  have ht : ∃ t : ℕ, (threeScaleLadder n g₀ h J k)[t]? = some m ∧
      (threeScaleLadder n g₀ h J k)[t + 1]? = some L ∧
      (threeScaleLadder n g₀ h J k)[t + 2]? = some c := ⟨0, htop, hmid, hfine⟩
  obtain ⟨⟨Sr, hSr, heq, _⟩, hSigma, _, H⟩ :=
    HS γ hγ Hs p hp hs₀ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk m L c ht a ha b hb
  obtain ⟨_, hweight, hsmall⟩ := H hist
  let Lin := twoLevelSigmaLin M m L c z z'
  have hLin : AEMeasurable Lin μ := by
    refine aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦ ?_
    have ht (r : ℤ) (hr : r ∈ Finset.Ioc c m) : Measurable (fun ω : ℤ → ShellField d ↦ Sr r (ω r) i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        ((hSr r hr).1.comp (ShellField.measurable_shellCoordinate r)))
    refine ((Finset.measurable_sum _ ht).aemeasurable).congr ?_
    filter_upwards [heq] with ω hω
    change Lin ω = _ at hω
    simpa only [Matrix.sum_apply] using (congrFun (congrFun hω i) j).symm
  have hΘ : AEMeasurable Θ μ := by
    refine aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦ ?_
    change AEMeasurable (fun ω ↦ twoLevelSigma M m L c z z' ω i j - Lin ω i j) μ
    exact ((measurable_pi_apply j).comp_aemeasurable ((measurable_pi_apply i).comp_aemeasurable hSigma)).sub
      ((measurable_pi_apply j).comp_aemeasurable ((measurable_pi_apply i).comp_aemeasurable hLin))
  obtain ⟨_, _, _, _, _, _, _, _, _, hPq, _⟩ :=
    HA γ hγ Ha p hp ha₀ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist a ha b hb
  let P := topFreshProduct M z z' m L c
  let Δ := eLpNorm (fun ω ↦ matrixOperatorNorm (P ω - 1)) 6 μ
  have hΔ : Δ ≤ ENNReal.ofReal (K * Real.sqrt (6 * γ * h)) := by
    have H := (hPq 6 (by norm_num) (by linarith)).1
    rwa [show ENNReal.ofReal (6 : ℝ) = 6 by norm_num] at H
  let Z := observationTilt M n e' obs p z' c
  let T (ω : ℤ → ShellField d) := matrixOperatorNorm (Θ ω)
  let N := (∫⁻ ω, ENNReal.ofReal (Z ω) * (ENNReal.ofReal (T ω)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
  have hN : N ≤ ENNReal.ofReal (E * Real.sqrt (γ / h)) := by
    refine (ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ?_) (by norm_num)).trans
      (hweight.trans (ENNReal.ofReal_le_ofReal hsmall))
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)) le_rfl
  have H := HR γ hγ Hr p hp hr₀ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist a ha b hb
    (fun _ ↦ 1) Θ hΘ (Or.inl rfl)
  let W := ENNReal.ofReal (B * p) * (Δ * N)
  have hsplit : ∀ (v : Vec d), matVecMul ((1 : Mat d).transpose) v = v := by
    intro v
    rw [Matrix.transpose_one]
    exact Matrix.one_mulVec v
  have hBnd : ENNReal.ofReal (|∫ ω, F ω ∂μ| / (S c).toReal) ≤ W ∧
      (W < ⊤ → Integrable F μ) := by
    dsimp only at H
    simpa only [hsplit] using H
  have hW : W < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (hΔ.trans_lt ENNReal.ofReal_lt_top) (hN.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨hBnd.2 hW, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C * p * γ)).1
  refine hBnd.1.trans ((mul_le_mul' le_rfl (mul_le_mul' hΔ hN)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have he : Real.sqrt (6 * γ * (h : ℝ)) * Real.sqrt (γ / h) = Real.sqrt 6 * γ := by
    rw [← Real.sqrt_mul (by positivity), show (6 * γ * (h : ℝ)) * (γ / h) = 6 * γ ^ 2 by
      field_simp, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_sq hγ.le]
  congr 1
  calc
    _ = B * K * E * p * (Real.sqrt (6 * γ * h) * Real.sqrt (γ / h)) := by ring
    _ = C * p * γ := by rw [he]; dsimp only [C]; ring

end

end AZCondensed.Slopes
