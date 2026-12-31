module

public import AZCondensed.Slopes.Tilt.Envelope
public import AZCondensed.Slopes.Tilt.Contraction
public import AZCondensed.Slopes.Tilt2.PastLaw
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.threeScaleLadder
public import AZCondensed.Frozen.Defs.twoLevelSigmaLin
import AZCondensed.Slopes.Tilt2.WeightedNorm
import AZCondensed.Slopes.Tilt2.PairRecursion
import AZCondensed.Slopes.Tilt2.PairAverage
import AZCondensed.Slopes.Tilt2.Envelope
import AZCondensed.Slopes.Tilt2.Terminal
import AZCondensed.Slopes.Tilt2.TopReadout
public import AZCondensed.Frozen.Defs.growthExponent
public import AZCondensed.Frozen.Defs.molecularRatio
import AZCondensed.Slopes.Tilt2.FreshSupport
import AZCondensed.Slopes.Tilt2.MatrixMoments
import AZCondensed.Slopes.Tilt2.Ladder
import AZCondensed.Slopes.Tilt.Convexity
import AZCondensed.Slopes.Tilt.QuadraticMoment
import AZCondensed.Slopes.Tilt2.Stationarity
import AZCondensed.Slopes.Tilt2.LatticeMoment
import AZCondensed.Slopes.Conditional.Density
import Mathlib.Topology.Metrizable.Basic
import AZCondensed.Slopes.Conditional.Ladder
import AZCondensed.Slopes.SecondRemainder.ObservationAlgebra
import AZCondensed.Slopes.SecondRemainder.Geometry
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.TwoLevel.StartupB.History
import AZCondensed.TwoLevel.StartupB.Measurable
import AZCondensed.TwoLevel.StartupB.AffineReadout
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.Probability.Independence.Integration
import AZCondensed.Slopes.Tilt.TerminalMoment
import AZCondensed.TwoLevel.StartupA.Summation

/-! # The envelope's weighted small moments and its power moment. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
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
      ∀ [NeZero d],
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

include l_obs e_g_fresh_moments conditional_slopes in
/-- Proposition 8.3 (envelope moments). The excess of the envelope coefficient over one has small
moments under the observation weight. -/
theorem envelope_excess_weighted_moments_of_inputs :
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
    let scales := threeScaleLadder n g₀ (blockLength γ) J k
    maximalHistory S n g₀ (blockLength γ) (k - 1) →
    ∀ m L c : ℤ,
    (∃ i : ℕ, scales[i]? = some m ∧ scales[i + 1]? = some L ∧ scales[i + 2]? = some c) →
    ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let P := M.P.toMeasure
    let Z := observationTilt M n e' obs p z' c
    let A := tiltEnvelopeA M p γ m L c z z'
    AEMeasurable (fun ω ↦ A ω - 1) (P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))) ∧
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      (∫⁻ ω, ENNReal.ofReal (Z ω) * (ENNReal.ofReal |A ω - 1|) ^ q ∂P) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt q / p) := by
  obtain ⟨J₀, hJ₀, H⟩ := conditional_slopes
  refine ⟨J₀, hJ₀, ?_⟩
  intro J hJ' cstar hcstar
  have hJ := hJ₀.trans hJ'
  obtain ⟨C₀, hC₀, D, δ, hD, hδ, hδ₀, H⟩ := H J hJ' cstar hcstar
  obtain ⟨K, δ', hK, hδ', Hfresh⟩ := threeScale_fresh_pair_matrix_moments_of_inputs J hJ
    cstar hcstar e_g_fresh_moments
  refine ⟨C₀, 3 * K + 4 * K ^ 2 + 2 * D, min δ δ', hC₀, by positivity,
    lt_min hδ hδ', (min_le_left _ _).trans hδ₀, ?_⟩
  intro γ hγ hγmax p hp hr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk S scales hist m L c ht a ha b hb z z' P Z A
  have htriple := ht
  obtain ⟨i, hm, hL, hc⟩ := htriple
  have hγC₀ := (hγmax.trans (min_le_left _ _)).trans hδ₀
  have hγ₄ : γ ≤ 1 / 4 := hγC₀.trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ((by norm_num : (4 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hC₀)))
  obtain ⟨hn, hu, hl, _⟩ := threeScaleLadder_triple_bounds hγ hγ₄ n g₀ hg₀ hg₁ J k hJ hk i hm hL hc
  have hh := tilt_blockLength_pos hγ hγ₄
  have hLc : c ≤ L := by
    have h := mul_nonneg (show (0 : ℤ) ≤ J by positivity) hh.le
    omega
  have hLm : L ≤ m := by omega
  have hz : z ∈ cube (0 : Vec d) (m - 2) := Set.mem_vadd_set.2 ⟨z, ha, zero_add _⟩
  have hz' : z' ∈ cube z (L - 2) := Set.mem_vadd_set.2 ⟨_, hb, rfl⟩
  have hu' : cube z (L - 2) ⊆ cube (0 : Vec d) m := by
    simpa only [show L - 3 + 1 = L - 2 by omega] using
      observation_cube_subset (n := L - 3) (by omega) hz
  have hl' : cube z' (c - 2) ⊆ cube z L := by
    simpa only [show c - 3 + 1 = c - 2 by omega] using
      observation_cube_subset (n := c - 3) (by omega) hz'
  let X := freshPairMatrix M 0 z m L
  let T := freshPairMatrix M z z' L c
  let f := fun ω ↦ matrixOperatorNorm (X ω - 1)
  let g := fun ω ↦ matrixOperatorNorm (T ω - 1)
  let σ := fun ω ↦ matrixOperatorNorm (twoLevelSigma M m L c z z' ω)
  have hX := freshPairMatrix_measurable_band M 0 z m L hLm hu'
  have hT := freshPairMatrix_measurable_band M z z' L c hLc hl'
  have hf : Measurable[Cutoff.shellIndexSigma (Set.Ioc L m)] f :=
    ShellField.continuous_matrixOperatorNorm.measurable.comp (hX.sub_const _)
  have hg : Measurable[Cutoff.shellIndexSigma (Set.Ioc c L)] g :=
    ShellField.continuous_matrixOperatorNorm.measurable.comp (hT.sub_const _)
  have hfg := Cutoff.indepFun_of_measurable_shellIndexSigma_of_disjoint M
    (Set.disjoint_left.2 fun x hx hy ↦ (not_le_of_gt (show L < x from hx.1)) hy.2) hf hg
  have hfg' : Measurable[Cutoff.shellIndexSigma (Set.Ioi c)] (fun ω ↦ (f ω, g ω)) :=
    (hf.mono (tilt_shellIndexSigma_mono fun x hx ↦ show c < x from hLc.trans_lt hx.1) le_rfl).prodMk
      (hg.mono (tilt_shellIndexSigma_mono fun _ hx ↦ hx.1) le_rfl)
  have hzrange : z' ∈ Set.range (triadicLatticePoint (c - 2)) := by
    rw [← Prelim.range_latticePoint_add_eq (by omega : c - 2 ≤ L - 2) a]
    exact ⟨b, rfl⟩
  have hZpast := observationTilt_measurable_sigmaLE_of_inputs l_obs M hM n c hn z' e' he' hzrange obs p
  have hZfg := tilt_indep_upper_band_past M hfg' hZpast
  obtain ⟨_, hσ, hZ, Hσ⟩ := H γ hγ (hγmax.trans (min_le_left _ _)) p hp hr M hM hR
    n e' he' obs g₀ hg₀ hg₁ k hk m L c ht a ha b hb
  obtain ⟨_, hpos, hfin⟩ := threeScaleLadder_moment_pos_finite hh hg₁ hJ hc hist
  obtain ⟨j, hj⟩ := hzrange
  have hmean : (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P) = 1 := by
    have he : z' = triadicLatticePoint (c - 2) j := hj.symm
    change (∫⁻ ω, ENNReal.ofReal (observationTilt M n e' obs p z' c ω) ∂P) = _
    rw [he]
    exact tilt_observationTilt_lintegral_one M hR n c hn e' he' obs p j hpos hfin
  have hbounds (q : ℝ) (hq : 1 ≤ q) (hqp : q ≤ 4 * p) := by
    obtain ⟨hmat, hsmall⟩ := Hfresh C₀ hC₀ γ hγ (hγmax.trans (min_le_right _ _)) hγC₀
      p hp hr M hM hR n g₀ hg₀ hg₁ k hk i m L c hm hL hc a ha b hb q hq hqp
    have hfg_sum : eLpNorm g (ENNReal.ofReal q) P + eLpNorm f (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (K * Real.sqrt q / p) :=
      le_self_add.trans (hmat.trans (ENNReal.ofReal_le_ofReal hsmall))
    have hfq : eLpNorm f (ENNReal.ofReal q) P ≤ ENNReal.ofReal (K * Real.sqrt q / p) :=
      le_add_self.trans hfg_sum
    have hgq : eLpNorm g (ENNReal.ofReal q) P ≤ ENNReal.ofReal (K * Real.sqrt q / p) :=
      le_self_add.trans hfg_sum
    exact tilt_weighted_product_envelope_le hZ hmean
      (hf.mono (Cutoff.shellIndexSigma_le_borel _) le_rfl).aestronglyMeasurable
      (hg.mono (Cutoff.shellIndexSigma_le_borel _) le_rfl).aestronglyMeasurable
      (ShellField.continuous_matrixOperatorNorm.measurable.comp_aemeasurable hσ).aestronglyMeasurable
      (fun _ ↦ matrixOperatorNorm_nonneg _) (fun _ ↦ matrixOperatorNorm_nonneg _)
      (fun _ ↦ matrixOperatorNorm_nonneg _) hfg hZfg hq hqp hp hγ hK.le (by linarith)
      hfq hgq ((Hσ hist).1 q hq hqp)
  exact ⟨(hbounds 1 le_rfl (by linarith)).1, fun q hq hqp ↦ (hbounds q hq hqp).2⟩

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

include l_obs e_g_fresh_moments conditional_slopes second_remainder in
/-- Equation (8.22). The p-moment of the envelope on each lower observation cell is controlled by
the fine observation moment of the first triple. -/
theorem envelope_cell_power_moment_of_inputs :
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
    let scales := threeScaleLadder n g₀ (blockLength γ) J k
    maximalHistory S n g₀ (blockLength γ) (k - 1) →
    ∀ m L c : ℤ,
    (∃ i : ℕ, scales[i]? = some m ∧ scales[i + 1]? = some L ∧ scales[i + 2]? = some c) →
    ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let μ := M.P.toMeasure
    let B ω y := tiltEnvelopeB M n e' obs p γ m L c z z' y ω
    let L' := ladderScale g₀ (blockLength γ) k - ((J : ℤ) + 1) * blockLength γ
    (∀ j ∈ cellIndex d n (c - 2),
      AEMeasurable (fun ω ↦ B ω (z' + triadicLatticePoint n j)) μ) ∧
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z' n (c - 2) fun y ↦ B ω y ^ p) ∂μ) ≤
      ENNReal.ofReal C * S L' := by
  obtain ⟨J₀, hJ₀, H⟩ := envelope_excess_weighted_moments_of_inputs l_obs
    e_g_fresh_moments conditional_slopes
  refine ⟨J₀, hJ₀, ?_⟩
  intro J hJ' cstar hcstar
  have hJ := hJ₀.trans hJ'
  obtain ⟨A₀, K, δ, hA₀, hK, hδ, hδA, HA⟩ := H J hJ' cstar hcstar
  obtain ⟨R₀, hR₀, D, δ', hD, hδ', hδ'R, HR⟩ := second_remainder J hJ cstar hcstar
  obtain ⟨C, hC, HC⟩ := envelope_power_moment_of_inputs (d := d) K D hK.le (by linarith)
  let C₀ := max (max A₀ R₀) ((4 * D) ^ 2)
  have hA : A₀ ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hR : R₀ ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀ := hA₀.trans hA
  have hC₀' : max 256 ((4 * D) ^ 2) ≤ C₀ := max_le
    ((le_max_left _ _).trans hC₀) (le_max_right _ _)
  have hAi : C₀⁻¹ ≤ A₀⁻¹ := inv_anti₀ ((by norm_num : (0 : ℝ) < 256).trans_le
    ((le_max_left _ _).trans hA₀)) hA
  have hRi : C₀⁻¹ ≤ R₀⁻¹ := inv_anti₀ ((by norm_num : (0 : ℝ) < 256).trans_le
    ((le_max_left _ _).trans hR₀)) hR
  refine ⟨C₀, C, min δ (min δ' C₀⁻¹), hC₀, hC, lt_min hδ (lt_min hδ' (by positivity)),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro γ hγ hγmax p hp hr M hM hIso n e' he' obs g₀ hg₀ hg₁ k hk S scales hist m L c ht a ha b hb z z' μ B L'
  have hγC₀ := hγmax.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγ₄ : γ ≤ 1 / 4 := hγC₀.trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ((by norm_num : (4 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hC₀)))
  have hh := tilt_blockLength_pos hγ hγ₄
  have htriple := ht
  obtain ⟨i, hm, hL, hc⟩ := htriple
  obtain ⟨hn, hu, hl, _⟩ := threeScaleLadder_triple_bounds hγ hγ₄ n g₀ hg₀ hg₁ J k hJ hk i hm hL hc
  obtain ⟨_, hpos, hfin⟩ := threeScaleLadder_moment_pos_finite hh hg₁ hJ hc hist
  have hc' : c ∈ scales.drop 2 := by
    apply List.mem_of_getElem?
    rwa [List.getElem?_drop, Nat.add_comm]
  have hcomp := (TwoLevel.threeScale_history (by omega : 1 ≤ blockLength γ)
    hg₀ hg₁ hJ hk hist hc').2.2
  obtain ⟨hAmeas, Hq⟩ := HA γ hγ (hγmax.trans (min_le_left _ _)) p hp (hr.trans hAi)
    M hM hIso n e' he' obs g₀ hg₀ hg₁ k hk hist m L c ht a ha b hb
  obtain ⟨_, hρ, hρp⟩ := HR γ hγ (hγmax.trans ((min_le_right _ _).trans (min_le_left _ _)))
    p hp (hr.trans hRi) M hM hIso n e' he' obs g₀ hg₀ hg₁ k hk m L c ht a ha b hb
  have hzrange : z' ∈ Set.range (triadicLatticePoint (c - 2)) := by
    have hLc : c ≤ L := by
      have h := mul_nonneg (show (0 : ℤ) ≤ J by positivity) hh.le
      omega
    rw [← Prelim.range_latticePoint_add_eq (by omega : c - 2 ≤ L - 2) a]
    exact ⟨b, rfl⟩
  let Z := observationTilt M n e' obs p z' c
  have hZm := observationTilt_measurable_sigmaLE_of_inputs l_obs M hM n c hn z' e' he' hzrange obs p
  have hZae : AEMeasurable Z μ :=
    (show NullMeasurable Z μ from hZm.mono (sigmaLE_le_completed M c) le_rfl).aemeasurable
  obtain ⟨j, hj⟩ := hzrange
  have hZ : (∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ) = 1 := by
    change (∫⁻ ω, ENNReal.ofReal (observationTilt M n e' obs p z' c ω) ∂μ) = _
    rw [← hj]
    exact tilt_observationTilt_lintegral_one M hIso n c hn e' he' obs p j hpos hfin
  have hpow := HC C₀ hC₀' M n e' obs p γ hp hγ hγC₀ hr m L c L' hn z z'
    hpos hfin hcomp hZae hZ hAmeas Hq hρ (hρp hist)
  refine ⟨?_, hpow⟩
  intro j hj
  let y := z' + triadicLatticePoint n j
  have hy : y ∈ cube z' (c - 2) := Set.mem_vadd_set.2 ⟨_, hj, rfl⟩
  have hη := (TwoLevel.measurable_startup_observation_of_inner M n c z' y e' obs hn hy he').aemeasurable (μ := μ)
  have hz : z ∈ cube (0 : Vec d) (m - 2) := Set.mem_vadd_set.2 ⟨z, ha, zero_add _⟩
  have hz' : z' ∈ cube z (L - 2) := Set.mem_vadd_set.2 ⟨_, hb, rfl⟩
  have hLc : c ≤ L := by
    have h := mul_nonneg (show (0 : ℤ) ≤ J by positivity) hh.le
    omega
  have hP := freshPairMatrix_measurable_band M 0 z m L (by omega)
    (by simpa only [show L - 3 + 1 = L - 2 by omega] using
      observation_cube_subset (n := L - 3) (by omega) hz)
  have hT := freshPairMatrix_measurable_band M z z' L c hLc
    (by simpa only [show c - 3 + 1 = c - 2 by omega] using
      observation_cube_subset (n := c - 3) (by omega) hz')
  have hMnorm : Measurable (matrixOperatorNorm (d := d)) := ShellField.continuous_matrixOperatorNorm.measurable
  have hVnorm := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable
  have hPa := (hP.mono (Cutoff.shellIndexSigma_le_borel _) le_rfl).aemeasurable (μ := μ)
  have hTa := (hT.mono (Cutoff.shellIndexSigma_le_borel _) le_rfl).aemeasurable (μ := μ)
  have hmσ := TwoLevel.startup_twoLevelSigma_aemeasurable M m L c z z'
    (by simpa only [sub_add_cancel] using observation_cube_subset (n := L - 1) (by omega) hz)
    (by simpa only [sub_add_cancel] using observation_cube_subset (n := c - 1) (by
      have hprod := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ J by omega) hh.le
      rw [one_mul] at hprod
      omega) hz') hPa
  have hAm : AEMeasurable (tiltEnvelopeA M p γ m L c z z') μ :=
    (((hMnorm.comp_aemeasurable (hPa.sub_const _)).const_add 1).mul
      (((hMnorm.comp_aemeasurable (hTa.sub_const _)).const_mul 2).const_add 1)).add
        (((hMnorm.comp_aemeasurable hmσ).const_mul 2).div_const _)
  exact (hAm.mul (hVnorm.comp_aemeasurable hη)).add
    (((hVnorm.comp_aemeasurable (hρ j hj)).const_mul 2).div_const _)


private theorem tilt_half_order {C₀ γ p : ℝ} (hC₀ : 256 ≤ C₀)
    (hγ : 0 < γ) (hγ' : γ ≤ C₀⁻¹) (hp : 2 ≤ p)
    (hr : p ^ 2 * γ * blockLength γ ≤ C₀⁻¹) : p * Real.sqrt γ ≤ 1 / 2 := by
  have hi : C₀⁻¹ ≤ (256 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hC₀
  have hh : (1 : ℝ) ≤ blockLength γ := by
    exact_mod_cast (show 1 ≤ blockLength γ from Int.add_one_le_iff.2
      (tilt_blockLength_pos hγ ((hγ'.trans hi).trans (by norm_num))))
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, Real.sq_sqrt hγ.le]
  exact (le_mul_of_one_le_right (by positivity) hh).trans (hr.trans (hi.trans (by norm_num)))

include l_obs e_g_fresh_moments conditional_slopes second_remainder in
/-- Proposition 8.3 (nonterminal pair). After averaging, a nonterminal lower pair is bounded by the
fine observation moment and one half of the finite maximum. -/
theorem nonterminal_pair_power_moment_of_inputs :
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
    let scales := threeScaleLadder n g₀ (blockLength γ) J k
    maximalHistory S n g₀ (blockLength γ) (k - 1) →
    ∀ m L c : ℤ, m < ladderScale g₀ (blockLength γ) k →
    (∃ i : ℕ, scales[i]? = some m ∧ scales[i + 1]? = some L ∧ scales[i + 2]? = some c) →
    ∀ a ∈ cellIndex d (L - 2) (m - 2),
    let z := triadicLatticePoint (L - 2) a
    let L' := ladderScale g₀ (blockLength γ) k - ((J : ℤ) + 1) * blockLength γ
    let D := tiltPairMaximum M n e' obs p γ g₀ J k
    tiltPairMoment M n e' obs p γ m L z ≤ ENNReal.ofReal C * S L' + D / 2 := by
  obtain ⟨J₀, hJ₀, H⟩ :=
    envelope_cell_power_moment_of_inputs l_obs e_g_fresh_moments conditional_slopes second_remainder
  refine ⟨J₀, hJ₀, ?_⟩
  intro J hJ' cstar hcstar
  obtain ⟨C₀, C, γ₀, hC₀, hC, hγ₀, hγ₀', H⟩ := H J hJ' cstar hcstar
  refine ⟨C₀, C, γ₀, hC₀, hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγmax p hp hr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk S scales hist m L c hlt ht a ha z L' D
  have hγC₀ := hγmax.trans hγ₀'
  have hC₀' := (le_max_left _ _).trans hC₀
  have hγ₄ : γ ≤ 1 / 4 := hγC₀.trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ((by norm_num : (4 : ℝ) ≤ 256).trans hC₀'))
  have hh := tilt_blockLength_pos hγ hγ₄
  have htriple := ht
  obtain ⟨i, hm, hL, hc⟩ := htriple
  obtain ⟨hn, hu, hl, _⟩ := threeScaleLadder_triple_bounds hγ hγ₄ n g₀ hg₀ hg₁
    J k (hJ₀.trans hJ') hk i hm hL hc
  have hLc : c ≤ L := by
    have := mul_nonneg (show (0 : ℤ) ≤ J by positivity) hh.le
    omega
  have hb (b : Fin d → ℤ) (hb : b ∈ cellIndex d (c - 2) (L - 2)) :=
    H γ hγ hγmax p hp hr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist m L c ht a ha b hb
  refine (tilt_pair_moment_le_of_cell_bounds M hR n m L c hn hLc (by omega)
    e' he' obs hp hγ (tilt_half_order hC₀' hγ hγC₀ hp hr) a ha
    (ENNReal.ofReal C * S L') D fun b hb' ↦ ?_).trans ?_
  · exact ⟨(hb b hb').1, (hb b hb').2,
      (next_pair_moment_le_maximum M hR n L c hn hLc e' he' obs p γ g₀ J k i
        hL hc (by omega) z b hb').2⟩
  · rw [ENNReal.add_div]
    apply add_le_add _ le_rfl
    apply (ENNReal.div_le_iff (by norm_num) (by simp)).2
    calc
      _ = (ENNReal.ofReal C * S L') * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul' le_rfl (by norm_num)


private theorem tilt_latticeAverage_self (z : Vec d) (n : ℤ) (F : Vec d → ℝ) :
    latticeAverage z n n F = F z := by
  have hc : (cellIndex d n n).ncard = 1 := by rw [Prelim.ncard_cellIndex le_rfl]; simp
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hc
  have h₀ : (0 : Fin d → ℤ) ∈ cellIndex d n n := by
    change ((3 : ℝ) ^ n • fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) ∈ openCubeSet (originCube d n)
    rw [mem_openCubeSet_originCube_iff]
    intro i
    simp only [Pi.smul_apply, Pi.zero_apply, Int.cast_zero, smul_eq_mul, mul_zero]
    constructor <;> linarith only [zpow_pos (by norm_num : (0 : ℝ) < 3) n]
  rw [ha] at h₀
  rw [← Set.mem_singleton_iff.1 h₀] at ha
  have hzero : (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
    funext i
    simp only [Pi.zero_apply, Int.cast_zero]
  simp only [latticeAverage, ha, finsum_mem_singleton, hzero,
    smul_zero, add_zero, Set.ncard_singleton, Nat.cast_one, div_one]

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

include l_obs e_g_fresh_moments conditional_slopes second_remainder startup in
/-- Equation (8.25). The finite maximum of the lower pair moments is bounded by the fine observation
moment. -/
theorem tilt_pair_max_power_moment_of_inputs :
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
    let L' := ladderScale g₀ (blockLength γ) k - ((J : ℤ) + 1) * blockLength γ
    let D := tiltPairMaximum M n e' obs p γ g₀ J k
    D < ⊤ ∧ D ≤ ENNReal.ofReal C * S L' + D / 2 ∧ D ≤ ENNReal.ofReal C * S L' := by
  obtain ⟨J₀, hJ₀, HA⟩ :=
    envelope_cell_power_moment_of_inputs l_obs e_g_fresh_moments conditional_slopes second_remainder
  refine ⟨J₀, hJ₀, ?_⟩
  intro J hJ' cstar hcstar
  have hJ := hJ₀.trans hJ'
  obtain ⟨A₀, K, δ, hA₀, hK, hδ, hδ₀, HA⟩ := HA J hJ' cstar hcstar
  obtain ⟨B₀, R, δ', hB₀, hR, hδ', hδ'₀, HR⟩ := terminal_pair_power_moment_of_inputs J cstar hcstar
    e_g_fresh_moments (startup J hJ cstar hcstar) hJ
  let C₀ := max A₀ B₀
  let C := max K R
  have hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀ := hA₀.trans (le_max_left _ _)
  have hC₀' := (le_max_left _ _).trans hC₀
  have hAi : C₀⁻¹ ≤ A₀⁻¹ := inv_anti₀ ((by norm_num : (0 : ℝ) < 256).trans_le
    ((le_max_left _ _).trans hA₀)) (le_max_left _ _)
  have hBi : C₀⁻¹ ≤ B₀⁻¹ := inv_anti₀ ((by norm_num : (0 : ℝ) < 256).trans_le
    ((le_max_left _ _).trans hB₀)) (le_max_right _ _)
  refine ⟨C₀, C, min δ (min δ' C₀⁻¹), hC₀, hK.trans_le (le_max_left _ _),
    lt_min hδ (lt_min hδ' (by positivity)), (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro γ hγ hγmax p hp hr M hM hIso n e' he' obs g₀ hg₀ hg₁ k hk S hist L' D
  have hγC₀ := hγmax.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγ₄ : γ ≤ 1 / 4 := hγC₀.trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ((by norm_num : (4 : ℝ) ≤ 256).trans hC₀'))
  have hh := tilt_blockLength_pos hγ hγ₄
  have hsmall := tilt_half_order hC₀' hγ hγC₀ hp hr
  let scales := threeScaleLadder n g₀ (blockLength γ) J k
  let m := ladderScale g₀ (blockLength γ) k
  let W := ENNReal.ofReal C * S L'
  have allPairs (r : ℕ) : ∀ (i : ℕ) (U L : ℤ), scales.length - (i + 1) = r →
      U < m → scales[i]? = some U → scales[i + 1]? = some L →
      ∀ a ∈ cellIndex d (L - 2) (U - 2),
      tiltPairMoment M n e' obs p γ U L (triadicLatticePoint (L - 2) a) ≤ W := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i U L hir hUm hU hL a ha
      by_cases he : L = n + 2
      · subst L
        have hindex : n + 2 - 2 = n := by omega
        have hterm := HR γ hγ (hγmax.trans ((min_le_right _ _).trans (min_le_left _ _)))
          p hp (hr.trans hBi) M hM hIso n e' he' obs g₀ hg₀ hg₁ k hk hist i U hUm
          hU hL a (hindex ▸ ha)
        rw [hindex, tiltPairMoment]
        simp only [hindex, tilt_latticeAverage_self]
        exact hterm.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)
      · obtain ⟨c, hc⟩ := tilt_pair_has_successor n g₀ (blockLength γ) J k i hL he
        obtain ⟨hn, hu, hl, _⟩ := threeScaleLadder_triple_bounds hγ hγ₄ n g₀ hg₀ hg₁ J k hJ hk i hU hL hc
        have hLc : c ≤ L := by
          have := mul_nonneg (show (0 : ℤ) ≤ J by positivity) hh.le
          omega
        have hnextlen : i + 2 < scales.length := (List.getElem?_eq_some_iff.1 hc).1
        refine (tilt_pair_moment_le_of_cell_bounds M hIso n U L c hn hLc (by omega)
          e' he' obs hp hγ hsmall a ha W W fun b hb ↦ ?_).trans ?_
        · obtain ⟨hBm, hB⟩ := HA γ hγ (hγmax.trans (min_le_left _ _)) p hp (hr.trans hAi)
            M hM hIso n e' he' obs g₀ hg₀ hg₁ k hk hist U L c ⟨i, hU, hL, hc⟩ a ha b hb
          exact ⟨hBm, hB.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl),
            ih (scales.length - (i + 1 + 1)) (by omega) (i + 1) L c rfl (by omega) hL hc b hb⟩
        · apply (ENNReal.div_le_iff (by norm_num) (by simp)).2
          rw [mul_comm, two_mul]
  have hD : D ≤ W := by
    apply sSup_le
    rintro v ⟨i, U, L, hU, hL, hUm, a, ha, rfl⟩
    exact allPairs (scales.length - (i + 1)) i U L rfl hUm hU hL a ha
  obtain ⟨_, _, hc⟩ := tilt_first_triple hh hg₀ hg₁ hJ hk
  have hfin : S L' < ⊤ := (threeScaleLadder_moment_pos_finite hh hg₁ hJ hc hist).2.2
  exact ⟨hD.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin), hD.trans le_self_add, hD⟩


private theorem tilt_lintegral_lattice_product {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (n l : ℤ) (z : Vec d) (p : ℝ) (U : Ω → ℝ) (V : Ω → Vec d → ℝ)
    (hU : ∀ ω, 0 ≤ U ω) (hV : ∀ ω y, 0 ≤ V ω y) :
    let W ω := latticeAverage z n l (fun y ↦ V ω y ^ p)
    AEMeasurable U μ → AEMeasurable W μ → IndepFun U W μ →
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z n l (fun y ↦ (U ω * V ω y) ^ p)) ∂μ) =
      (∫⁻ ω, ENNReal.ofReal (U ω ^ p) ∂μ) * ∫⁻ ω, ENNReal.ofReal (W ω) ∂μ := by
  intro W hUm hWm hi
  have he (ω : Ω) : latticeAverage z n l (fun y ↦ (U ω * V ω y) ^ p) =
      U ω ^ p * W ω := by
    simp_rw [Real.mul_rpow (hU ω) (hV ω _)]
    exact tilt_latticeAverage_const_mul _ _ _ _ _
  simp only [he, ENNReal.ofReal_mul (Real.rpow_nonneg (hU _) _)]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hUm.pow_const p).ennreal_ofReal hWm.ennreal_ofReal
    (hi.comp (φ := fun u : ℝ ↦ ENNReal.ofReal (u ^ p))
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const p)) ENNReal.measurable_ofReal)

include l_obs in
private theorem tilt_next_pair_past (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (n L c : ℤ) (hn : n + 2 ≤ c) (hc : c ≤ L)
    (e' : Vec d) (he' : vecNorm e' = 1) (obs : Observation d n) (p : ℝ)
    (a b : Fin d → ℤ) (hb : b ∈ cellIndex d (c - 2) (L - 2)) :
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let N (ω : ℤ → ShellField d) y := vecNorm (observationVector M n e' obs z' c y ω) +
      vecNorm (pairObservationRemainder M n e' obs z z' L c y ω) / (p * Real.sqrt γ)
    (∀ j ∈ cellIndex d n (c - 2), Measurable[sigmaLE M L] (fun ω ↦ N ω (z' + triadicLatticePoint n j))) ∧
    Measurable[sigmaLE M L] (fun ω ↦ latticeAverage z' n (c - 2) (fun y ↦ N ω y ^ p)) := by
  intro z z' N
  have hz' : z' ∈ cube z (L - 2) := Set.mem_vadd_set.2 ⟨_, hb, rfl⟩
  have hsub : cube z' (c - 2) ⊆ cube z (L - 2) :=
    (Prelim.cube_subset_cube_iff (by omega : c - 2 ≤ L - 2) _ _).2
      (by rw [show z' - z = triadicLatticePoint (c - 2) b from add_sub_cancel_left _ _]
          exact Prelim.latticePoint_margin (by omega) hb)
  have hz'grid : z' ∈ Set.range (triadicLatticePoint (c - 2)) := by
    rw [← Prelim.range_latticePoint_add_eq (by omega : c - 2 ≤ L - 2) a]
    exact ⟨b, rfl⟩
  have hT := freshPairMatrix_measurable_band M z z' L c hc
    (by simpa only [show c - 3 + 1 = c - 2 by omega] using observation_cube_subset (n := c - 3) (by omega) hz')
  have hT' : Measurable[sigmaLE M L] (freshPairMatrix M z z' L c) :=
    hT.mono ((tilt_shellIndexSigma_mono fun j hj ↦ show j ≤ L from hj.2).trans le_sup_left) le_rfl
  have hN (j : Fin d → ℤ) (hj : j ∈ cellIndex d n (c - 2)) :
      Measurable[sigmaLE M L] (fun ω ↦ N ω (z' + triadicLatticePoint n j)) := by
    let y := z' + triadicLatticePoint n j
    have hy : y ∈ cube z' (c - 2) := Set.mem_vadd_set.2 ⟨_, hj, rfl⟩
    have hygrid : y ∈ Set.range (triadicLatticePoint n) := by
      obtain ⟨a', ha'⟩ := hz'grid
      change z' + triadicLatticePoint n j ∈ _
      rw [← ha', ← Prelim.range_latticePoint_add_eq (by omega : n ≤ c - 2) a']
      exact ⟨j, rfl⟩
    have hv := observationVector_measurable_sigmaLE_of_inputs l_obs M hM n c z' y e' hn hz'grid hygrid hy he' obs
    have hu := observationVector_measurable_sigmaLE_of_inputs l_obs M hM n L z y e'
      (hn.trans hc) ⟨a, rfl⟩ hygrid (hsub hy) he' obs
    have hv' : Measurable[sigmaLE M L] (observationVector M n e' obs z' c y) :=
      hv.mono (sup_le_sup (tilt_shellIndexSigma_mono fun _ h ↦ h.trans hc) le_rfl) le_rfl
    have hmul : Continuous (fun t : Mat d × Vec d ↦ matVecMul (matTranspose t.1) t.2) :=
      continuous_fst.matrix_transpose.matrix_mulVec continuous_snd
    have hρ : Measurable[sigmaLE M L] (pairObservationRemainder M n e' obs z z' L c y) :=
      hu.sub (hmul.measurable.comp (hT'.prodMk hv'))
    have hnorm := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable
    exact (hnorm.comp hv').add ((hnorm.comp hρ).div_const _)
  refine ⟨hN, ?_⟩
  classical
  have hindex : (cellIndex d n (c - 2)).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex (by omega : n ≤ c - 2)]; positivity)
  let _ := sigmaLE M L
  simp_rw [latticeAverage, finsum_mem_eq_finite_toFinset_sum _ hindex]
  exact (Finset.measurable_sum _ fun j hj ↦ (hN j (hindex.mem_toFinset.1 hj)).pow_const p).div_const _

include l_obs e_g_fresh_moments conditional_slopes second_remainder startup in
/-- Equation (8.26). The inflated leading observation of the first triple has p-moment controlled by
the fine-scale observation moment. -/
theorem top_normalized_power_moment_of_inputs :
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
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z (c - 2) (L - 2) fun z' ↦
      latticeAverage z' n (c - 2) fun y ↦
        (vecNorm (topObservationA M n e' obs m L c z z' y ω) +
        topRemainderY M n e' obs m L c z z' y ω / (2 * p * Real.sqrt γ)) ^ p) ∂M.P.toMeasure) ≤
      ENNReal.ofReal C * S c := by
  obtain ⟨J₀, hJ₀, HD⟩ :=
    tilt_pair_max_power_moment_of_inputs l_obs e_g_fresh_moments conditional_slopes second_remainder startup
  obtain ⟨J₁, hJ₁, HB⟩ :=
    envelope_cell_power_moment_of_inputs l_obs e_g_fresh_moments conditional_slopes second_remainder
  refine ⟨max J₀ J₁, hJ₀.trans (le_max_left _ _), ?_⟩
  intro J hJ' cstar hcstar
  have hJ := hJ₀.trans ((le_max_left _ _).trans hJ')
  obtain ⟨C₀, D, δ, hC₀, hD, hδ, hδ₀, HD⟩ := HD J ((le_max_left _ _).trans hJ') cstar hcstar
  obtain ⟨B₀, B, δ', hB₀, hBpos, hδ', _, HB⟩ := HB J ((le_max_right _ _).trans hJ') cstar hcstar
  obtain ⟨K, δ'', hK, hδ'', HF⟩ :=
    threeScale_fresh_pair_matrix_moments_of_inputs J hJ cstar hcstar e_g_fresh_moments
  obtain ⟨E, hE, HK⟩ := tilt_inflation_moment K hK.le
  let A₀ := max C₀ B₀
  have hA₀ : max 256 (3 * (J : ℝ)) ≤ A₀ := hC₀.trans (le_max_left _ _)
  have hAi : A₀⁻¹ ≤ C₀⁻¹ := inv_anti₀ ((by norm_num : (0 : ℝ) < 256).trans_le
    ((le_max_left _ _).trans hC₀)) (le_max_left _ _)
  have hBi : A₀⁻¹ ≤ B₀⁻¹ := inv_anti₀ ((by norm_num : (0 : ℝ) < 256).trans_le
    ((le_max_left _ _).trans hB₀)) (le_max_right _ _)
  let δ₀ := min δ (min δ' (min δ'' A₀⁻¹))
  have hApos : 0 < A₀ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hA₀)
  refine ⟨A₀, B + E * D, δ₀, hA₀, by positivity, lt_min hδ (lt_min hδ' (lt_min hδ'' (inv_pos.mpr hApos))),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
  intro γ hγ hγmax p hp hr M hM hIso n e' he' obs g₀ hg₀ hg₁ k hk S hist m L c a ha z
  have hγA := hγmax.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hγ₄ : γ ≤ 1 / 4 := hγA.trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ((by norm_num : (4 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hA₀)))
  have hh := tilt_blockLength_pos hγ hγ₄
  obtain ⟨hm, hL, hc⟩ := tilt_first_triple hh hg₀ hg₁ hJ hk
  obtain ⟨hn, hu, hl, _⟩ := threeScaleLadder_triple_bounds hγ hγ₄ n g₀ hg₀ hg₁ J k hJ hk 0 hm hL hc
  have hLc : c ≤ L := by
    have := mul_nonneg (show (0 : ℤ) ≤ J by positivity) hh.le
    omega
  have hLm : L ≤ m := by omega
  have hz : z ∈ cube (0 : Vec d) (m - 2) := Set.mem_vadd_set.2 ⟨z, ha, zero_add _⟩
  have hzsub : cube z (L - 2) ⊆ cube (0 : Vec d) m := by
    simpa only [show L - 3 + 1 = L - 2 by omega] using observation_cube_subset (n := L - 3) (by omega) hz
  let μ := M.P.toMeasure
  let P := freshPairMatrix M 0 z m L
  let f ω := matrixOperatorNorm (P ω - 1)
  let U ω := 1 + f ω
  let s := p * Real.sqrt γ
  let Smax := tiltPairMaximum M n e' obs p γ g₀ J k
  have hP := freshPairMatrix_measurable_band M 0 z m L hLm hzsub
  have hfσ : Measurable[Cutoff.shellIndexSigma (Set.Ioi L)] f :=
    ShellField.continuous_matrixOperatorNorm.measurable.comp
      ((hP.mono (tilt_shellIndexSigma_mono fun _ h ↦ h.1) le_rfl).sub_const _)
  have hUσ : Measurable[Cutoff.shellIndexSigma (Set.Ioi L)] U := hfσ.const_add _
  have hf := (hfσ.mono (Cutoff.shellIndexSigma_le_borel _) le_rfl).aemeasurable (μ := μ)
  have hU := hf.const_add 1
  have hU₀ (ω : ℤ → ShellField d) : 0 ≤ U ω :=
    add_nonneg zero_le_one (matrixOperatorNorm_nonneg _)
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hDmax := (HD γ hγ (hγmax.trans (min_le_left _ _)) p hp (hr.trans hAi) M hM hIso
    n e' he' obs g₀ hg₀ hg₁ k hk hist).2.2
  let F (ω : ℤ → ShellField d) z' y :=
    vecNorm (topObservationA M n e' obs m L c z z' y ω) +
      topRemainderY M n e' obs m L c z z' y ω / (2 * p * Real.sqrt γ)
  let A (ω : ℤ → ShellField d) z' y := tiltEnvelopeB M n e' obs p γ m L c z z' y ω
  let N (ω : ℤ → ShellField d) z' y :=
    vecNorm (observationVector M n e' obs z' c y ω) +
      vecNorm (pairObservationRemainder M n e' obs z z' L c y ω) / s
  have hF₀ (ω : ℤ → ShellField d) z' y : 0 ≤ F ω z' y :=
    add_nonneg (vecNorm_nonneg _) (div_nonneg (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)) (by positivity))
  have hN₀ (ω : ℤ → ShellField d) z' y : 0 ≤ N ω z' y :=
    add_nonneg (vecNorm_nonneg _) (div_nonneg (vecNorm_nonneg _) hs)
  let E' := ENNReal.ofReal (B + E * D) * S c
  apply lintegral_latticeAverage_le (by omega) z _ (B := E')
  · intro ω z'
    exact tilt_latticeAverage_nonneg (by omega) z' fun y ↦ Real.rpow_nonneg (hF₀ ω z' y) _
  · intro b hb
    let z' := z + triadicLatticePoint (c - 2) b
    have hB := HB γ hγ (hγmax.trans ((min_le_right _ _).trans (min_le_left _ _))) p hp (hr.trans hBi)
      M hM hIso n e' he' obs g₀ hg₀ hg₁ k hk hist m L c ⟨0, hm, hL, hc⟩ a ha b hb
    have hUbound : (∫⁻ ω, ENNReal.ofReal (U ω ^ p) ∂μ) ≤ ENNReal.ofReal E := by
      have hFq (q : ℝ) (hq : 1 ≤ q) (hqp : q ≤ 4 * p) :
          (∫⁻ ω, (ENNReal.ofReal |f ω|) ^ q ∂μ) ^ (1 / q) ≤ ENNReal.ofReal (K * Real.sqrt q / p) := by
        obtain ⟨hmat, hsmall⟩ := HF A₀ hA₀ γ hγ
          (hγmax.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          hγA p hp hr M hM hIso n g₀ hg₀ hg₁ k hk 0 m L c hm hL hc a ha b hb q hq hqp
        have hfq : eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (K * Real.sqrt q / p) :=
          le_add_self.trans (le_self_add.trans (hmat.trans (ENNReal.ofReal_le_ofReal hsmall)))
        have hfn (ω : ℤ → ShellField d) : 0 ≤ f ω := matrixOperatorNorm_nonneg _
        simpa only [abs_of_nonneg (hfn _),
          ← Startup.startup_eLpNorm_eq_moment (by linarith : 0 < q) hf.aestronglyMeasurable hfn] using hfq
      have hfn (ω : ℤ → ShellField d) : 0 ≤ f ω := matrixOperatorNorm_nonneg _
      simpa only [U, abs_of_nonneg (hfn _)] using HK μ p hp f hf hFq
    have hNσ := tilt_next_pair_past l_obs M hM n L c hn hLc e' he' obs p a b hb
    have hNmeas (j : Fin d → ℤ) (hj : j ∈ cellIndex d n (c - 2)) :
        AEMeasurable (fun ω ↦ N ω z' (z' + triadicLatticePoint n j)) μ :=
      (show NullMeasurable _ μ from (hNσ.1 j hj).mono (sigmaLE_le_completed M L) le_rfl).aemeasurable
    have hWm := (show NullMeasurable _ μ from hNσ.2.mono (sigmaLE_le_completed M L) le_rfl).aemeasurable
    have hi := tilt_indep_upper_band_past M hUσ hNσ.2
    have hnext := next_pair_moment_le_maximum M hIso n L c hn hLc e' he' obs p γ g₀ J k 0
      hL hc (by omega) z b hb
    have hprod :
        (∫⁻ ω, ENNReal.ofReal (latticeAverage z' n (c - 2) (fun y ↦ (U ω * N ω z' y) ^ p)) ∂μ) ≤
          ENNReal.ofReal E * (ENNReal.ofReal D * S c) := by
      rw [tilt_lintegral_lattice_product n (c - 2) z' p U (fun ω ↦ N ω z') hU₀
        (fun ω y ↦ hN₀ ω z' y) hU hWm hi]
      exact mul_le_mul' hUbound (hnext.1.le.trans (hnext.2.trans hDmax))
    refine ⟨?_, ?_⟩
    · apply tilt_latticeAverage_aemeasurable (by omega) z'
      intro j hj
      let y := z' + triadicLatticePoint n j
      obtain ⟨ha', hY⟩ := tilt_top_readout_aemeasurable M n m L c hn hLc hLm e' he' obs a b j ha hb hj
      have hnorm := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable
      exact ((hnorm.comp_aemeasurable ha').add (hY.div_const _)).pow_const _
    · have hpoint (j : Fin d → ℤ) (hj : j ∈ cellIndex d n (c - 2)) (ω : ℤ → ShellField d) :
          let y := z' + triadicLatticePoint n j
          2 * F ω z' y ≤ A ω z' y + U ω * N ω z' y := by
        intro y
        have h := top_envelope M n e' obs hp hγ m L c hn hLc hLm a b j ha hb hj he' ω
        have he (v : ℝ) : 2 * (v / (2 * p * Real.sqrt γ)) = v / s := by
          rw [show 2 * p * Real.sqrt γ = s * 2 by dsimp only [s]; ring, ← div_div]
          ring
        dsimp only [F]
        rw [mul_add, he]
        exact h
      refine (tilt_lintegral_lattice_rpow_le (by omega) z' (by linarith)
        (fun ω ↦ F ω z') (fun ω ↦ A ω z') (fun ω y ↦ U ω * N ω z' y)
        (fun ω y ↦ hF₀ ω z' y) (fun ω y ↦ tiltEnvelopeB_nonneg M n m L c e' obs hs z z' y ω)
        (fun ω y ↦ mul_nonneg (hU₀ ω) (hN₀ ω z' y)) hpoint hB.1
        (fun j hj ↦ hU.mul (hNmeas j hj))).trans ?_
      apply le_trans ((ENNReal.div_le_iff (by norm_num) (by simp)).2 (by
        conv_lhs => rw [← mul_one (_ + _)]
        exact mul_le_mul' le_rfl (by norm_num : (1 : ℝ≥0∞) ≤ 2)))
      refine (add_le_add hB.2 hprod).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hE.le, ← add_mul, ← ENNReal.ofReal_add hBpos.le (mul_nonneg hE.le hD.le)]

end

end AZCondensed.Slopes
