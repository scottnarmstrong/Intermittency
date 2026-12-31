module

public import AZCondensed.TwoLevel.StartupB.TopVariables
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.TwoLevel.StartupB.ObservationBound
import AZCondensed.TwoLevel.StartupB.Measurable
import AZCondensed.TwoLevel.StartupB.AffineReadout
import AZCondensed.TwoLevel.StartupB.Moments
import AZCondensed.TwoLevel.StartupB.TopAverage
import AZCondensed.TwoLevel.StartupB.Identities
import AZCondensed.Prelim.Grid.Partition
import Algsuperdiff.Section5.Support.ZeroTraceSupNorm
import Algsuperdiff.Section3.Provider.Corrector.FreshShellDecorrelation

/-! # Integrability of the Taylor expansion on the top triple -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Provider.Annular Algsuperdiff.Section5.Support
open scoped ENNReal Pointwise

namespace AZCondensed.TwoLevel

variable {d : ℕ}

private theorem startup_fresh_interior {x : Vec d} {m : ℤ} {V : Set (Vec d)}
    (hV : V ⊆ cube x (m - 2)) :
    V ⊆ cube x m ∧
      ∀ y ∈ V, ∀ b ∈ frontier (cube x m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (y - b) := by
  refine ⟨hV.trans ?_, ?_⟩
  · rw [Prelim.cube_subset_cube_iff (by omega), sub_self, norm_zero, mul_zero, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · intro y hy b hb
    have H (k : ℤ) : cube x k = cubeSetAt x k := by
      ext t
      rw [Prelim.mem_cube_iff_coord, mem_cubeSetAt_iff_forall_coord]
      simp only [abs_lt]
      constructor <;> intro ht i <;> obtain ⟨h₁, h₂⟩ := ht i <;>
        exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
    have hy' := hV hy
    rw [H, mem_cubeSetAt_iff_norm_sub_lt] at hy'
    rw [H, mem_frontier_cubeSetAt_iff] at hb
    have ht := norm_sub_norm_le (b - x) (y - x)
    rw [sub_sub_sub_cancel_right, norm_sub_rev b y] at ht
    have hpow : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
      rw [show m = 2 + (m - 2) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      norm_num
    exact (show (3 : ℝ) ^ m / 4 ≤ ‖y - b‖ by linarith only [ht, hy', hb, hpow,
      (show 0 ≤ (3 : ℝ) ^ (m - 2) by positivity)]).trans (Provider.Corrector.norm_le_vecNorm _)

private theorem startup_grid_cell {k l : ℤ} (hkl : k ≤ l) (x : Vec d)
    (a : Fin d → ℤ) (ha : a ∈ latticeCubeFinset d k l) :
    cube (x + triadicLatticePoint k a) k ⊆ cube x l :=
  (Prelim.cube_subset_cube_iff hkl _ _).2 (by
    rw [add_sub_cancel_left]
    exact Prelim.latticePoint_margin hkl ((mem_latticeCubeFinset_iff hkl a).1 ha))

private theorem startup_enlarge_cube_subset {l m : ℤ} {x z : Vec d} (hl : l ≤ m)
    (h : cube z (l - 2) ⊆ cube x (m - 2)) : cube z l ⊆ cube x m := by
  apply (Prelim.cube_subset_cube_iff hl _ _).2
  have hh := (Prelim.cube_subset_cube_iff (by omega : l - 2 ≤ m - 2) _ _).1 h
  have hpow : (3 : ℝ) ^ (l - 2) ≤ 3 ^ (m - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [show l = l - 2 + 2 by omega, show m = m - 2 + 2 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
    zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  norm_num
  linarith only [hh, hpow]

private theorem startup_freshPair_memLp [NeZero d] (M : ABKModel d) (x z : Vec d) (m L : ℤ)
    (hA : AEStronglyMeasurable (fun ω ↦ volumeAverageMat (cube z (L - 2))
      (freshTensor M x m (m - L).toNat ω)) M.P.toMeasure)
    (hB : ∀ q : ℝ, 1 ≤ q → eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm
      (volumeAverageMat (cube z (L - 2)) (freshTensor M x m (m - L).toNat ω)))
      (ENNReal.ofReal q) M.P.toMeasure < ⊤) :
    AEMeasurable (freshPairMatrix M x z m L) M.P.toMeasure ∧
      ∀ q : ℝ, 1 ≤ q → MemLp (fun ω ↦ Book.Ch02.matrixOperatorNorm
        (freshPairMatrix M x z m L ω)) (ENNReal.ofReal q) M.P.toMeasure := by
  let A (ω : ℤ → ShellField d) := volumeAverageMat (cube z (L - 2))
    (freshTensor M x m (m - L).toNat ω)
  have hc := ShellField.continuous_matrixOperatorNorm (d := d)
  have hm : AEMeasurable (freshPairMatrix M x z m L) M.P.toMeasure :=
    aemeasurable_const.add hA.aemeasurable
  refine ⟨hm, fun q hq ↦ ?_⟩
  have ha : MemLp (fun ω ↦ Book.Ch02.matrixOperatorNorm (A ω)) (ENNReal.ofReal q) M.P.toMeasure :=
    hB q hq
  refine ((memLp_const (1 : ℝ)).add ha).mono' (hc.measurable.comp_aemeasurable hm).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Book.Ch02.matrixOperatorNorm_nonneg _)]
  have h := Book.Ch02.matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub
    (1 + A ω) (1 : Mat d)
  simpa only [freshPairMatrix, A, Pi.add_apply, add_sub_cancel_left, Book.Ch02.matrixOperatorNorm_one] using h

/-- Section 8.1 (integrability). The maximum principle and the finite moments of the two fresh
matrices control the affine slope, the observed remainder, and all terms of the top expansion. -/
theorem top_expansion_integrable_of_inputs [NeZero d]
    (cstar : ℝ)
    (e_max_general_observation :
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
        C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K)))
    (e_inc_vector : ∀ {d : ℕ} (M : ABKModel d)
      (n m : ℤ) (z y e' ξ : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2))
      (obs : Observation d n)
      (_he : obs.isSome → Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d),
      vecDot (observationVector M n e' obs z m y ω) ξ =
        observationValue n e' obs y
          (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
          (harmonicCubeGrad M z m ω ξ))
    (e_g_fresh_moments :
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
      B ≤ C' * Real.sqrt (q * γ * g) * (3 : ℝ) ^ (γ * g)) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n m L c : ℤ), n + 2 ≤ c → c ≤ L → L ≤ m →
    ∀ (p : ℝ), 2 ≤ p → ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      Integrable (topPowerIntegrand M n e' obs p m L c) M.P.toMeasure ∧
      Integrable (topMeanIntegrand M n e' obs p m L c) M.P.toMeasure ∧
      Integrable (firstVariationIntegrand M n e' obs p m L c) M.P.toMeasure ∧
      Integrable (fun ω ↦ topPowerIntegrand M n e' obs p m L c ω -
        topMeanIntegrand M n e' obs p m L c ω - firstVariationIntegrand M n e' obs p m L c ω)
        M.P.toMeasure ∧
      Integrable (topDefectIntegrand M n e' obs p m L c) M.P.toMeasure ∧
      Integrable (topQuadraticIntegrand M n e' obs p m L c) M.P.toMeasure := by
  obtain ⟨_, _, γ₀, _, _, hγ₀, _, hfresh⟩ := e_g_fresh_moments
  refine ⟨γ₀, hγ₀, fun γ hγ hγ' M hM hR n m L c hn hc hL p hp e' he' obs ↦ ?_⟩
  let μ := M.P.toMeasure
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hPair (x z : Vec d) (t s : ℤ) (hsub : cube z (s - 2) ⊆ cube x (t - 2)) :
      AEMeasurable (freshPairMatrix M x z t s) μ ∧
        ∀ q : ℝ, 1 ≤ q → MemLp (fun ω ↦ Book.Ch02.matrixOperatorNorm
          (freshPairMatrix M x z t s ω)) (ENNReal.ofReal q) μ := by
    obtain ⟨hv, hint⟩ := startup_fresh_interior hsub
    have hu := (Model.cube_isDomain z (s - 2)).1.measurableSet
    have hvol : 0 < volume (cube z (s - 2)) := by
      refine (ENNReal.toReal_pos_iff.1 ?_).1
      rw [Prelim.volume_cube_toReal]
      positivity
    have h := hfresh γ hγ hγ' M hM hR x t (t - s).toNat (cube z (s - 2))
      hu.nullMeasurableSet hv hvol hint
    exact startup_freshPair_memLp M x z t s (h 1 le_rfl).1
      (fun q hq ↦ (h q hq).2.1.trans_lt ENNReal.ofReal_lt_top)
  have hObs (t : ℤ) (ht : n + 2 ≤ t) (x y : Vec d) (hy : y ∈ cube x (t - 2))
      (hx : x ∈ Set.range (triadicLatticePoint (d := d) (t - 2)))
      (hy' : y ∈ Set.range (triadicLatticePoint (d := d) n)) :
      AEMeasurable (observationVector M n e' obs x t y) μ ∧
        ∀ q : ℝ, 1 ≤ q → MemLp (fun ω ↦ Book.Ch02.vecNorm
          (observationVector M n e' obs x t y ω)) (ENNReal.ofReal q) μ := by
    have hm := measurable_startup_observation_of_inner M n t x y e' obs ht hy he'
    obtain ⟨C, _hC, hB⟩ := startup_observation_bounded_of_inputs e_max_general_observation M n t x y e' ht
      (by obtain ⟨i, hi⟩ := hx; exact ⟨i, hi.symm⟩)
      (by obtain ⟨i, hi⟩ := hy'; exact ⟨i, hi.symm⟩) hy he' obs
    have hN : Continuous (Book.Ch02.vecNorm (d := d)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm
    exact ⟨hm.aemeasurable, fun _ _ ↦ MemLp.of_bound (hN.measurable.comp hm).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Book.Ch02.vecNorm_nonneg _)]
        exact hB ω)⟩
  have hcell (i : Fin d → ℤ) (hi : i ∈ latticeCubeFinset d (L - 2) (m - 2))
      (j : Fin d → ℤ) (hj : j ∈ latticeCubeFinset d (c - 2) (L - 2))
      (k : Fin d → ℤ) (hk : k ∈ latticeCubeFinset d n (c - 2)) :
      let z := triadicLatticePoint (L - 2) i
      let z' := z + triadicLatticePoint (c - 2) j
      let y := z' + triadicLatticePoint n k
      let a := fun ω ↦ topObservationA M n e' obs m L c z z' y ω
      let w := fun ω ↦ topObservationW M n e' obs m L z y ω
      let β := fun ω ↦ topObservationBeta M n e' obs m L z y ω
      let D := fun ω ↦ defectObservation M n e' obs m L c z z' y ω
      let s := fun ω ↦ matVecMul (matTranspose (twoLevelSigma M m L c z z' ω))
        (observationVector M n e' obs z' c y ω)
      let Y := fun ω ↦ topObservationRadius M n e' obs m L c z z' y ω
      Integrable (fun ω ↦ Book.Ch02.vecNorm (w ω + β ω) ^ p) μ ∧
      Integrable (fun ω ↦ Book.Ch02.vecNorm (w ω) ^ p) μ ∧
      Integrable (fun ω ↦ Book.Ch02.vecNorm (a ω) ^ (p - 2) * vecDot (a ω) (s ω)) μ ∧
      Integrable (fun ω ↦ Book.Ch02.vecNorm (a ω) ^ (p - 1) * Book.Ch02.vecNorm (D ω)) μ ∧
      Integrable (fun ω ↦ (Book.Ch02.vecNorm (a ω) + Y ω) ^ (p - 2) * Y ω ^ 2) μ := by
    intro z z' y a w β D s Y
    have hmid : cube z (L - 2) ⊆ cube 0 (m - 2) := by
      simpa only [zero_add] using startup_grid_cell (by omega : L - 2 ≤ m - 2) (0 : Vec d) i hi
    have hlo := startup_grid_cell (show c - 2 ≤ L - 2 by omega) z j hj
    have hycell := startup_grid_cell (show n ≤ c - 2 by omega) z' k hk
    have hyc : y ∈ cube z' (c - 2) := by
      apply hycell
      change y ∈ cube y n
      rw [Prelim.mem_cube_iff_coord]
      intro i
      rw [sub_self, abs_zero]
      positivity
    have hz' : z' ∈ Set.range (triadicLatticePoint (d := d) (c - 2)) := by
      rw [← Prelim.range_latticePoint_add_eq (show c - 2 ≤ L - 2 by omega) i]
      exact ⟨j, rfl⟩
    have hy : y ∈ Set.range (triadicLatticePoint (d := d) n) := by
      obtain ⟨u, hu⟩ := hz'
      rw [← Prelim.range_latticePoint_add_eq (show n ≤ c - 2 by omega) u]
      exact ⟨k, by rw [hu]⟩
    have hz₀ : (0 : Vec d) ∈ Set.range (triadicLatticePoint (d := d) (m - 2)) :=
      ⟨0, by funext l; simp [triadicLatticePoint]⟩
    obtain ⟨hη₁, lη₁⟩ := hObs m (by omega) 0 y (hmid (hlo hyc)) hz₀ hy
    obtain ⟨hη₂, lη₂⟩ := hObs L (by omega) z y (hlo hyc) ⟨i, rfl⟩ hy
    obtain ⟨hη₃, lη₃⟩ := hObs c hn z' y hyc hz' hy
    obtain ⟨hP, lP⟩ := hPair 0 z m L hmid
    obtain ⟨hQ, lQ⟩ := hPair z z' L c hlo
    have hnest₁ := startup_enlarge_cube_subset hL hmid
    have hnest₂ := startup_enlarge_cube_subset hc hlo
    have hSigma := startup_twoLevelSigma_aemeasurable M m L c z z' hnest₁ hnest₂ hP
    obtain ⟨C, _hC, hSigmaB⟩ := startup_twoLevelSigma_bound M m L c z z' hnest₁ hnest₂
    have lSigma (q : ℝ) (hq : 1 ≤ q) : MemLp (fun ω ↦ Book.Ch02.matrixOperatorNorm (twoLevelSigma M m L c z z' ω))
        (ENNReal.ofReal q) μ :=
      (((memLp_const (1 : ℝ)).add (lP q hq)).const_smul C).mono'
        (ShellField.continuous_matrixOperatorNorm.measurable.comp_aemeasurable hSigma).aestronglyMeasurable
        (ae_of_all μ fun ω ↦ by rw [Real.norm_of_nonneg (Book.Ch02.matrixOperatorNorm_nonneg _)]; exact hSigmaB ω)
    have htrans {T : (ℤ → ShellField d) → Mat d} {v : (ℤ → ShellField d) → Vec d}
        (hT : AEMeasurable T μ) (hv : AEMeasurable v μ) :
        AEMeasurable (fun ω ↦ matVecMul (matTranspose (T ω)) (v ω)) μ :=
      (continuous_fst.matrix_transpose.matrix_mulVec continuous_snd :
        Continuous (fun t : Mat d × Vec d ↦ t.1.transpose.mulVec t.2)).measurable.comp_aemeasurable
        (hT.prodMk hv)
    have hw : AEMeasurable w μ := htrans hP hη₂
    have lw (q : ℝ) (hq : 1 ≤ q) : MemLp (fun ω ↦ Book.Ch02.vecNorm (w ω)) (ENNReal.ofReal q) μ :=
      startup_moments_transpose_mulVec hP hη₂ lP lη₂ hq
    have hs : AEMeasurable s μ := htrans hSigma hη₃
    have ls (q : ℝ) (hq : 1 ≤ q) : MemLp (fun ω ↦ Book.Ch02.vecNorm (s ω)) (ENNReal.ofReal q) μ :=
      startup_moments_transpose_mulVec hSigma hη₃ lSigma lη₃ hq
    have ha_eq : a = fun ω ↦ (freshPairMatrix M 0 z m L ω).transpose.mulVec
        ((freshPairMatrix M z z' L c ω).transpose.mulVec (observationVector M n e' obs z' c y ω)) := by
      funext ω
      simp only [a, topObservationA, topFreshProduct, matTranspose, Matrix.transpose_mul]
      exact (Matrix.mulVec_mulVec (observationVector M n e' obs z' c y ω)
        (freshPairMatrix M 0 z m L ω).transpose (freshPairMatrix M z z' L c ω).transpose).symm
    have ha : AEMeasurable a μ := by
      rw [ha_eq]
      exact htrans hP (htrans hQ hη₃)
    have la (q : ℝ) (hq : 1 ≤ q) : MemLp (fun ω ↦ Book.Ch02.vecNorm (a ω)) (ENNReal.ofReal q) μ := by
      rw [ha_eq]
      exact startup_moments_transpose_mulVec hP (htrans hQ hη₃) lP
        (fun _ hr ↦ startup_moments_transpose_mulVec hQ hη₃ lQ lη₃ hr) hq
    have hβ : AEMeasurable β μ := hη₁.sub hw
    have lβ (q : ℝ) (hq : 1 ≤ q) : MemLp (fun ω ↦ Book.Ch02.vecNorm (β ω)) (ENNReal.ofReal q) μ :=
      startup_moments_vec_sub hη₁ hw (lη₁ q hq) (lw q hq)
    have hD (ω : ℤ → ShellField d) : D ω = β ω - s ω := by
      have h := observation_pair_decomposition_of_inputs e_inc_vector M n m L c hn hc hL i j k
        ((mem_latticeCubeFinset_iff (show L - 2 ≤ m - 2 by omega) i).1 hi)
        ((mem_latticeCubeFinset_iff (show c - 2 ≤ L - 2 by omega) j).1 hj)
        ((mem_latticeCubeFinset_iff (show n ≤ c - 2 by omega) k).1 hk) e' he' obs ω
      change β ω = s ω + D ω at h
      rw [h, add_sub_cancel_left]
    have lD (q : ℝ) (hq : 1 ≤ q) : MemLp (fun ω ↦ Book.Ch02.vecNorm (D ω)) (ENNReal.ofReal q) μ := by
      simp_rw [hD]
      exact startup_moments_vec_sub hβ hs (lβ q hq) (ls q hq)
    have lY (q : ℝ) (hq : 1 ≤ q) : MemLp Y (ENNReal.ofReal q) μ := by
      simp only [Y, topObservationRadius_eq]
      exact (startup_moments_vec_sub hw ha (lw q hq) (la q hq)).add (lβ q hq)
    have hY₀ (ω : ℤ → ShellField d) : 0 ≤ Y ω :=
      add_nonneg (Book.Ch02.vecNorm_nonneg _) (Book.Ch02.vecNorm_nonneg _)
    have hpow (ω : ℤ → ShellField d) :
        w ω + β ω = observationVector M n e' obs 0 m y ω := by
      dsimp only [β, topObservationBeta, w]
      exact add_sub_cancel _ _
    simp_rw [hpow]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals apply memLp_one_iff_integrable.1; rw [← ENNReal.ofReal_one]
    · exact startup_moments_rpow (fun _ ↦ Book.Ch02.vecNorm_nonneg _) lη₁ hp0 le_rfl
    · exact startup_moments_rpow (fun _ ↦ Book.Ch02.vecNorm_nonneg _) lw hp0 le_rfl
    · exact startup_moments_mul
        (fun _ hq ↦ startup_moments_rpow (fun _ ↦ Book.Ch02.vecNorm_nonneg _) la (sub_nonneg.mpr hp) hq)
        (fun _ hq ↦ startup_moments_vec_dot ha hs la ls hq) le_rfl
    · exact startup_moments_mul
        (fun _ hq ↦ startup_moments_rpow (fun _ ↦ Book.Ch02.vecNorm_nonneg _) la (by linarith only [hp]) hq)
        lD le_rfl
    · have hY₂ (q : ℝ) (hq : 1 ≤ q) : MemLp (fun ω ↦ Y ω ^ 2) (ENNReal.ofReal q) μ := by
        simpa only [Real.rpow_two] using startup_moments_rpow hY₀ lY (by norm_num : 0 ≤ (2 : ℝ)) hq
      exact startup_moments_mul
        (fun _ hq ↦ startup_moments_rpow (fun ω ↦ add_nonneg (Book.Ch02.vecNorm_nonneg _) (hY₀ ω))
          (fun r hr ↦ (la r hr).add (lY r hr)) (sub_nonneg.mpr hp) hq) hY₂ le_rfl
  let hn' : n ≤ c - 2 := by omega
  have hF : Integrable (topPowerIntegrand M n e' obs p m L c) μ :=
    integrable_tripleAverage hn' hc hL _ fun i hi j hj k hk ↦ (hcell i hi j hj k hk).1
  have hG : Integrable (topMeanIntegrand M n e' obs p m L c) μ :=
    integrable_tripleAverage hn' hc hL _ fun i hi j hj k hk ↦ (hcell i hi j hj k hk).2.1
  have hH : Integrable (firstVariationIntegrand M n e' obs p m L c) μ :=
    (integrable_tripleAverage hn' hc hL _ fun i hi j hj k hk ↦ (hcell i hi j hj k hk).2.2.1).const_mul p
  exact ⟨hF, hG, hH, (hF.sub hG).sub hH,
    integrable_tripleAverage hn' hc hL _ fun i hi j hj k hk ↦ (hcell i hi j hj k hk).2.2.2.1,
    integrable_tripleAverage hn' hc hL _ fun i hi j hj k hk ↦ (hcell i hi j hj k hk).2.2.2.2⟩

end AZCondensed.TwoLevel
