module

public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
public import AZCondensed.Frozen.Defs.freshPairMatrix
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Prelim.Cubes.Volume
public import AZCondensed.Prelim.Grid.Cover
import AZCondensed.Model.Solution.SlopeLinearity
import AZCondensed.Model.Solution.InteriorRepresentative
import AZCondensed.Prelim.AffineFit.Formula
import Algsuperdiff.Section5.Support.SolutionSelector
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Algsuperdiff.Section4.Provider.ExcessDecay.MeanControlReduction

/-! # Mean-matched affine approximation on the observation region

Adapted from `AnomalousScaling/Ext/Increment/Telescope.lean`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.Schauder
open Filter Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported (shrinkingAverageLimit)
open scoped ENNReal Pointwise Matrix.Norms.Elementwise Topology

namespace AZCondensed.Startup

variable {d : ℕ}

noncomputable section

/-- The affine approximation (A) in the first-scales proof, with its
constant fixed by matching the mean on the observation cube of scale (n+2). -/
@[expose] def startupAffine (M : ABKModel d) (n : ℤ) (g : ℕ) (y : Vec d)
    (ξ : Vec d) (ω : ℤ → ShellField d) : Vec d → ℝ :=
  let m := n + 2 + (g : ℤ)
  let t := matVecMul (freshPairMatrix M 0 y m (n + 2) ω) ξ
  affineEval (volumeAverage (cube y (n + 2))
    (fun x ↦ harmonicCubeFun M 0 m ω ξ x - vecDot t x)) t

/-- The parent observation cube lies in the Dirichlet cube. -/
theorem startup_parent_subset {n : ℤ} {g : ℕ} {a : Fin d → ℤ}
    (ha : a ∈ cellIndex d n (n + 2 + (g : ℤ) - 2)) :
    cube (triadicLatticePoint n a) (n + 2) ⊆ cube (0 : Vec d) (n + 2 + (g : ℤ)) := by
  have hm := Prelim.latticePoint_margin (show n ≤ n + 2 + (g : ℤ) - 2 by omega) ha
  have hpow : (3 : ℝ) ^ n ≤ 3 ^ (n + (g : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [Prelim.cube_subset_cube_iff (by omega), sub_zero]
  rw [show n + 2 + (g : ℤ) = n + (g : ℤ) + 2 by omega,
    zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0) n 2]
  norm_num only [zpow_ofNat, Nat.reducePow] at ⊢
  rw [show n + 2 + (g : ℤ) - 2 = n + (g : ℤ) by omega] at hm
  linarith only [hm, hpow]

/-- Each scale-`n` cube centred in the observation region lies in the parent observation cube. -/
theorem startup_child_subset {n : ℤ} {x y : Vec d}
    (hx : x ∈ Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n)) :
    cube x n ⊆ cube y (n + 2) := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  rw [Prelim.cube_subset_cube_iff (by omega), zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  norm_num
  have h : (0 : ℝ) < 3 ^ n := by positivity
  linarith only [hx, h]

private theorem startup_memLp_affine (y : Vec d) (i : ℤ) (c : ℝ) (t : Vec d) :
    MemLp (affineEval c t) 2 (volume.restrict (cube y i)) := by
  rw [Prelim.cube_eq_axisCube]
  exact memLp_affineEval_of_sandwich (by positivity)
    (measurableSet_axisCube _ _) Set.Subset.rfl c t

private theorem startup_volume_pos (y : Vec d) (i : ℤ) :
    0 < (volume (cube y i)).toReal := by
  rw [Prelim.volume_cube_toReal]
  positivity

private theorem startup_mean_and_excess (y x : Vec d) (n : ℤ)
    (hx : x ∈ Metric.closedBall y (5 / 6 * (3 : ℝ) ^ n))
    (F : Vec d → ℝ) (hF : MemLp F 2 (volume.restrict (cube y (n + 2)))) (t : Vec d) :
    let U := cube y (n + 2)
    let A := affineEval (volumeAverage U (fun w ↦ F w - vecDot t w)) t
    let V := cube x n
    |volumeAverage V (fun w ↦ F w - A w)| ≤
      (3 : ℝ) ^ ((d : ℝ) + 2) * (3 : ℝ) ^ n * oscillationScaled (n + 2) U (fun w ↦ F w - A w) ∧
    affineExcessScaled n V F ≤
      (3 : ℝ) ^ ((d : ℝ) + 2) * oscillationScaled (n + 2) U (fun w ↦ F w - A w) := by
  intro U A V
  have hU : 0 < (volume U).toReal := startup_volume_pos _ _
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 (ENNReal.toReal_pos_iff.mp hU).2.ne
  have ht : MemLp (vecDot t) 2 (volume.restrict U) := by
    have he : affineEval 0 t = vecDot t := funext fun w ↦ by rw [affineEval, zero_add]
    rw [← he]
    exact startup_memLp_affine y (n + 2) 0 t
  let c := volumeAverage U (fun w ↦ F w - vecDot t w)
  have hc : MemLp (fun w ↦ F w - vecDot t w) 2 (volume.restrict U) := hF.sub ht
  have hA : MemLp A 2 (volume.restrict U) := startup_memLp_affine _ _ _ _
  have hres : MemLp (fun w ↦ F w - A w) 2 (volume.restrict U) := hF.sub hA
  have hz : volumeAverage U (fun w ↦ F w - A w) = 0 := by
    change volumeAverage U (fun w ↦ F w - affineEval c t w) = 0
    have he : (fun w ↦ F w - affineEval c t w) = fun w ↦ (F w - vecDot t w) - c := by
      funext w
      dsimp [affineEval]
      ring
    rw [he, volumeAverage_sub_const_eq hU (ENNReal.toReal_pos_iff.mp hU).2.ne
      (hc.integrable one_le_two), sub_self]
  have hsub : V ⊆ U := startup_child_subset hx
  have hcomp := Prelim.cube_local_volume_comparison y x (n + 2) n hsub (fun w ↦ F w - A w) hres
  have hcompF := (Prelim.cube_local_volume_comparison y x (n + 2) n hsub F hF).1
  have hd : ((n + 2 : ℤ) : ℝ) - (n : ℝ) = 2 := by push_cast; ring
  have hfactor : (1 + (d : ℝ) / 2) * 2 = (d : ℝ) + 2 := by ring
  have hfactor' : (d : ℝ) * 2 / 2 = (d : ℝ) := by ring
  have hmean := hcomp.2.2
  rw [hz, sub_zero, hd, hfactor', zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)] at hmean
  rw [hd, hfactor] at hcompF
  constructor
  · convert hmean using 1
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_ofNat]
    ring
  · apply hcompF.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold affineExcessScaled oscillationScaled
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [hz]
    simp only [sub_zero]
    exact affineExcessRaw_le_affineDistOn U F c t

/-- Lemma 7.4 (initial excess). The mean of the defect on the fine cube and the affine excess there
are controlled by the oscillation of the mean-matched defect on the observation cube. -/
theorem startup_initial_excess (M : ABKModel d) (n : ℤ) (g : ℕ)
    (a : Fin d → ℤ) (ha : a ∈ cellIndex d n (n + 2 + (g : ℤ) - 2))
    (ξ : Vec d) (ω : ℤ → ShellField d) (x : Vec d)
    (hx : x ∈ Metric.closedBall (triadicLatticePoint n a) (5 / 6 * (3 : ℝ) ^ n)) :
    let y := triadicLatticePoint n a
    let F := harmonicCubeFun M 0 (n + 2 + (g : ℤ)) ω ξ
    let A := startupAffine M n g y ξ ω
    |volumeAverage (cube x n) (fun w ↦ F w - A w)| ≤
      (3 : ℝ) ^ ((d : ℝ) + 2) * (3 : ℝ) ^ n *
        oscillationScaled (n + 2) (cube y (n + 2)) (fun w ↦ F w - A w) ∧
    affineExcessScaled n (cube x n) F ≤
      (3 : ℝ) ^ ((d : ℝ) + 2) *
        oscillationScaled (n + 2) (cube y (n + 2)) (fun w ↦ F w - A w) := by
  intro y F A
  have hF := (harmonicCubeFun_memLp M 0 (n + 2 + (g : ℤ)) ω ξ).mono_measure
    (Measure.restrict_mono (startup_parent_subset ha) le_rfl)
  exact startup_mean_and_excess y x n hx F hF _

private theorem startup_cube_mean_affine (x : Vec d) (i : ℤ) (c : ℝ) (t : Vec d) :
    volumeAverage (cube x i) (affineEval c t) = affineEval c t x := by
  rw [Prelim.cube_eq_axisCube, volumeAverage_axisCube_affineEval _ (by positivity)]
  congr 1
  funext k
  change x k - (3 : ℝ) ^ i / 2 + (3 : ℝ) ^ i / 2 = x k
  ring

private theorem startup_concentric_subset (x : Vec d) {i j : ℤ} (hij : i ≤ j) :
    cube x i ⊆ cube x j := by
  rw [Prelim.cube_subset_cube_iff hij, sub_self, norm_zero, mul_zero, sub_nonneg]
  exact zpow_le_zpow_right₀ (by norm_num) hij

private theorem startup_adjacent_mean (x : Vec d) (i : ℤ) (F : Vec d → ℝ)
    (hF : MemLp F 2 (volume.restrict (cube x i))) :
    |volumeAverage (cube x i) F - volumeAverage (cube x (i - 1)) F| ≤
      (3 : ℝ) ^ ((d : ℝ) / 2) * (3 : ℝ) ^ i * affineExcessScaled i (cube x i) F := by
  let U := cube x i
  let V := cube x (i - 1)
  let p := affineMinimizerPair U F
  let L := affineEval p.1 p.2
  obtain ⟨hmean, _, hunique, _⟩ := Prelim.affineMinimizerPair_cube_formula x i F hF
  have hmin : IsAffineMinimizer U F p.1 p.2 := isAffineMinimizer_affineMinimizerPair hunique.exists
  have hL : MemLp L 2 (volume.restrict U) := startup_memLp_affine _ _ _ _
  have hsub : V ⊆ U := startup_concentric_subset x (by omega)
  have hFv := hF.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hLv := hL.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hU := startup_volume_pos x i
  have hV := startup_volume_pos x (i - 1)
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 (ENNReal.toReal_pos_iff.mp hU).2.ne
  have : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 (ENNReal.toReal_pos_iff.mp hV).2.ne
  have hres := hF.sub hL
  have hresv := hFv.sub hLv
  have hmV : MeasurableSet V := by
    change MeasurableSet (cube x (i - 1))
    rw [Prelim.cube_eq_axisCube]
    exact measurableSet_axisCube _ _
  have h := (abs_volumeAverage_le_normalizedL2On hmV hV
    (hresv.integrable one_le_two) hresv.integrable_sq).trans
      (normalizedL2On_le_of_subset hsub hU hV hres.integrable_sq)
  change |volumeAverage V (fun w ↦ F w - L w)| ≤ _ at h
  rw [volumeAverage_sub_eq (hFv.integrable one_le_two) (hLv.integrable one_le_two)] at h
  change |volumeAverage V F - volumeAverage V (affineEval p.1 p.2)| ≤ _ at h
  rw [show V = cube x (i - 1) from rfl, startup_cube_mean_affine] at h
  change affineEval p.1 p.2 x = volumeAverage U F at hmean
  rw [hmean, abs_sub_comm, show U = cube x i from rfl, Prelim.volume_cube_toReal,
    Prelim.volume_cube_toReal, ← div_pow, ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0),
    show i - (i - 1) = 1 by omega, zpow_one] at h
  have hroot : Real.sqrt ((3 : ℝ) ^ d) = (3 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  rw [hroot] at h
  rw [affineExcessScaled, ← mul_assoc, mul_assoc ((3 : ℝ) ^ ((d : ℝ) / 2)),
    ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, mul_one]
  exact h.trans_eq (congrArg ((3 : ℝ) ^ ((d : ℝ) / 2) * ·) hmin)

private theorem startup_cube_eq_ball [NeZero d] (x : Vec d) (i : ℤ) :
    cube x i = Metric.ball x ((3 : ℝ) ^ i / 2) := by
  ext w
  rw [Prelim.mem_cube_iff_coord, Metric.mem_ball,
    dist_pi_lt_iff (by positivity : 0 < (3 : ℝ) ^ i / 2)]
  simp only [Real.dist_eq]
  rw [show (1 / 2 : ℝ) * (3 : ℝ) ^ i = (3 : ℝ) ^ i / 2 by ring]

private theorem startup_mean_limit (M : ABKModel d) (m n : ℤ) (x : Vec d)
    (hsub : cube x n ⊆ cube (0 : Vec d) m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    Tendsto (fun k : ℕ ↦ volumeAverage (cube x (n - (k : ℤ))) (harmonicCubeFun M 0 m ω ξ))
      atTop (𝓝 (shrinkingAverageLimit (harmonicCubeFun M 0 m ω ξ) x)) := by
  have := neZero_of_model M
  let F := harmonicCubeFun M 0 m ω ξ
  let v := shrinkingAverageLimit F
  have hv := harmonicCubeFun_continuousRepresentative M 0 m ω ξ
  have hx : x ∈ cube (0 : Vec d) m := hsub (Prelim.mem_cube_iff_coord.2 fun _ ↦ by
    rw [sub_self, abs_zero]; positivity)
  have hr : Tendsto (fun k : ℕ ↦ (3 : ℝ) ^ (n - (k : ℤ)) / 2) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (3 : ℝ)⁻¹ by norm_num)
      (show (3 : ℝ)⁻¹ < 1 by norm_num)).const_mul ((3 : ℝ) ^ n / 2)
    convert h using 1
    · funext k
      rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, inv_pow, div_eq_mul_inv]
      ring
    · simp
  have h := tendsto_setAverage_ball_of_continuousOn (Model.cube_isDomain (0 : Vec d) m).1
    hv.1 hx (fun k ↦ show (0 : ℝ) < 3 ^ (n - (k : ℤ)) / 2 by positivity) hr
  refine h.congr ?_
  intro k
  rw [← startup_cube_eq_ball, setAverage_eq]
  change ((volume (cube x (n - (k : ℤ)))).toReal)⁻¹ *
    (∫ w in cube x (n - (k : ℤ)), v w) = _
  unfold volumeAverage
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    ((startup_concentric_subset x (show n - (k : ℤ) ≤ n by omega)).trans hsub) hv.2)

/-- Equation (7.40). The pointwise defect of the continuous representative is bounded by the initial
oscillation plus the weighted sum of the excesses at every finer scale. -/
theorem startup_pointwise_telescoping (M : ABKModel d) (n : ℤ) (g : ℕ)
    (a : Fin d → ℤ) (ha : a ∈ cellIndex d n (n + 2 + (g : ℤ) - 2))
    (ξ : Vec d) (ω : ℤ → ShellField d) (x : Vec d)
    (hx : x ∈ Metric.closedBall (triadicLatticePoint n a) (5 / 6 * (3 : ℝ) ^ n)) :
    let y := triadicLatticePoint n a
    let F := harmonicCubeFun M 0 (n + 2 + (g : ℤ)) ω ξ
    let A := startupAffine M n g y ξ ω
    ENNReal.ofReal |shrinkingAverageLimit F x - A x| ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) + 2) * (3 : ℝ) ^ n *
        oscillationScaled (n + 2) (cube y (n + 2)) (fun w ↦ F w - A w)) +
      ∑' k : ℕ, ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) / 2) *
        (3 : ℝ) ^ (n - (k : ℤ)) * affineExcessScaled (n - (k : ℤ)) (cube x (n - (k : ℤ))) F) := by
  intro y F A
  let m := n + 2 + (g : ℤ)
  let V := cube x n
  let μ := volume.restrict V
  have hsub := (startup_child_subset hx).trans (startup_parent_subset ha)
  have hF := (harmonicCubeFun_memLp M 0 m ω ξ).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hV := startup_volume_pos x n
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (ENNReal.toReal_pos_iff.mp hV).2.ne
  have hA : MemLp A 2 μ := by
    unfold A startupAffine
    exact startup_memLp_affine _ _ _ _
  have hmean := (startup_initial_excess M n g a ha ξ ω x hx).1
  have he : |volumeAverage V F - A x| ≤
      (3 : ℝ) ^ ((d : ℝ) + 2) * (3 : ℝ) ^ n *
        oscillationScaled (n + 2) (cube y (n + 2)) (fun w ↦ F w - A w) := by
    change |volumeAverage V (fun w ↦ F w - A w)| ≤ _ at hmean
    rw [volumeAverage_sub_eq (hF.integrable one_le_two) (hA.integrable one_le_two)] at hmean
    have ha' : volumeAverage V A = A x := by
      unfold A startupAffine
      exact startup_cube_mean_affine _ _ _ _
    rwa [ha'] at hmean
  let f := fun k : ℕ ↦ volumeAverage (cube x (n - (k : ℤ))) F
  have ht := edist_le_tsum_of_edist_le_of_tendsto₀
    (f := f) (fun k ↦ ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) / 2) *
      (3 : ℝ) ^ (n - (k : ℤ)) * affineExcessScaled (n - (k : ℤ)) (cube x (n - (k : ℤ))) F))
    (fun k ↦ by
      rw [edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      unfold f
      rw [show n - ((k + 1 : ℕ) : ℤ) = n - (k : ℤ) - 1 by omega]
      exact startup_adjacent_mean x _ F (hF.mono_measure (Measure.restrict_mono
        (startup_concentric_subset x (show n - (k : ℤ) ≤ n by omega)) le_rfl)))
    (startup_mean_limit M m n x hsub ω ξ)
  have hfirst : f 0 = volumeAverage V F := by simp [f, V]
  rw [hfirst, edist_comm, edist_dist, Real.dist_eq] at ht
  calc
    _ ≤ ENNReal.ofReal (|shrinkingAverageLimit F x - volumeAverage V F| +
          |volumeAverage V F - A x|) := ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ = _ + ENNReal.ofReal |volumeAverage V F - A x| :=
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := by rw [add_comm]; exact add_le_add (ENNReal.ofReal_le_ofReal he) ht

private theorem startup_oscillation_sub_const (y : Vec d) (i : ℤ) (F : Vec d → ℝ)
    (hF : MemLp F 2 (volume.restrict (cube y i))) (c : ℝ) :
    oscillationScaled i (cube y i) (fun w ↦ F w - c) = oscillationScaled i (cube y i) F := by
  have hU := startup_volume_pos y i
  have : IsFiniteMeasure (volume.restrict (cube y i)) :=
    isFiniteMeasure_restrict.2 (ENNReal.toReal_pos_iff.mp hU).2.ne
  unfold oscillationScaled
  rw [volumeAverage_sub_const_eq hU (ENNReal.toReal_pos_iff.mp hU).2.ne
    (hF.integrable one_le_two)]
  congr 2
  funext w
  ring

/-- Equation (7.38). The oscillation moment of the mean-matched affine defect is bounded by the
local-response estimate. The auxiliary moment multiple is fixed in advance. -/
theorem startup_affine_moment_of_inputs (d : ℕ) (J : ℕ) (cstar : ℝ)
    (l_local_response :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n m : ℤ) (g : ℕ), n + 2 ≤ m - (g : ℤ) →
    (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ z : Vec d, z ∈ cube 0 (m - 2) →
    (∃ k : Fin d → ℤ, z = fun i ↦ (3 : ℝ) ^ (m - (g : ℤ) - 2) * k i) →
    ∀ e : Vec d, Book.Ch02.vecNorm e = 1 → ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    let L : ℤ := m - g
    (∫⁻ ω, (ENNReal.ofReal (oscillationScaled L (cube z L)
      (fun y ↦ harmonicCubeFun M 0 m ω e y - vecDot (matVecMul (freshPairMatrix M 0 z m L ω) e) y))) ^ q
      ∂M.P.toMeasure) ^ (1 / q) ≤ ENNReal.ofReal (C * Real.sqrt (q * γ))) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ K : ℝ, 1 ≤ K → ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (g : ℕ), (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      ∀ a ∈ cellIndex d n (n + 2 + (g : ℤ) - 2),
      ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      let y := triadicLatticePoint n a
      let F := fun ω ↦ harmonicCubeFun M 0 (n + 2 + (g : ℤ)) ω ξ
      let X := fun ω ↦ oscillationScaled (n + 2) (cube y (n + 2))
        (fun w ↦ F ω w - startupAffine M n g y ξ ω w)
      ∀ q : ℝ, 1 ≤ q → q ≤ K * p →
        (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨C₀, hC₀, hr⟩ := l_local_response
  refine ⟨C₀, hC₀, ?_⟩
  intro K hK
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀', hr⟩ := hr K hK
  refine ⟨C, γ₀, hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγ' p hp hrange M hM hR n g hg a ha ξ hξ y F X q hq hq'
  let m := n + 2 + (g : ℤ)
  have heq : m - (g : ℤ) = n + 2 := by dsimp [m]; omega
  have hy : y ∈ cube (0 : Vec d) (m - 2) := by
    have hyrep : y = (3 : ℝ) ^ n • fun j ↦ (a j : ℝ) := by
      funext j
      rfl
    rw [cube, zero_vadd, hyrep]
    exact ha
  have hgrid : ∃ k : Fin d → ℤ, y = fun i ↦ (3 : ℝ) ^ (m - (g : ℤ) - 2) * k i := by
    refine ⟨a, ?_⟩
    rw [heq, show n + 2 - 2 = n by omega]
    rfl
  have h := hr γ hγ hγ' p hp hrange M hM hR n m g (by rw [heq]) hg y hy hgrid ξ hξ q hq hq'
  dsimp only at h
  rw [heq] at h
  have he : X = fun ω ↦ oscillationScaled (n + 2) (cube y (n + 2))
      (fun w ↦ F ω w - vecDot (matVecMul
        (freshPairMatrix M 0 y (n + 2 + (g : ℤ)) (n + 2) ω) ξ) w) := by
    funext ω
    let t := matVecMul (freshPairMatrix M 0 y (n + 2 + (g : ℤ)) (n + 2) ω) ξ
    let G := fun w ↦ F ω w - vecDot t w
    have hF := (harmonicCubeFun_memLp M 0 (n + 2 + (g : ℤ)) ω ξ).mono_measure
      (Measure.restrict_mono (startup_parent_subset ha) le_rfl)
    have hG : MemLp G 2 (volume.restrict (cube y (n + 2))) :=
      hF.sub (vecDot_memLp_cube t y (n + 2))
    have heq : (fun w ↦ F ω w - startupAffine M n g y ξ ω w) =
        fun w ↦ G w - volumeAverage (cube y (n + 2)) G := by
      funext w
      dsimp [startupAffine, affineEval, G, t, F]
      ring
    change oscillationScaled (n + 2) (cube y (n + 2)) (fun w ↦ F ω w - startupAffine M n g y ξ ω w) = _
    rw [heq, startup_oscillation_sub_const y (n + 2) G hG]
  rw [he]
  exact h

end

end AZCondensed.Startup
