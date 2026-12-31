module

public import SpontaneousStochasticity.BlockDuality.OpenCube
public import SpontaneousStochasticity.BlockDuality.TilePairing
public import SpontaneousStochasticity.BlockDuality.Projection
import Homogenization.Besov.Duality.ProjectionLimit
import Homogenization.Geometry.CubeMetric
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The small-cube averaging estimate for a mollified load -/

public section

namespace SpontaneousStochasticity.BlockDuality

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory Filter
open scoped ENNReal NNReal Topology

private theorem blockOrigin_mem_descendants (d : ℕ) (n : ℤ) (m : ℕ) :
    originCube d (n - (m : ℤ)) ∈ descendantsAtDepth (originCube d n) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    apply mem_descendantsAtDepth_succ_iff.mpr
    refine ⟨_, ih, mem_childCubes_iff.mpr ⟨fun _ => 1, ?_⟩⟩
    apply congrArg₂ Homogenization.TriadicCube.mk
    · change n - (↑(m + 1) : ℤ) = n - (m : ℤ) - 1
      omega
    · funext i
      simp [originCube]

private theorem blockLoad_integrableOn {d : ℕ} (Q : Homogenization.TriadicCube d)
    (F : CubeEuclideanLpField Q FiniteLpExponent.two) :
    IntegrableOn (fun x => HilbertVec.ofVec (F.toField x)) (cubeSet Q) volume := by
  have h := F.euclideanMemLp.integrable (by norm_num [FiniteLpExponent.two])
  rw [normalizedCubeMeasure, cubeMeasure] at h
  exact (integrable_smul_measure
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (cubeVolume_pos Q))).ne'
    ENNReal.ofReal_ne_top).mp h

private theorem blockPairing_tendsto {d : ℕ} (Q : Homogenization.TriadicCube d)
    {K : ℝ≥0} {φ : Vec d → ℝ} (hφ : LipschitzWith K φ) (hb : ∀ x, |φ x| ≤ 1)
    (hK : (K : ℝ) * cubeScaleFactor Q ≤ 1) (w : Vec d → Vec d)
    (hw : IntegrableOn (fun x => HilbertVec.ofVec (w x)) (cubeSet Q) volume) :
    Tendsto (fun j => blockPairing Q (cubeProjection Q j φ) w) atTop
      (𝓝 (blockPairing Q φ w)) := by
  have hw' : Integrable (fun x => HilbertVec.ofVec (w x)) (normalizedCubeMeasure Q) :=
    hw.smul_measure ENNReal.ofReal_ne_top
  apply tendsto_integral_of_dominated_convergence (fun x => 2 * ‖HilbertVec.ofVec (w x)‖)
  · intro j
    exact (cubeProjection_memLp Q j 2 φ).aestronglyMeasurable.smul hw'.aestronglyMeasurable
  · exact hw'.norm.const_mul 2
  · intro j
    filter_upwards [block_ae_cubeSet Q] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hpow : 1 ≤ (3 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have herr := blockProjection_sub_le Q hφ j hx
    have herror : |cubeProjection Q j φ x - φ x| ≤ 1 :=
      herr.trans ((div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hK.trans hpow))
    have ht := abs_sub_le (cubeProjection Q j φ x) (φ x) 0
    simp only [sub_zero] at ht
    linarith only [ht, herror, hb x]
  · filter_upwards [block_ae_cubeSet Q] with x hx
    refine (show Tendsto (fun j => cubeProjection Q j φ x) atTop (𝓝 (φ x)) from ?_).smul
      tendsto_const_nhds
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (g := fun j : ℕ => (K : ℝ) * cubeScaleFactor Q / (3 : ℝ) ^ j)
      (fun _ => dist_nonneg) (fun j => ?_) ?_
    · simpa only [Real.dist_eq] using blockProjection_sub_le Q hφ j hx
    · simpa only [inv_pow, ← div_eq_mul_inv, mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show (0 : ℝ) ≤ (3 : ℝ)⁻¹ by positivity) (by norm_num)).const_mul
          ((K : ℝ) * cubeScaleFactor Q)

/-- Tile pairing for a projection increment, with the exact parent-to-subcube loss. -/
theorem blockIncrement_pairing_le {d : ℕ} {P Q : Homogenization.TriadicCube d}
    {m : ℕ} (hQ : Q ∈ descendantsAtDepth P m) (φ : Vec d → ℝ) (w : Vec d → Vec d)
    (hw : IntegrableOn (fun x => HilbertVec.ofVec (w x)) (cubeSet Q) volume)
    (j : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ cubeSet Q, |cubeIncrement Q j φ x| ≤ M) :
    ‖blockPairing Q (cubeIncrement Q j φ) w‖ ≤
      M * (3 : ℝ) ^ ((d : ℝ) * m / 2) * Real.sqrt (blockTileMeanSq P w (m + j)) := by
  let c (R : Homogenization.TriadicCube d) := cubeIncrement Q j φ (cubeCenter R)
  have hcenter (R : Homogenization.TriadicCube d) : cubeCenter R ∈ cubeSet R := by
    apply openCubeSet_subset_cubeSet R
    rw [← ball_cubeCenter_eq_openCubeSet R]
    exact Metric.mem_ball_self (cubeRadius_pos R)
  have hc : ∀ R ∈ descendantsAtDepth Q j, Set.EqOn (cubeIncrement Q j φ)
      (fun _ => c R) (cubeSet R) := by
    intro R hR x hx
    obtain ⟨a, ha⟩ := blockIncrement_eqOn_tile φ hR
    exact (ha hx).trans (ha (hcenter R)).symm
  have hcBound (R) (hR : R ∈ descendantsAtDepth Q j) : |c R| ≤ M :=
    hbound _ (cubeSet_subset_of_mem_descendantsAtDepth hR (hcenter R))
  have hs := Real.sqrt_le_sqrt (blockTileMeanSq_le_parent hQ j w)
  rw [Real.sqrt_mul (by positivity)] at hs
  have hp : Real.sqrt ((3 : ℝ) ^ (d * m : ℕ)) = (3 : ℝ) ^ ((d : ℝ) * m / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    push_cast
    ring
  rw [hp] at hs
  rw [mul_assoc]
  exact (blockPairing_norm_le_tileRMS Q j _ w hw c hc hM hcBound).trans
    (mul_le_mul_of_nonneg_left hs hM)

private theorem blockPairing_eq_sum_increments {d : ℕ} (Q : Homogenization.TriadicCube d)
    (φ : Vec d → ℝ) (w : Vec d → Vec d)
    (hw : Integrable (fun x => HilbertVec.ofVec (w x)) (normalizedCubeMeasure Q)) (N : ℕ) :
    blockPairing Q (cubeProjection Q N φ) w =
      ∑ j ∈ Finset.range (N + 1), blockPairing Q (cubeIncrement Q j φ) w := by
  have hp (j : ℕ) : MemLp (cubeProjection Q j φ) ∞ (normalizedCubeMeasure Q) :=
    cubeProjection_memLp Q j ∞ φ
  have hi (j : ℕ) : MemLp (cubeIncrement Q j φ) ∞ (normalizedCubeMeasure Q) := by
    cases j with
    | zero => exact hp 0
    | succ j => exact (hp (j + 1)).sub (hp j)
  simp only [blockPairing]
  rw [← integral_finsetSum (Finset.range (N + 1))
    (f := fun j x => cubeIncrement Q j φ x • HilbertVec.ofVec (w x))
    (fun j _ => hw.smul_of_top_right (hi j))]
  congr 1
  funext x
  rw [← Finset.sum_smul, cubeIncrement_telescope]

private theorem blockPairing_le_parent {d : ℕ} {P Q : Homogenization.TriadicCube d}
    {m : ℕ} (hQ : Q ∈ descendantsAtDepth P m)
    {K : ℝ≥0} {φ : Vec d → ℝ} (hφ : LipschitzWith K φ)
    (hb : ∀ x, |φ x| ≤ 1) (hK : (K : ℝ) * cubeScaleFactor Q ≤ 1)
    (F : CubeEuclideanLpField P FiniteLpExponent.two) :
    ‖blockPairing Q φ F.toField‖ ≤
      (4 * (1 - (3 : ℝ) ^ (-3 / 4 : ℝ))⁻¹) *
        (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * m) *
        (3 : ℝ) ^ (-(P.scale : ℝ) / 4) * blockNegativeBesov P F.toField := by
  let r := (3 : ℝ) ^ (-3 / 4 : ℝ)
  let A := (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * m) *
    ((3 : ℝ) ^ (-(P.scale : ℝ) / 4) * blockNegativeBesov P F.toField)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hA : 0 ≤ A := by dsimp [A, blockNegativeBesov]; positivity
  have hw := (blockLoad_integrableOn P F).mono_set (cubeSet_subset_of_mem_descendantsAtDepth hQ)
  have hw' : Integrable (fun x => HilbertVec.ofVec (F.toField x)) (normalizedCubeMeasure Q) :=
    hw.smul_measure ENNReal.ofReal_ne_top
  have hterm (j : ℕ) : ‖blockPairing Q (cubeIncrement Q j φ) F.toField‖ ≤ 4 * A * r ^ j := by
    have hb' (x) (hx : x ∈ cubeSet Q) : |cubeIncrement Q j φ x| ≤ 4 / (3 : ℝ) ^ j := by
      cases j with
      | zero =>
        exact (blockIncrement_zero_abs_le Q (fun y _ => hb y) hx).trans (by norm_num)
      | succ j =>
        refine (blockIncrement_succ_abs_le Q hφ j hx).trans ?_
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith only [hK]
    calc
      _ ≤ (4 / (3 : ℝ) ^ j) * (3 : ℝ) ^ ((d : ℝ) * m / 2) *
          Real.sqrt (blockTileMeanSq P F.toField (m + j)) :=
        blockIncrement_pairing_le hQ φ F.toField hw j (by positivity) hb'
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (blockTileRMS_le_negativeBesov P F (m + j))
          (by positivity)).trans_eq ?_
        dsimp only [A, r]
        rw [← Real.rpow_natCast (3 : ℝ) j, ← Real.rpow_natCast ((3 : ℝ) ^ (-3 / 4 : ℝ)) j,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        simp only [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Nat.cast_add,
          one_mul]
        have hweights :
            (3 : ℝ) ^ (-(j : ℝ)) * (3 : ℝ) ^ ((d : ℝ) * m * 2⁻¹) *
                (3 : ℝ) ^ (((m : ℝ) + j) * 4⁻¹) =
              (3 : ℝ) ^ (((d : ℝ) * 2⁻¹ + 4⁻¹) * m) *
                (3 : ℝ) ^ ((-3 * 4⁻¹) * (j : ℝ)) := by
          simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          congr 1
          ring
        linear_combination
          (4 * ((3 : ℝ) ^ (-(P.scale : ℝ) * 4⁻¹) * blockNegativeBesov P F.toField)) * hweights
  have hfinite (N : ℕ) : ‖blockPairing Q (cubeProjection Q N φ) F.toField‖ ≤
      4 * A * (1 - r)⁻¹ := by
    rw [blockPairing_eq_sum_increments Q φ F.toField hw' N]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hterm j).trans ?_)
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hA)
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun j _ => pow_nonneg hr0 j)
  have hlim := le_of_tendsto (blockPairing_tendsto Q hφ hb hK F.toField hw).norm
    (Eventually.of_forall hfinite)
  calc
    _ ≤ 4 * A * (1 - r)⁻¹ := hlim
    _ = _ := by dsimp only [A, r]; ring

/-- The normalized triadic pairing is the average over the source's open cube. -/
theorem blockPairing_eq_openCube_average {d : ℕ} (k : ℤ) (φ : Vec d → ℝ) (w : Vec d → Vec d) :
    blockPairing (originCube d k) φ w =
      ⨍ x in openCube (0 : Vec d) ((3 : ℝ) ^ k), φ x • HilbertVec.ofVec (w x) ∂volume := by
  rw [blockPairing, setAverage_eq', block_normalized_origin_eq_openCube]

/-- Small-cube averaging, with the scaled Lipschitz form of the test normalization. -/
theorem block_duality (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℤ), k ≤ n → ∀ (φ : Vec d → ℝ) (K : ℝ≥0),
      tsupport φ ⊆ closure (openCube (0 : Vec d) ((3 : ℝ) ^ k)) →
      LipschitzWith K φ → (∀ x, |φ x| + (3 : ℝ) ^ k * (K : ℝ) ≤ 1) →
      ∀ (w : Vec d → Vec d),
        MemLp (fun x => HilbertVec.ofVec (w x)) 2
          (volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ n))) →
        ‖⨍ x in openCube (0 : Vec d) ((3 : ℝ) ^ k), φ x • HilbertVec.ofVec (w x) ∂volume‖ ≤
          C * (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * ((n : ℝ) - k)) *
            (3 : ℝ) ^ (-(n : ℝ) / 4) * blockNegativeBesov (originCube d n) w := by
  refine ⟨4 * (1 - (3 : ℝ) ^ (-3 / 4 : ℝ))⁻¹, ?_, ?_⟩
  · exact mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))))
  · intro k n hkn φ K _ hφ hnorm w hw
    let m := (n - k).toNat
    have hm : (m : ℤ) = n - k := Int.toNat_of_nonneg (sub_nonneg.mpr hkn)
    have hdepth : originCube d k ∈ descendantsAtDepth (originCube d n) m := by
      have hk : n - (m : ℤ) = k := by omega
      simpa only [hk] using blockOrigin_mem_descendants d n m
    have hmr : (m : ℝ) = (n : ℝ) - k := by exact_mod_cast hm
    let F : CubeEuclideanLpField (originCube d n) FiniteLpExponent.two :=
      ⟨w, (block_memLp_normalized_origin_iff n w).mpr hw⟩
    rw [← blockPairing_eq_openCube_average]
    have hb (x) : |φ x| ≤ 1 :=
      (le_add_of_nonneg_right (by positivity)).trans (hnorm x)
    have hK : (K : ℝ) * cubeScaleFactor (originCube d k) ≤ 1 := by
      rw [show cubeScaleFactor (originCube d k) = (3 : ℝ) ^ k from rfl, mul_comm]
      exact (le_add_of_nonneg_left (abs_nonneg (φ 0))).trans (hnorm 0)
    simpa only [F, hmr, originCube] using blockPairing_le_parent hdepth hφ hb hK F

/-- Real readout of the upper comparison for the existing CoarseGraining seminorm. -/
theorem blockNegativeBesov_le_coarseGraining {d : ℕ} (Q : Homogenization.TriadicCube d)
    (F : CubeEuclideanLpField Q FiniteLpExponent.two) :
    blockNegativeBesov Q F.toField ≤ (d : ℝ) *
      (cubeEuclideanNegativeBesovESeminorm Q blockQuarterOrder FiniteLpExponent.two F).toReal := by
  obtain ⟨hl, hu⟩ := blockNegativeBesov_compare Q F
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) ht) hu
  have hnon : 0 ≤ blockNegativeBesov Q F.toField := Real.sqrt_nonneg _
  rwa [ENNReal.toReal_ofReal hnon, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h

/-- The same estimate in CoarseGraining's convention, with the dimension factor
absorbed into the constant. -/
theorem block_duality_coarseGraining (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℤ), k ≤ n → ∀ (φ : Vec d → ℝ) (K : ℝ≥0),
      tsupport φ ⊆ closure (openCube (0 : Vec d) ((3 : ℝ) ^ k)) →
      LipschitzWith K φ → (∀ x, |φ x| + (3 : ℝ) ^ k * (K : ℝ) ≤ 1) →
      ∀ (F : CubeEuclideanLpField (originCube d n) FiniteLpExponent.two),
        ‖⨍ x in openCube (0 : Vec d) ((3 : ℝ) ^ k), φ x • HilbertVec.ofVec (F.toField x) ∂volume‖ ≤
          C * (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * ((n : ℝ) - k)) * (3 : ℝ) ^ (-(n : ℝ) / 4) *
            (cubeEuclideanNegativeBesovESeminorm (originCube d n) blockQuarterOrder
              FiniteLpExponent.two F).toReal := by
  obtain ⟨C, hC, h⟩ := block_duality d
  refine ⟨C * ((d : ℝ) + 1), mul_pos hC (by positivity), ?_⟩
  intro k n hkn φ K hs hl hn F
  have hw := (block_memLp_normalized_origin_iff n F.toField).mp F.euclideanMemLp
  refine (h k n hkn φ K hs hl hn F.toField hw).trans ?_
  let a := (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * ((n : ℝ) - k))
  let b := (3 : ℝ) ^ (-(n : ℝ) / 4)
  let N := (cubeEuclideanNegativeBesovESeminorm (originCube d n) blockQuarterOrder
    FiniteLpExponent.two F).toReal
  change C * a * b * blockNegativeBesov (originCube d n) F.toField ≤
    C * ((d : ℝ) + 1) * a * b * N
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  calc
    _ ≤ C * a * b * ((d : ℝ) * N) := mul_le_mul_of_nonneg_left
      (blockNegativeBesov_le_coarseGraining _ F) (mul_nonneg (mul_nonneg hC.le ha) hb)
    _ = C * (d : ℝ) * a * b * N := by ring
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_right zero_le_one

end SpontaneousStochasticity.BlockDuality
