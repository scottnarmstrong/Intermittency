module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Dimension.Kernel
import IntermittentField.Exponents.Projections.Face
import ScalarMultifractal.Forced.Increments.Cubes
import ScalarMultifractal.Forced.Increments.FaceGrad
import ScalarMultifractal.Forced.Spectrum.Good
import ScalarMultifractal.Increments.Cells
import ScalarMultifractal.Increments.Variation

/-!
# Oscillations on enlarged cells against increments (proof of Proposition 13.6)

Source: `sections/14-forced.tex:191-197`. For a continuous function `u` whose mean gradients have
the upper rate `a` at the order `p ≥ 2`, the averages of `M(Q⁺; u)^p` over the cells `Q` of a cube
of any centre, `Q⁺` the cube of scale `n + 3` with the centre of `Q`, have the upper rate `a`: the
oscillation is bounded by the double increments on `Q⁺`, every displacement of these has length
`O(3^n)`, and the increments have order `r^{p-a}`.
-/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open AnomalousScaling IntermittentField QuenchedIntermittency
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_nonneg)
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The double increments on the cubes `c_z + □_s`, `c_z = x + 3^n z`, if the increments of every
displacement in `□_{s+2}` have an integral over `G` of at most `D`. -/
private theorem sum_pairMean_translate_le {u : Vec d → ℝ} (hu : Continuous u) (p : ℝ) {n s : ℤ}
    (hs : n ≤ s) (x : Vec d)
    (S : Finset (Fin d → ℤ)) {G : Set (Vec d)} (hG : ∀ z ∈ S, cube (x + latticePt n z) (s + 2) ⊆ G)
    {D : ℝ≥0∞}
    (hD : ∀ h ∈ cube (0 : Vec d) (s + 2), ∫⁻ y in G, ENNReal.ofReal |u (y + h) - u y| ^ p ≤ D) :
    ∑ z ∈ S, volume (cube (latticePt n z) n) * Increments.pairMean u p
      (cube (x + latticePt n z) s) ≤ 9 ^ d * D := by
  set ρ : Measure (Vec d) := volume.restrict (cube 0 (s + 1)) with hρ
  have h3 : (0 : ℝ) < 3 ^ s := by positivity
  have h31 : (3 : ℝ) ^ (s + 1) = 3 * 3 ^ s := by rw [zpow_add_one₀ (by norm_num), mul_comm]
  have h32 : (3 : ℝ) ^ (s + 2) = 9 * 3 ^ s := by rw [zpow_add₀ (by norm_num), mul_comm]; norm_num
  have hns : (3 : ℝ) ^ n ≤ 3 ^ s := zpow_le_zpow_right₀ (by norm_num) hs
  have hF : Measurable fun q : Vec d × Vec d ↦ ENNReal.ofReal |u q.1 - u q.2| ^ p :=
    (ENNReal.measurable_ofReal.comp (by
      fun_prop : Continuous fun q : Vec d × Vec d ↦ |u q.1 - u q.2|).measurable).pow_const
      p
  let Y (t : Vec d) : ℝ≥0∞ := ∫⁻ q, ENNReal.ofReal |u (x + t + q.1) - u (x + t + q.2)| ^ p
    ∂(ρ.prod ρ)
  have hpair (c t : Vec d) (h : cube c s ⊆ cube (x + t) (s + 1)) :
      ∫⁻ y in cube c s, ∫⁻ y' in cube c s, ENNReal.ofReal |u y - u y'| ^ p ≤ Y t := by
    have hm : MeasurePreserving (fun y ↦ x + t + y) ρ (volume.restrict (cube (x + t) (s + 1))) := by
      have hpre : (fun y ↦ x + t + y) ⁻¹' cube (x + t) (s + 1) = cube 0 (s + 1) := by
        ext a
        simp [IntermittentField.Dimension.cube_eq_ball]
      rw [hρ, ← hpre]
      exact (measurePreserving_add_left volume (x + t)).restrict_preimage
        (TwoLevel.isBox_cube (x + t) (s + 1)).isDomain.1.measurableSet
    calc _ ≤ ∫⁻ y in cube (x + t) (s + 1), ∫⁻ y' in cube (x + t) (s + 1), ENNReal.ofReal |u y -
           u y'| ^ p :=
          (lintegral_mono fun y ↦ lintegral_mono_set h).trans (lintegral_mono_set h)
      _ = ∫⁻ q, ENNReal.ofReal |u q.1 - u q.2| ^ p
            ∂((volume.restrict (cube (x + t) (s + 1))).prod
              (volume.restrict (cube (x + t) (s + 1)))) :=
          (lintegral_prod _ hF.aemeasurable).symm
      _ = _ := ((hm.prod hm).lintegral_comp hF).symm
  have h1 := Increments.sum_volume_mul_le_lintegral (n := n) S
    (fun z ↦ ∫⁻ y in cube (x + latticePt n z) s, ∫⁻ y' in cube (x + latticePt n z) s, ENNReal.ofReal
      |u y - u y'| ^ p) Y
    fun z _ t ht ↦ hpair _ _ (by
      rw [IntermittentField.Dimension.cube_eq_ball, mem_ball_iff_norm'] at ht
      refine Increments.cube_subset_cube_of_norm ?_
      rw [add_sub_add_left_eq_sub, h31]
      linarith only [ht, hns, h3])
  have h2 : ∫⁻ t in ⋃ z ∈ S, cube (latticePt n z) n, Y t ≤ D * (ρ Set.univ * ρ Set.univ) := by
    have hm : Measurable (Function.uncurry fun (t : Vec d) (q : Vec d × Vec d) ↦
        ENNReal.ofReal |u (x + t + q.1) - u (x + t + q.2)| ^ p) :=
      hF.comp
        (by fun_prop : Measurable fun a : Vec d × (Vec d × Vec d) ↦
          (x + a.1 + a.2.1, x + a.1 + a.2.2))
    simp only [Y]
    rw [lintegral_lintegral_swap hm.aemeasurable, ← Measure.prod_prod, Set.univ_prod_univ,
      ← lintegral_const]
    rw [hρ, Measure.prod_restrict]
    refine setLIntegral_mono' ((TwoLevel.isBox_cube _ _).isDomain.1.measurableSet.prod
      (TwoLevel.isBox_cube _ _).isDomain.1.measurableSet) fun q ⟨hq1, hq2⟩ ↦ ?_
    rw [IntermittentField.Dimension.cube_eq_ball, mem_ball_zero_iff, h31] at hq1 hq2
    have hh : q.1 - q.2 ∈ cube (0 : Vec d) (s + 2) := by
      rw [IntermittentField.Dimension.cube_eq_ball, mem_ball_zero_iff, h32]
      linarith only [norm_sub_le q.1 q.2, hq1, hq2, h3]
    refine le_trans ?_ (hD _ hh)
    rw [← (measurePreserving_add_left volume (x + q.2)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft (x + q.2)) _ G]
    refine le_trans (lintegral_mono_set fun t ht ↦ ?_) (lintegral_mono fun t ↦ le_of_eq ?_)
    · obtain ⟨z, hz, ht⟩ := Set.mem_iUnion₂.1 ht
      refine hG z hz ?_
      rw [IntermittentField.Dimension.cube_eq_ball, mem_ball_iff_norm] at ht ⊢
      rw [h32, show x + q.2 + t - (x + latticePt n z) = q.2 + (t - latticePt n z) by abel]
      linarith only [norm_add_le q.2 (t - latticePt n z), ht, hq2, hns, h3]
    · rw [show x + q.2 + t + (q.1 - q.2) = x + t + q.1 by abel, show x + q.2 + t = x + t + q.2 by
        abel]
  set V := volume (cube (0 : Vec d) s) with hV
  have hV0 : V ≠ 0 := (volume_cube_pos _ _).ne'
  have hVt : V ≠ ⊤ := (volume_cube_lt_top _ _).ne
  have hρV : ρ Set.univ = 3 ^ d * V := by
    rw [hρ, Measure.restrict_apply_univ, Increments.volume_cube_succ _ 0]
  rw [hρV] at h2
  calc _ = V⁻¹ * V⁻¹ * ∑ z ∈ S, volume (cube (latticePt n z) n) *
        ∫⁻ y in cube (x + latticePt n z) s, ∫⁻ y' in cube (x + latticePt n z) s, ENNReal.ofReal |u
          y - u y'| ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Increments.pairMean, Increments.volume_cube_eq (x + latticePt n z) 0 s]
        ring
    _ ≤ V⁻¹ * V⁻¹ * (D * (3 ^ d * V * (3 ^ d * V))) := mul_le_mul' le_rfl (h1.trans h2)
    _ = 9 ^ d * D * ((V⁻¹ * V) * (V⁻¹ * V)) := by
        rw [show (9 : ℝ≥0∞) = 3 * 3 by norm_num, mul_pow]
        ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hV0 hVt, mul_one, mul_one]

/-- The cubes `c_z + □_{n+5}` lie in one cube centred at zero, for all scales `n ≤ m'`. -/
private theorem exists_cover (x : Vec d) (m' : ℤ) : ∃ k : ℤ, ∀ n ≤ m', ∀ z ∈ cellIndex d n m',
    cube (x + latticePt n z) (n + 5) ⊆ cube 0 k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * (‖x‖ + 3 ^ m' + 3 ^ (m' + 5)))
    (by norm_num : (1 : ℝ) < 3)
  refine ⟨k, fun n hn z hz ↦ Increments.cube_subset_cube_of_norm ?_⟩
  have h1 : ‖latticePt n z‖ < 3 ^ m' / 2 := by
    have h : latticePt n z ∈ cube (0 : Vec d) m' := by
      rw [cube_zero_eq]
      exact hz
    rwa [IntermittentField.Dimension.cube_eq_ball, mem_ball_zero_iff] at h
  have h2 : (3 : ℝ) ^ (n + 5) ≤ 3 ^ (m' + 5) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h3 : (0 : ℝ) < 3 ^ m' := by positivity
  have h4 : (0 : ℝ) < 3 ^ (m' + 5) := by positivity
  rw [sub_zero, zpow_natCast]
  linarith only [norm_add_le x (latticePt n z), h1, h2, h3, h4, hk]

/-- **The oscillations on the enlarged cells.** -/
theorem eventually_sum_oscillation_le (hd : 2 ≤ d) {u : Vec d → ℝ} (hu : Continuous u) {p a : ℝ}
    (hp : 2 ≤ p)
    (ha : 0 ≤ a) (hap : a < p / 2)
    (hcell : ∀ m : ℤ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop, cellAvg (cellIndex d (-N) m)
      (fun y ↦ vecNorm (cubeFaceGrad (latticePt (-N) y) (-N) u) ^ p) ≤
        (3 : ℝ) ^ ((N : ℝ) * (a + ε)))
    (x : Vec d) (m' : ℤ) : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∑ z ∈ (finite_cellIndex d (m' - N) m').toFinset,
        (volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal *
        cubeOscillation (cube (x + latticePt (m' - N) z) (m' - N + 3)) (m' - N + 3) u ^ p ≤
          (3 : ℝ) ^ ((a + ε) * N) := by
  intro ε hε
  have : NeZero d := ⟨by omega⟩
  obtain ⟨k, hk⟩ := exists_cover x m'
  set η : ℝ := min (ε / 2) 1 with hη
  have hη0 : 0 < η := lt_min (half_pos hε) one_pos
  have hηε : η ≤ ε / 2 := min_le_left _ _
  have hb : 0 ≤ p - a - η := by linarith only [hap, hp, min_le_right (ε / 2) 1, hη]
  have hp0 : 0 < p := by linarith only [hp]
  obtain ⟨r₀, hr₀, hinc⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_setIntegral_increment_le hd hu hp ha hap 0 k
    (by simpa only [zero_add] using hcell (k + 1)) η hη0)
  have hd0 : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < d))
  let L (N : ℕ) : ℝ := Real.sqrt d * (3 : ℝ) ^ (m' - N + 5)
  have hLt : Tendsto L atTop (𝓝 0) := by
    have h :=
      ((tendsto_three_zpow_neg.mono_right nhdsWithin_le_nhds).comp
      tendsto_natCast_atTop_atTop).const_mul
      (Real.sqrt d * (3 : ℝ) ^ (m' + 5))
    rw [mul_zero] at h
    refine h.congr fun N ↦ ?_
    rw [Function.comp_apply, mul_assoc, ← zpow_add₀ (by norm_num)]
    exact congrArg _ (congrArg _ (by ring))
  set A : ℝ := 9 ^ d * (Real.sqrt d * 9) ^ (p - a - η) * (3 : ℝ) ^ (-((a + η) * (m' + 3))) with hA
  filter_upwards [hLt.eventually (gt_mem_nhds hr₀), eventually_mul_pow_le_rpow A 0 (half_pos hε)]
    with N hN hAN
  set n : ℤ := m' - N with hn
  have hL0 : 0 < L N := by positivity
  -- the increments of all displacements in `□_{n+5}`
  have hD : ∀ h ∈ cube (0 : Vec d) (n + 3 + 2), ∫⁻ y in cube 0 k, ENNReal.ofReal |u (y + h) -
    u y| ^ p ≤
      ENNReal.ofReal (L N ^ (p - a - η)) := by
    intro h hh
    rcases eq_or_ne h 0 with rfl | h0
    · simp [ENNReal.zero_rpow_of_pos hp0]
    rw [IntermittentField.Dimension.cube_eq_ball, mem_ball_zero_iff, show n + 3 + 2 =
      n + 5 by ring] at hh
    have hr : 0 < vecNorm h := (norm_pos_iff.2 h0).trans_le (norm_le_vecNorm h)
    have hrL : vecNorm h ≤ L N := by
      refine (IntermittentField.Dimension.vecNorm_le_sqrt_mul_norm h).trans
        (mul_le_mul_of_nonneg_left ?_ hd0.le)
      linarith only [hh, show (0 : ℝ) < 3 ^ (n + 5) by positivity]
    have hv : vecNorm ((vecNorm h)⁻¹ • h) = 1 := by
      rw [TwoLevel.chain_vecNorm_smul, abs_of_pos (inv_pos.2 hr), inv_mul_cancel₀ hr.ne']
    have h1 := hinc ⟨hr, hrL.trans_lt hN⟩ _ hv
    rw [smul_inv_smul₀ hr.ne'] at h1
    have hc : Continuous fun y ↦ |u (y + h) - u y| ^ p :=
      (show Continuous fun y ↦ |u (y + h) - u y| by fun_prop).rpow_const fun _ ↦ Or.inr hp0.le
    simp only [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_cube hc) (.of_forall fun y ↦ by
      positivity)]
    exact ENNReal.ofReal_le_ofReal (h1.trans (Real.rpow_le_rpow hr.le hrL hb))
  set S := (finite_cellIndex d n m').toFinset
  let dev (z : Fin d → ℤ) : ℝ := normalizedL2On (cube (x + latticePt n z) (n + 3))
    fun y ↦ u y - volumeAverage (cube (x + latticePt n z) (n + 3)) u
  have hdev (z : Fin d → ℤ) : 0 ≤ dev z := normalizedL2On_nonneg _ _
  have hT : ∑ z ∈ S, (volume (cube (x + latticePt n z) n)).toReal * dev z ^ p ≤
    9 ^ d * L N ^ (p - a - η) := by
    have h1 := (Increments.sum_normalizedL2On_rpow_le hu hp0 S (fun z ↦ x + latticePt n z) (n + 3)
      fun z ↦ volume (cube (latticePt n z) n))
    rw [min_eq_left (by linarith only [hp]), sub_self, ENNReal.rpow_zero, one_mul,
      ENNReal.rpow_one] at h1
    have h2 := h1.trans (sum_pairMean_translate_le hu p (show n ≤ n + 3 by omega) x S
      (fun z hz ↦ by
        simpa only [add_assoc, Int.reduceAdd] using
          hk n (by omega) z ((Set.Finite.mem_toFinset _).1 hz)) hD)
    rw [← ENNReal.ofReal_ofNat 9, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)] at h2
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_of_eq_of_le ?_ h2)
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ ↦ by have := hdev z; positivity]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (volume_cube_lt_top _ _).ne,
      ENNReal.ofReal_rpow_of_nonneg (hdev z) hp0.le, Increments.volume_cube_eq (latticePt n z)
        (x + latticePt n z)]
  have h3 : (0 : ℝ) < 3 := by norm_num
  calc _ = ((3 : ℝ) ^ (-(n + 3))) ^ p * ∑ z ∈ S, (volume (cube (x + latticePt n z) n)).toReal *
         dev z ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [cubeOscillation, Real.mul_rpow (by positivity) (hdev z)]
        ring
    _ ≤ ((3 : ℝ) ^ (-(n + 3))) ^ p * (9 ^ d * L N ^ (p - a - η)) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    _ = A * (3 : ℝ) ^ ((a + η) * N) := by
        have e1 : L N = Real.sqrt d * 9 * (3 : ℝ) ^ ((n + 3 : ℤ) : ℝ) := by
          rw [Real.rpow_intCast, mul_assoc, show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num,
            ← zpow_add₀ (by norm_num)]
          exact congrArg _ (congrArg _ (by ring))
        rw [e1, Real.mul_rpow (by positivity) (by positivity), hA, ← Real.rpow_intCast,
          ← Real.rpow_mul h3.le,
          ← Real.rpow_mul h3.le]
        have e2 : (3 : ℝ) ^ (((-(n + 3) : ℤ) : ℝ) * p) *
          (3 : ℝ) ^ (((n + 3 : ℤ) : ℝ) * (p - a - η)) =
            (3 : ℝ) ^ (-((a + η) * (m' + 3))) * (3 : ℝ) ^ ((a + η) * N) := by
          rw [← Real.rpow_add h3, ← Real.rpow_add h3]
          refine congrArg _ ?_
          rw [hn]
          push_cast
          ring
        linear_combination 9 ^ d * (Real.sqrt d * 9) ^ (p - a - η) * e2
    _ ≤ (3 : ℝ) ^ (ε / 2 * N) * (3 : ℝ) ^ ((a + η) * N) := by
        rw [pow_zero, mul_one] at hAN
        exact mul_le_mul_of_nonneg_right hAN (by positivity)
    _ ≤ _ := by
        rw [← Real.rpow_add h3]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have := mul_le_mul_of_nonneg_right hηε (Nat.cast_nonneg (α := ℝ) N)
        linarith only [this]

end ScalarMultifractal.Forced
