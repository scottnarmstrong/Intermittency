module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Dimension.Cells
import Mathlib.Analysis.MeanInequalities
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Dimension.Lower.Ball
import ScalarMultifractal.Dimension.Measures.Domination
import ScalarMultifractal.Forced.Spectrum.Good
import ScalarMultifractal.Forced.Spectrum.Oscillation
import ScalarMultifractal.Forced.Spectrum.Rates

/-!
# Upper rates of the cell masses, null faces and the local dimension (Proposition 13.6)

Source: `sections/14-forced.tex:199-207`. For one finite measure `μ` on `ℝ^d`. If the averages of
`(μ(Q̄)/|Q|)^q`, over the cells of every cube centred at zero, have an upper rate less than `q - 1`
for one `q > 1`, then every hyperplane `{y_i = t}` is `μ`-null, by Hölder's inequality and the
number of the cells which meet it. The upper rates for `q ↓ 1` and
`ae_le_lowerLocalDim_of_tsum_rpow_le` (the abstract part of Theorem 3.1) bound the lower local
dimension.
-/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The average over the cells of `x + □_{m'}` as a sum with the volumes as weights. -/
private theorem cellAvg_eq_sum (x : Vec d) (m' : ℤ) (N : ℕ) (F : (Fin d → ℤ) → ℝ) :
    cellAvg (cellIndex d (m' - N) m') (fun z ↦ F z) = (((3 : ℝ) ^ m') ^ d)⁻¹ *
      ∑ z ∈ (finite_cellIndex d (m' - N) m').toFinset,
        (volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal * F z := by
  have h : (((3 : ℝ) ^ m') ^ d) = ((3 : ℝ) ^ (m' - N)) ^ d * (cellIndex d (m' - N) m').ncard := by
    rw [TwoLevel.ncard_cellIndex_eq_pow (by omega), show (m' - (m' - (N : ℤ))).toNat = N by omega,
      Nat.cast_pow,
      Nat.cast_ofNat, mul_comm d, pow_mul, ← mul_pow, ← zpow_natCast 3 N, ← zpow_add₀ (by norm_num),
        sub_add_cancel]
  have h0 : ((3 : ℝ) ^ (m' - N)) ^ d ≠ 0 := by positivity
  simp only [TwoLevel.chain_volume_cube]
  rw [← Finset.mul_sum, h, mul_inv, cellAvg, Nat.card_coe_set_eq, finsum_set_coe_eq_finsum_mem,
    finsum_mem_eq_finite_toFinset_sum _ (finite_cellIndex d (m' - N) m')]
  field_simp

/-- **Upper rate for the closed cells.** The bounds of the masses of the closed cells by the
oscillations, and the upper rate `a` of the mean gradients of order `2q`, give the upper rate
`a - γq` of the averages of `(μ(Q̄)/|Q|)^q`. -/
theorem eventually_cellAvg_closed_le (hd : 2 ≤ d) {μ : Measure (Vec d)} {u : Vec d → ℝ}
    (hu : Continuous u)
    {γ b a q : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (haq : a < q) (hb : 0 ≤ b)
    (hcell : ∀ m : ℤ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop, cellAvg (cellIndex d (-N) m)
      (fun y ↦ vecNorm (cubeFaceGrad (latticePt (-N) y) (-N) u) ^ (2 * q)) ≤
        (3 : ℝ) ^ ((N : ℝ) * (a + ε)))
    (x : Vec d) (m' : ℤ)
    (hU : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ z ∈ cellIndex d (m' - N) m',
      μ.real (closure (cube (x + latticePt (m' - N) z) (m' - N))) ≤
        (volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal * ((3 : ℝ) ^ ((ε - γ) * N) *
          (cubeOscillation (cube (x + latticePt (m' - N) z) (m' - N + 3)) (m' - N + 3) u ^ 2 +
            (3 : ℝ) ^ (-(b * N))))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, cellAvg (cellIndex d (m' - N) m') (fun z ↦
      ((volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal⁻¹ *
        μ.real (closure (cube (x + latticePt (m' - N) z) (m' - N)))) ^ q) ≤
          (3 : ℝ) ^ ((a - γ * q + ε) * N) := by
  have hvol (N : ℕ) (z : Fin d → ℤ)
    : 0 < (volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal := by
    rw [TwoLevel.chain_volume_cube]; positivity
  refine upper_rate_of_bound (S := fun N ↦ cellIndex d (m' - N) m') (fun N ↦ finite_cellIndex d _ _)
    (R := fun N (z : Fin d → ℤ) ↦ (volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal⁻¹ *
      μ.real (closure (cube (x + latticePt (m' - N) z) (m' - N))))
    (o := fun N (z : Fin d → ℤ) ↦ cubeOscillation (cube (x + latticePt (m' - N) z) (m' - N + 3))
      (m' - N + 3) u)
    (fun N z ↦ by positivity)
    (fun N z ↦ mul_nonneg (by positivity) (Algsuperdiff.Section4.Support.normalizedL2On_nonneg _ _))
      hq ha hb
    (fun ε hε ↦ (hU ε hε).mono fun N h z hz ↦ (inv_mul_le_iff₀ (hvol N z)).2 (h z hz)) fun ε hε ↦ ?_
  filter_upwards [eventually_sum_oscillation_le hd hu (by linarith only [hq]) ha (by
    linarith only [haq]) hcell x m' (ε / 2)
    (half_pos hε), eventually_mul_pow_le_rpow (((3 : ℝ) ^ m') ^ d)⁻¹ 0 (half_pos hε)] with N h1 h2
  rw [pow_zero, mul_one] at h2
  rw [cellAvg_eq_sum x m' N fun z : Fin d → ℤ ↦
    cubeOscillation (cube (x + latticePt (m' - N) z) (m' - N + 3)) (m' - N + 3) u ^ (2 * q)]
  refine (mul_le_mul h2 h1 (Finset.sum_nonneg fun z _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg
    (mul_nonneg (by positivity) (Algsuperdiff.Section4.Support.normalizedL2On_nonneg _ _)) _)) (by
      positivity)).trans_eq ?_
  rw [← Real.rpow_add (by norm_num)]
  exact congrArg _ (by ring)

/-- The sums of the powers of the masses of the closed cells. -/
private theorem eventually_sum_closed_le {μ : Measure (Vec d)} {e q : ℝ} (m' : ℤ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, cellAvg (cellIndex d (m' - N) m') (fun z ↦
      ((volume (cube (latticePt (m' - N) z.1) (m' - N))).toReal⁻¹ *
        μ.real (closure (cube (latticePt (m' - N) z.1) (m' - N)))) ^ q) ≤ (3 : ℝ) ^ ((e + ε) * N)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∑ z ∈ (finite_cellIndex d (m' - N) m').toFinset,
      μ.real (closure (cube (latticePt (m' - N) z) (m' - N))) ^ q ≤
        (3 : ℝ) ^ ((e - d * (q - 1) + ε) * N) := by
  intro ε hε
  set W : ℝ := ((3 : ℝ) ^ m') ^ d with hW
  have hW0 : 0 < W := by positivity
  filter_upwards [h (ε / 2) (half_pos hε), eventually_mul_pow_le_rpow (W ^ (q - 1) * W) 0
    (half_pos hε)] with N h1 h2
  rw [pow_zero, mul_one] at h2
  set v : ℝ := ((3 : ℝ) ^ (m' - N)) ^ d with hv
  have hv0 : 0 < v := by positivity
  have hvW : v = W * (3 : ℝ) ^ (-(d * N : ℝ)) := by
    rw [hv, hW, sub_eq_add_neg, zpow_add₀ (by norm_num), mul_pow, zpow_neg, zpow_natCast,
      Real.rpow_neg (by norm_num),
      inv_pow, ← pow_mul, mul_comm (d : ℝ)]
    norm_cast
  rw [cellAvg_eq_sum 0 m' N fun z : Fin d → ℤ ↦
    ((volume (cube (latticePt (m' - N) z) (m' - N))).toReal⁻¹ *
    μ.real (closure (cube (latticePt (m' - N) z) (m' - N)))) ^ q] at h1
  simp only [zero_add, TwoLevel.chain_volume_cube, ← hv, ← hW] at h1
  have e1 : ∑ z ∈ (finite_cellIndex d (m' - N) m').toFinset, μ.real
    (closure (cube (latticePt (m' - N) z) (m' - N))) ^ q =
      v ^ (q - 1) * W * (W⁻¹ * ∑ z ∈ (finite_cellIndex d (m' - N) m').toFinset,
        v * (v⁻¹ * μ.real (closure (cube (latticePt (m' - N) z) (m' - N)))) ^ q) := by
    rw [mul_assoc, mul_inv_cancel_left₀ hW0.ne', Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have h3 : v ^ (q - 1) * (v * v⁻¹ ^ q) = 1 := by
      rw [← mul_assoc, ← Real.rpow_add_one hv0.ne', sub_add_cancel,
        ← Real.mul_rpow hv0.le (by positivity),
        mul_inv_cancel₀ hv0.ne', Real.one_rpow]
    rw [Real.mul_rpow (by positivity) measureReal_nonneg, ← mul_assoc v, ← mul_assoc, h3, one_mul]
  have e2 : v ^ (q - 1) = W ^ (q - 1) * (3 : ℝ) ^ (-(d * (q - 1) * N)) := by
    rw [hvW, Real.mul_rpow hW0.le (by positivity), ← Real.rpow_mul (by norm_num)]
    exact congrArg _ (congrArg _ (by ring))
  rw [e1]
  calc _ ≤ v ^ (q - 1) * W * (3 : ℝ) ^ ((e + ε / 2) * N) :=
         mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = W ^ (q - 1) * W * ((3 : ℝ) ^ (-(d * (q - 1) * N)) * (3 : ℝ) ^ ((e + ε / 2) * N)) := by
      rw [e2]; ring
    _ ≤ (3 : ℝ) ^ (ε / 2 * N) * ((3 : ℝ) ^ (-(d * (q - 1) * N)) * (3 : ℝ) ^ ((e + ε / 2) * N)) := by
      gcongr
    _ = _ := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        exact congrArg _ (by ring)

/-- The number of the closed cells which meet a hyperplane. -/
private theorem card_hyperplane_le (m' : ℤ) (N : ℕ) (i : Fin d) (t : ℝ) (T : Finset (Fin d → ℤ))
    (hT : ∀ z ∈ T, z ∈ cellIndex d (m' - N) m' ∧ |t - (3 : ℝ) ^ (m' - N) * z i| ≤
      (3 : ℝ) ^ (m' - N) / 2) :
    (T.card : ℝ) ≤ 2 * (3 * (3 : ℝ) ^ N) ^ (d - 1) := by
  classical
  have h3 : (0 : ℝ) < 3 ^ (m' - N) := by positivity
  set j : ℤ := ⌈t / (3 : ℝ) ^ (m' - N) - 1 / 2⌉ with hj
  let B (k : Fin d) : Finset ℤ := if k = i then {j, j + 1} else Finset.Icc (-(3 ^ N)) (3 ^ N)
  have hsub : T ⊆ Fintype.piFinset B := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hT z hz
    refine Fintype.mem_piFinset.2 fun k ↦ ?_
    by_cases hk : k = i
    · subst hk
      simp only [B, ite_true, Finset.mem_insert, Finset.mem_singleton]
      have h4 : |t / (3 : ℝ) ^ (m' - N) - z k| ≤ 1 / 2 := by
        have e : t / (3 : ℝ) ^ (m' - N) - z k = (t - (3 : ℝ) ^ (m' - N) * z k) / (3 : ℝ) ^
          (m' - N) := by field_simp
        rw [e, abs_div, abs_of_pos h3, div_le_iff₀ h3]
        linarith only [hz2]
      obtain ⟨h5, h6⟩ := abs_le.1 h4
      have h7 : j ≤ z k := Int.ceil_le.2 (by linarith only [h6])
      have h8 : (z k : ℝ) - 1 ≤
        j := by linarith only [Int.le_ceil (t / (3 : ℝ) ^ (m' - N) - 1 / 2), hj, h5]
      have h9 : z k - 1 ≤ j := by exact_mod_cast h8
      omega
    · simp only [B, ite_eq_right hk, Finset.mem_Icc]
      have h4 : latticePt (m' - N) z ∈ cube (0 : Vec d) m' := by
        rw [cube_zero_eq]
        exact hz1
      rw [IntermittentField.Dimension.cube_eq_ball, mem_ball_zero_iff] at h4
      have h5 : |(3 : ℝ) ^ (m' - N) * z k| < 3 ^ m' / 2 :=
        (norm_le_pi_norm (latticePt (m' - N) z) k).trans_lt h4
      have h6 : (3 : ℝ) ^ m' = 3 ^ (m' - N) * 3 ^ N := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num), sub_add_cancel]
      rw [abs_mul, abs_of_pos h3, h6, mul_div_assoc] at h5
      have h7 := lt_of_mul_lt_mul_left h5 h3.le
      have h8 : |(z k : ℝ)| ≤ 3 ^ N := by linarith only [h7, show (0 : ℝ) < 3 ^ N by positivity]
      have h9 : |z k| ≤ 3 ^ N := by exact_mod_cast h8
      exact abs_le.1 h9
  have hcard : (Fintype.piFinset B).card = 2 * (2 * 3 ^ N + 1) ^ (d - 1) := by
    rw [Fintype.card_piFinset, Fintype.prod_eq_mul_prod_compl i, Finset.prod_congr rfl (g :=
      fun _ ↦ 2 * 3 ^ N + 1),
      Finset.prod_const, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    · simp [B]
    · intro k hk
      have hk' : k ≠ i := by simpa using hk
      simp only [B, ite_eq_right hk', Int.card_Icc]
      have : ((3 ^ N + 1 - -(3 ^ N) : ℤ)) = ((2 * 3 ^ N + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
  have h1 : (T.card : ℝ) ≤ ((2 * (2 * 3 ^ N + 1) ^ (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast hcard ▸ Finset.card_le_card hsub
  refine h1.trans ?_
  push_cast
  have h2 : (1 : ℝ) ≤ 3 ^ N := one_le_pow₀ (by norm_num)
  gcongr
  linarith only [h2]

/-- **Null hyperplanes.** An upper rate `e < q - 1` of the averages of `(μ(Q̄)/|Q|)^q` for one
`q > 1`, on every cube centred at zero. -/
theorem measure_hyperplane_eq_zero {μ : Measure (Vec d)} [IsFiniteMeasure μ] {e q : ℝ} (hq : 1 < q)
    (he : e < q - 1)
    (h : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, cellAvg (cellIndex d (k - N) k) (fun z ↦
      ((volume (cube (latticePt (k - N) z.1) (k - N))).toReal⁻¹ *
        μ.real (closure (cube (latticePt (k - N) z.1) (k - N)))) ^ q) ≤ (3 : ℝ) ^ ((e + ε) * N))
          (i : Fin d) (t : ℝ) :
    μ {y | y i = t} = 0 := by
  classical
  have hd1 : 1 ≤ d := i.pos
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have hcube (k : ℕ) : μ ({y | y i = t} ∩ cube 0 k) = 0 := by
    set a : ℝ := μ.real ({y | y i = t} ∩ cube 0 k) with ha
    set ε : ℝ := (q - 1 - e) / 2 with hε
    have hε0 : 0 < ε := half_pos (sub_pos.2 he)
    have hbound : ∀ᶠ N : ℕ in atTop, a ^ q ≤ (3 : ℝ) ^ (-(ε / 2) * N) := by
      filter_upwards [eventually_sum_closed_le k (h k) ε hε0, eventually_mul_pow_le_rpow
        ((2 * 3 ^ (d - 1) : ℝ) ^ (q - 1)) 0 (half_pos hε0)] with N h1 h2
      rw [pow_zero, mul_one] at h2
      set n : ℤ := k - N with hn
      set S := (finite_cellIndex d n k).toFinset
      let g (z : Fin d → ℤ) : ℝ := μ.real (closure (cube (latticePt n z) n))
      set T := S.filter fun z ↦ (closure (cube (latticePt n z) n) ∩ {y | y i = t}).Nonempty with hT
      have hcov : {y | y i = t} ∩ cube 0 k ⊆ ⋃ z ∈ T, closure (cube (latticePt n z) n) := by
        rintro y ⟨hy, hyk⟩
        have h3 := Cells.closure_cube_subset_biUnion_closure 0 (k : ℤ) n (by omega)
          (subset_closure (show y ∈ cube (latticePt k 0) k by rwa [TwoLevel.latticePt_zero]))
        obtain ⟨Q, hQ, hyQ⟩ := Set.mem_iUnion₂.1 h3
        obtain ⟨w, hw, rfl⟩ := Cells.mem_cubeCells.1 hQ
        rw [TwoLevel.latticePt_zero, zero_add] at hyQ
        exact Set.mem_iUnion₂.2 ⟨w, Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hw, y,
          hyQ, hy⟩, hyQ⟩
      have hcard : (T.card : ℝ) ≤ 2 * (3 * (3 : ℝ) ^ N) ^ (d - 1) :=
        card_hyperplane_le k N i t T fun z hz ↦ by
        obtain ⟨hz1, y, hy1, hy2⟩ := Finset.mem_filter.1 hz
        refine ⟨(Set.Finite.mem_toFinset _).1 hz1, ?_⟩
        rw [IntermittentField.Dimension.closure_cube_eq, mem_closedBall_iff_norm] at hy1
        rw [← show y i = t from hy2]
        exact (norm_le_pi_norm (y - latticePt n z) i).trans hy1
      have h4 : a ≤ ∑ z ∈ T, g z :=
        (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le T _)
      calc a ^ q ≤ (∑ z ∈ T, g z) ^ q := Real.rpow_le_rpow measureReal_nonneg h4
             (by linarith only [hq])
        _ ≤ (T.card : ℝ) ^ (q - 1) * ∑ z ∈ T, g z ^ q :=
            Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg _ hq.le fun z _ ↦ measureReal_nonneg
        _ ≤ (2 * (3 * (3 : ℝ) ^ N) ^ (d - 1)) ^ (q - 1) *
          (3 : ℝ) ^ ((e - d * (q - 1) + ε) * N) := by
            refine mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard hq1.le) (le_trans ?_ h1)
              (Finset.sum_nonneg fun z _ ↦ Real.rpow_nonneg measureReal_nonneg _) (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun z _ _ ↦ Real.rpow_nonneg measureReal_nonneg _
        _ = (2 * 3 ^ (d - 1) : ℝ) ^ (q - 1) * (3 : ℝ) ^ (-ε * N) := by
            have h5 : ((3 : ℝ) ^ N) ^ (d - 1) = (3 : ℝ) ^ (((d : ℝ) - 1) * N) := by
              rw [← pow_mul, ← Real.rpow_natCast]
              refine congrArg _ ?_
              rw [Nat.cast_mul, Nat.cast_sub hd1, Nat.cast_one, mul_comm]
            rw [mul_pow, h5, ← mul_assoc, Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by norm_num),
              mul_assoc, ← Real.rpow_add (by norm_num)]
            refine congrArg _ (congrArg _ ?_)
            rw [hε]
            ring
        _ ≤ (3 : ℝ) ^ (ε / 2 * N) * (3 : ℝ) ^ (-ε * N) := by gcongr
        _ = _ := by
            rw [← Real.rpow_add (by norm_num)]
            exact congrArg _ (by ring)
    have hlim : Tendsto (fun N : ℕ ↦ (3 : ℝ) ^ (-(ε / 2) * N)) atTop (𝓝 0) :=
      (tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith only [hε0]))
    have h0 : a ^ q ≤ 0 := ge_of_tendsto hlim hbound
    have ha0 : 0 ≤ a := measureReal_nonneg
    have ha1 : a = 0 := by
      by_contra hne
      exact absurd h0 (not_le.2 (Real.rpow_pos_of_pos (lt_of_le_of_ne ha0 (Ne.symm hne)) _))
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 ha1
  refine measure_mono_null (fun y hy ↦ ?_) (measure_iUnion_null hcube)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * ‖y‖) (by norm_num : (1 : ℝ) < 3)
  refine Set.mem_iUnion.2 ⟨k, hy, ?_⟩
  rw [IntermittentField.Dimension.cube_eq_ball, mem_ball_zero_iff, zpow_natCast]
  linarith only [hk]

/-- The faces of all cubes are null if all hyperplanes `{y_i = t}` are. -/
theorem measure_frontier_cube_eq_zero {μ : Measure (Vec d)}
    (h : ∀ (i : Fin d) (t : ℝ), μ {y | y i = t} = 0)
    (c : Vec d) (n : ℤ) : μ (frontier (cube c n)) = 0 := by
  have h3 : (0 : ℝ) < 3 ^ n / 2 := by positivity
  refine measure_mono_null (t := ⋃ i : Fin d,
    ({y | y i = c i + 3 ^ n / 2} ∪ {y | y i = c i - 3 ^ n / 2})) (fun y hy ↦ ?_)
    (measure_iUnion_null fun i ↦ measure_union_null (h i _) (h i _))
  rw [IntermittentField.Dimension.cube_eq_ball, frontier_ball _ h3.ne', mem_sphere_iff_norm] at hy
  by_contra hne
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or] at hne
  refine hy.not_lt ((pi_norm_lt_iff h3).2 fun i ↦ lt_of_le_of_ne (hy ▸ norm_le_pi_norm (y - c) i)
    fun h' ↦ ?_)
  rw [Real.norm_eq_abs, abs_eq h3.le, Pi.sub_apply] at h'
  rcases h' with h' | h'
  · exact (hne i).1 (by linarith only [h'])
  · exact (hne i).2 (by linarith only [h'])

/-- **The lower local dimension from the upper rates.** For every `s < a` one order `q > 1` has an
upper rate `e < (d - s)(q - 1)` on every cube centred at zero. -/
theorem ae_le_lowerLocalDim_of_rates {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    (hnull : ∀ (i : Fin d) (t : ℝ), μ {y | y i = t} = 0) {a : ℝ}
    (h : ∀ s < a, ∃ q e : ℝ, 1 < q ∧ s * (q - 1) < d * (q - 1) - e ∧ ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
      cellAvg (cellIndex d (k - N) k)
        (fun z ↦ ((volume (cube (latticePt (k - N) z.1) (k - N))).toReal⁻¹ *
        μ.real (closure (cube (latticePt (k - N) z.1) (k - N)))) ^ q) ≤ (3 : ℝ) ^ ((e + ε) * N)) :
    ∀ᵐ x ∂μ, (a : EReal) ≤ lowerLocalDim μ x := by
  have hfr := measure_frontier_cube_eq_zero hnull
  -- one cube and one `s < a`
  have hone (s : ℝ) (hs : s < a) (k : ℕ) : ∀ᵐ x ∂μ, x ∈ cube (0 : Vec d) k → (s : EReal) ≤
    lowerLocalDim μ x := by
    obtain ⟨q, e, hq, hsq, H⟩ := h s hs
    have hq0 : 0 < q := by linarith only [hq]
    obtain ⟨t', ht1', ht2⟩ := exists_between hsq
    obtain ⟨t, ht1, htt⟩ := exists_between ht1'
    have hm : MeasurableSet (cube (0 : Vec d) k) := measurableSet_cube _ _
    have h1 := Dimension.Lower.ae_le_lowerLocalDim_of_tsum_rpow_le (μ := μ.restrict (cube 0 k))
      (fun n z ↦ nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans_eq (hfr _ _))) hq ht1
        (by
        have hT : Tendsto (fun N : ℕ ↦ k + N) atTop atTop :=
          tendsto_atTop_mono (fun N ↦ Nat.le_add_left N k) tendsto_id
        have hd' : 0 < d * (q - 1) - e - t' := sub_pos.2 ht2
        have hlin :=
          (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 htt)).eventually_ge_atTop
          (-(t' * k))
        filter_upwards [hT.eventually (eventually_sum_closed_le k (H k) _ hd'), hlin] with N hN hlin
        have e1 : (k : ℤ) - ((k + N : ℕ) : ℤ) = -(N : ℤ) := by push_cast; ring
        rw [e1] at hN
        rw [tsum_eq_sum (s := (finite_cellIndex d (-(N : ℤ)) k).toFinset) fun w hw ↦ ?_]
        · refine (Finset.sum_le_sum fun w _ ↦ ENNReal.rpow_le_rpow
            ((Measure.restrict_apply_le _ _).trans (measure_mono subset_closure)) hq0.le).trans ?_
          have e2 (w : Fin d → ℤ) : μ (closure (cube (latticePt (-(N : ℤ)) w) (-(N : ℤ)))) ^ q =
              ENNReal.ofReal (μ.real (closure (cube (latticePt (-(N : ℤ)) w) (-(N : ℤ)))) ^ q) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hq0.le, ofReal_measureReal]
          simp only [e2]
          rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ Real.rpow_nonneg measureReal_nonneg _]
          refine ENNReal.ofReal_le_ofReal (hN.trans ?_)
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast
          linarith only [hlin]
        · have hdis : cube (latticePt (-(N : ℤ)) w) (-(N : ℤ)) ∩ cube 0 k = ∅ := by
            by_contra hne
            obtain ⟨y, hy1, hy2⟩ := Set.nonempty_iff_ne_empty.2 hne
            rw [← TwoLevel.latticePt_zero (k : ℤ)] at hy2
            have h2 := Cells.cube_subset_of_mem (by omega) hy2 hy1 (Cells.latticePt_mem_cube _ w)
            rw [TwoLevel.latticePt_zero, cube_zero_eq] at h2
            exact hw ((Set.Finite.mem_toFinset _).2 h2)
          rw [Measure.restrict_apply (measurableSet_cube _ _), hdis, measure_empty,
            ENNReal.zero_rpow_of_pos hq0])
    refine (ae_restrict_iff' hm).1 ?_
    filter_upwards [h1, Dimension.Measures.ae_localDim_eq_of_le (Measure.restrict_le_self (μ :=
      μ) (s := cube 0 k))]
      with x hx hx'
    exact hx'.1 ▸ hx
  have hall : ∀ᵐ x ∂μ, ∀ j k : ℕ, x ∈ cube (0 : Vec d) k → ((a - 1 / ((j : ℝ) + 1) : ℝ) : EReal) ≤
    lowerLocalDim μ x :=
    ae_all_iff.2 fun j ↦ ae_all_iff.2 (hone _ (sub_lt_self _ (by positivity)))
  filter_upwards [hall] with x hx
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * ‖x‖) (by norm_num : (1 : ℝ) < 3)
  have hxk : x ∈ cube (0 : Vec d) k := by
    rw [IntermittentField.Dimension.cube_eq_ball, mem_ball_zero_iff, zpow_natCast]
    linarith only [hk]
  have hlim : Tendsto (fun j : ℕ ↦ ((a - 1 / ((j : ℝ) + 1) : ℝ) : EReal)) atTop
    (𝓝 (a : EReal)) := by
    have h1 := (tendsto_const_nhds (x := a)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at h1
    exact EReal.tendsto_coe.2 h1
  exact le_of_tendsto' hlim fun j ↦ hx j k hxk

end ScalarMultifractal.Forced
