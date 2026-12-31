module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import MatrixChaos.Frozen.Defs.lowerLocalDim
import MatrixChaos.Spectra.Addresses.Radii
import IntermittentField.Exponents.Dimension.Cells
import QuenchedIntermittency.Common.Rates.BorelCantelli
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Cells.Faces

/-! # From the masses of cells to the masses of balls (Theorem 3.1(b))

Source: `sections/05-dimension.tex:41-52`. For a finite measure on `ℝ^d` with null cell faces the ball `B(x, 3^{-N})` is
covered up to a null set by the cell of `x` and its neighbours. The elementary inequality (e.dm.young), Markov's
inequality and the Borel–Cantelli lemma for the measure turn a bound for `∑_Q μ(Q)^q`, `q > 1`, into a lower bound for
the lower local dimension almost everywhere. The sums are over all lattice cells of one scale; for the restriction of a
measure to a bounded set only finitely many terms are not zero. -/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Dimension.Lower

variable {d : ℕ}

/-- **(e.dm.young)** for masses `a` indexed by the lattice and a finite set `s` of neighbours, `r = q - 1 > 0`. -/
theorem tsum_mul_sum_rpow_le {G : Type*} [AddCommGroup G] (a : G → ℝ≥0∞) (s : Finset G) {r : ℝ} (hr : 0 < r) :
    ∑' w, a w * (∑ v ∈ s, a (w + v)) ^ r ≤ 2 * (s.card : ℝ≥0∞) ^ (r + 1) * ∑' w, a w ^ (r + 1) := by
  have hyoung (x y : ℝ≥0∞) : x * y ^ r ≤ x ^ (r + 1) + y ^ (r + 1) := by
    rw [ENNReal.rpow_add_of_nonneg _ _ hr.le zero_le_one, ENNReal.rpow_add_of_nonneg _ _ hr.le zero_le_one,
      ENNReal.rpow_one, ENNReal.rpow_one]
    rcases le_total x y with h | h
    · exact (mul_comm x _).trans_le ((mul_le_mul_right h _).trans le_add_self)
    · exact (mul_comm x _).trans_le ((mul_le_mul_left (ENNReal.rpow_le_rpow h hr.le) _).trans le_self_add)
  have hpt (w : G) : a w * (∑ v ∈ s, a (w + v)) ^ r ≤
      (s.card : ℝ≥0∞) ^ r * ∑ v ∈ s, (a w ^ (r + 1) + a (w + v) ^ (r + 1)) := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [ENNReal.zero_rpow_of_pos hr]
    obtain ⟨v₀, hv₀, hmax⟩ := s.exists_max_image (fun v ↦ a (w + v)) hs
    have hsum : ∑ v ∈ s, a (w + v) ≤ s.card * a (w + v₀) := by
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul s _ _ hmax
    calc _ ≤ a w * (s.card * a (w + v₀)) ^ r := by gcongr
      _ = (s.card : ℝ≥0∞) ^ r * (a w * a (w + v₀) ^ r) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, mul_left_comm]
      _ ≤ _ := by
          gcongr
          exact (hyoung _ _).trans (Finset.single_le_sum (f := fun v ↦ a w ^ (r + 1) + a (w + v) ^ (r + 1))
            (fun _ _ ↦ zero_le) hv₀)
  refine (ENNReal.tsum_le_tsum hpt).trans_eq ?_
  have hshift (v : G) : ∑' w, a (w + v) ^ (r + 1) = ∑' w, a w ^ (r + 1) :=
    (Equiv.addRight v).tsum_eq fun w ↦ a w ^ (r + 1)
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
  simp only [ENNReal.tsum_add, hshift, ← two_mul, Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.rpow_add_of_nonneg _ _ hr.le zero_le_one, ENNReal.rpow_one]
  ring

/-- The offsets of a cell and its neighbours. -/
private abbrev offsets (d : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-1) 1

/-- A ball of radius `3^n` about a point of a cell of scale `n` has at most the mass of the cell and its neighbours, if the
faces are null. -/
private theorem measure_ball_le {μ : Measure (Vec d)}
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), μ (frontier (cube (latticePt n z) n)) = 0) {n : ℤ} {w : Fin d → ℤ} {x : Vec d}
    (hx : x ∈ cube (latticePt n w) n) :
    μ (Metric.ball x ((3 : ℝ) ^ n)) ≤ ∑ v ∈ offsets d, μ (cube (latticePt n (w + v)) n) := by
  have hcl (z : Fin d → ℤ) : μ (closure (cube (latticePt n z) n)) ≤ μ (cube (latticePt n z) n) := by
    rw [closure_eq_self_union_frontier]
    exact (measure_union_le _ _).trans_eq (by rw [hfr, add_zero])
  refine (measure_mono fun y hy ↦ ?_).trans ((measure_biUnion_finset_le (offsets d)
    fun v ↦ closure (cube (latticePt n (w + v)) n)).trans (Finset.sum_le_sum fun v _ ↦ hcl _))
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  have hy' := Cells.mem_closure_cube_cellOf n y
  have hyx : dist y x < 3 ^ n := hy
  rw [IntermittentField.Dimension.closure_cube_eq, Metric.mem_closedBall] at hy'
  rw [IntermittentField.Dimension.cube_eq_ball, Metric.mem_ball] at hx
  refine Set.mem_iUnion₂.2 ⟨cellOf n y - w, Fintype.mem_piFinset.2 fun i ↦ ?_, ?_⟩
  · have h1 := abs_le.1 ((dist_le_pi_dist y _ i).trans hy')
    have h2 := abs_lt.1 ((dist_le_pi_dist y x i).trans_lt hyx)
    have h3' := abs_lt.1 ((dist_le_pi_dist x _ i).trans_lt hx)
    simp only [latticePt, Pi.smul_apply, smul_eq_mul] at h1 h3'
    have hlt : ((cellOf n y i - w i : ℤ) : ℝ) < 2 := by
      push_cast
      nlinarith [h1.1, h2.2, h3'.2]
    have hgt : (-2 : ℝ) < ((cellOf n y i - w i : ℤ) : ℝ) := by
      push_cast
      nlinarith [h1.2, h2.1, h3'.1]
    rw [Finset.mem_Icc, Pi.sub_apply]
    have hlt' : cellOf n y i - w i < 2 := by exact_mod_cast hlt
    have hgt' : -2 < cellOf n y i - w i := by exact_mod_cast hgt
    omega
  · rw [add_sub_cancel, IntermittentField.Dimension.closure_cube_eq, Metric.mem_closedBall]
    exact hy'

/-- **From cells to balls.** Let `μ` be a finite measure with null cell faces and `q > 1`. If `∑_Q μ(Q)^q ≤ 3^{-tN}` over
the cells of scale `-N`, for all large `N`, then `dim_loc(μ, x) ≥ s` at `μ`-almost every `x`, for every `s < t/(q - 1)`. -/
theorem ae_le_lowerLocalDim_of_tsum_rpow_le {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), μ (frontier (cube (latticePt n z) n)) = 0) {q s t : ℝ} (hq : 1 < q)
    (hs : s * (q - 1) < t)
    (hsum : ∀ᶠ N : ℕ in atTop, ∑' w : Fin d → ℤ, μ (cube (latticePt (-(N : ℤ)) w) (-(N : ℤ))) ^ q ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(t * N)))) :
    ∀ᵐ x ∂μ, (s : EReal) ≤ lowerLocalDim μ x := by
  have hr : 0 < q - 1 := sub_pos.2 hq
  let Q (N : ℕ) (w : Fin d → ℤ) : Set (Vec d) := cube (latticePt (-(N : ℤ)) w) (-(N : ℤ))
  let bad (N : ℕ) : Set (Vec d) := {x | (∃ w, x ∈ Q N w) ∧
    ENNReal.ofReal ((3 : ℝ) ^ (-(s * N))) < μ (Metric.ball x ((3 : ℝ) ^ (-(N : ℤ))))}
  let K : ℝ≥0∞ := 2 * ((offsets d).card : ℝ≥0∞) ^ (q - 1 + 1)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _))
  -- Markov's inequality on the cells
  have hbad (N : ℕ) : μ (bad N) ≤ ENNReal.ofReal ((3 : ℝ) ^ (s * (q - 1) * N)) * (K * ∑' w, μ (Q N w) ^ q) := by
    have hcell (w : Fin d → ℤ) : μ (bad N ∩ Q N w) ≤ ENNReal.ofReal ((3 : ℝ) ^ (s * (q - 1) * N)) *
        (μ (Q N w) * (∑ v ∈ offsets d, μ (Q N (w + v))) ^ (q - 1)) := by
      rcases (bad N ∩ Q N w).eq_empty_or_nonempty with he | ⟨x, hxb, hxw⟩
      · rw [he, measure_empty]
        exact zero_le
      have h1 := hxb.2.le.trans (measure_ball_le hfr hxw)
      have h2 : 1 ≤ ENNReal.ofReal ((3 : ℝ) ^ (s * (q - 1) * N)) * (∑ v ∈ offsets d, μ (Q N (w + v))) ^ (q - 1) := by
        refine le_trans (le_of_eq ?_) (mul_le_mul_right (ENNReal.rpow_le_rpow h1 hr.le) _)
        rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), ← ENNReal.ofReal_one]
        congr 1
        rw [show s * (q - 1) * N + -(s * N) * (q - 1) = 0 by ring, Real.rpow_zero]
      calc _ ≤ μ (Q N w) := measure_mono Set.inter_subset_right
        _ ≤ μ (Q N w) * _ := le_mul_of_one_le_right' h2
        _ = _ := by rw [mul_left_comm]
    calc μ (bad N) ≤ μ (⋃ w, bad N ∩ Q N w) := measure_mono fun x hx ↦
          let ⟨w, hw⟩ := hx.1
          Set.mem_iUnion.2 ⟨w, hx, hw⟩
      _ ≤ ∑' w, μ (bad N ∩ Q N w) := measure_iUnion_le _
      _ ≤ _ := (ENNReal.tsum_le_tsum hcell).trans_eq ENNReal.tsum_mul_left
      _ ≤ _ := by
          gcongr
          have := tsum_mul_sum_rpow_le (fun w ↦ μ (Q N w)) (offsets d) hr
          simpa only [K, sub_add_cancel] using this
  have hc : 0 < (t - s * (q - 1)) * Real.log 3 := mul_pos (sub_pos.2 hs) (Real.log_pos (by norm_num))
  have hBC := QuenchedIntermittency.Common.qicommon_ae_eventually_notMem_exp μ (S := bad) hc K.toReal (hsum.mono fun N hN ↦ by
    refine (hbad N).trans ((mul_le_mul_right (mul_le_mul_right hN _) _).trans_eq ?_)
    rw [← ENNReal.ofReal_toReal hK, mul_left_comm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    congr 3
    ring)
  filter_upwards [hBC, Cells.ae_exists_mem_cube hfr] with x hx hxc
  refine Spectra.Addresses.le_lowerLocalDim_of_triadic one_pos (hx.mono fun N hN ↦ ?_)
  have h1 : (1 : ℝ) / 3 ^ N = 3 ^ (-(N : ℤ)) := by rw [zpow_neg, zpow_natCast, one_div]
  rw [h1, ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
  have := not_lt.1 fun h ↦ hN ⟨hxc _, h⟩
  rw [← Real.rpow_intCast] at this
  refine this.trans_eq ?_
  congr 2
  push_cast
  ring

end ScalarMultifractal.Dimension.Lower
