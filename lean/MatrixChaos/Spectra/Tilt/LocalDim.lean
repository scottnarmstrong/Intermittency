module

public import MatrixChaos.Frozen.Defs.closedCube
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.openCube
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MatrixChaos.Spectra.Addresses.Radii
import MatrixChaos.Spectra.Tilt.CubeGeometry
import MatrixChaos.Common.Partition.Cells
import MatrixChaos.Frozen.Defs.cubeCells
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! A lower bound for the local dimension from cube moments (`12-spectra.tex:88`): Chebyshev's
inequality on the cells of a triadic grid and the Borel–Cantelli lemma for the sampling measure. -/

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ}

private theorem ball_subset_closedCube {a x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ closedCube a r hr) :
    ball x r ⊆ closedCube (a - WithLp.toLp 2 fun _ => r) (3 * r) (by positivity) := by
  refine fun y hy => (mem_tiltCube _).2 fun i => ?_
  have hxi := (mem_tiltCube hr).1 hx i
  have hyi := abs_lt.1 ((PiLp.dist_apply_le y x i).trans_lt (mem_ball.1 hy))
  change a i - r ≤ y i ∧ y i ≤ a i - r + 3 * r
  constructor <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]

/-- Cube moments of order `1 + q` which beat the volume count by a power give, at almost every
point of an open cube, the power bound for the balls along the triadic radii. -/
private theorem ae_eventually_ball_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (hd : 0 < d)
    {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {q η c K R : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hR : 0 < R)
    (hM : ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r), r ≤ 1 →
      AEMeasurable (fun ω => σ ω (closedCube a r hr) ^ (1 + q)) P ∧
      ∫⁻ ω, σ ω (closedCube a r hr) ^ (1 + q) ∂P ≤ ENNReal.ofReal (K * r ^ (d + q * η + c)))
    (hK : 0 ≤ K) (a : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, x ∈ openCube a R hR → ∀ᶠ N : ℕ in atTop,
      σ ω (ball x (R / 3 ^ N)) ≤ ENNReal.ofReal ((R / 3 ^ N) ^ η) := by
  classical
  let r (N : ℕ) : ℝ := R / 3 ^ N
  have hr (N : ℕ) : 0 < r N := by positivity
  let b (N : ℕ) (k : Fin d → Fin (3 ^ N)) : EuclideanSpace ℝ (Fin d) :=
    a + WithLp.toLp 2 fun i => r N * ((k i : ℕ) : ℤ)
  let Q (N : ℕ) (k : Fin d → Fin (3 ^ N)) := closedCube (b N k) (r N) (hr N)
  let T (N : ℕ) (k : Fin d → Fin (3 ^ N)) :=
    closedCube (b N k - WithLp.toLp 2 fun _ => r N) (3 * r N) (by have := hr N; positivity)
  have hQT N k : Q N k ⊆ T N k := fun x hx => ball_subset_closedCube (hr N) hx (mem_ball_self (hr N))
  let H (N : ℕ) (ω : Ω) : ℝ≥0∞ :=
    ∑ k, ENNReal.ofReal (r N ^ (-(q * η))) * σ ω (T N k) ^ (1 + q)
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, 3 * R ≤ 3 ^ N₀ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (3 * R) (by norm_num : (1 : ℝ) < 3)
    exact ⟨n, hn.le⟩
  have hsmall (N : ℕ) : 3 * r (N + N₀) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (by positivity)]
    exact hN₀.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  have hTm N k := hM (b (N + N₀) k - WithLp.toLp 2 fun _ => r (N + N₀)) (3 * r (N + N₀))
    (by have := hr (N + N₀); positivity) (hsmall N)
  have hHm (N : ℕ) : AEMeasurable (H (N + N₀)) P :=
    Finset.aemeasurable_fun_sum _ fun k _ => (hTm N k).1.const_mul _
  let K' : ℝ := R ^ d * (K * 3 ^ (d + q * η + c))
  have hHle (N : ℕ) : ∫⁻ ω, H (N + N₀) ω ∂P ≤ ENNReal.ofReal (K' * r (N + N₀) ^ c) := by
    let n := N + N₀
    have hρ := hr n
    calc
      _ = ∑ k, ENNReal.ofReal (r n ^ (-(q * η))) * ∫⁻ ω, σ ω (T n k) ^ (1 + q) ∂P := by
        rw [lintegral_finsetSum' _ fun k _ => (hTm N k).1.const_mul _]
        exact Finset.sum_congr rfl fun k _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∑ _ : Fin d → Fin (3 ^ n), ENNReal.ofReal (r n ^ (-(q * η))) *
          ENNReal.ofReal (K * (3 * r n) ^ (d + q * η + c)) := by
        gcongr with k
        exact (hTm N k).2
      _ = ENNReal.ofReal ((3 ^ n) ^ d * (r n ^ (-(q * η)) *
          (K * (3 * r n) ^ (d + q * η + c)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (3 ^ n) ^ d)]
        congr 1
        rw [← ENNReal.ofReal_natCast]
        push_cast
        rfl
      _ = _ := by
        congr 1
        have h3 : ((3 : ℝ) ^ n) ^ d * r n ^ (d : ℝ) = R ^ d := by
          rw [Real.rpow_natCast, ← mul_pow]
          congr 1
          exact mul_div_cancel₀ _ (by positivity)
        have he : r n ^ (d + q * η + c) = r n ^ (d : ℝ) * r n ^ (q * η) * r n ^ c := by
          rw [Real.rpow_add hρ, Real.rpow_add hρ]
        have hcancel : r n ^ (-(q * η)) * r n ^ (q * η) = 1 := by
          rw [← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero]
        rw [Real.mul_rpow (by norm_num) hρ.le, he]
        linear_combination (K * 3 ^ (d + q * η + c) * r n ^ c) *
          (((3 : ℝ) ^ n) ^ d * r n ^ (d : ℝ) * hcancel + h3)
  have hsum : ∑' N, ENNReal.ofReal (K' * r (N + N₀) ^ c) ≠ ∞ := by
    have hbase : (1 / 3 : ℝ) ^ c < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hc
    have he (N : ℕ) : K' * r (N + N₀) ^ c = K' * r N₀ ^ c * ((1 / 3 : ℝ) ^ c) ^ N := by
      have : r (N + N₀) = r N₀ * (1 / 3 : ℝ) ^ N := by
        dsimp only [r]
        rw [pow_add, div_pow, one_pow]
        field_simp
      rw [this, Real.mul_rpow (hr N₀).le (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), mul_comm (N : ℝ), Real.rpow_mul_natCast (by norm_num)]
      ring
    simp_rw [he]
    have hK' : 0 ≤ K' * r N₀ ^ c := by have := hr N₀; positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)]
    · exact ENNReal.ofReal_ne_top
    · exact (summable_geometric_of_lt_one (by positivity) hbase).mul_left _
  have hfinite : ∀ᵐ ω ∂P, ∑' N, H (N + N₀) ω < ∞ := by
    refine ae_lt_top' (AEMeasurable.tsum hHm) ?_
    rw [lintegral_tsum hHm]
    exact ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum hHle)
  filter_upwards [hfinite] with ω hω
  let U (N : ℕ) := ⋃ k, if ENNReal.ofReal (r N ^ η) < σ ω (T N k) then Q N k else ∅
  have hU (N : ℕ) : σ ω (U N) ≤ H N ω := by
    refine (measure_iUnion_le _).trans ((tsum_fintype _).trans_le (Finset.sum_le_sum fun k _ => ?_))
    split_ifs with hk
    · refine (measure_mono (hQT N k)).trans ?_
      have hq1 : 1 ≤ ENNReal.ofReal (r N ^ (-(q * η))) * σ ω (T N k) ^ q := by
        calc
          (1 : ℝ≥0∞) = ENNReal.ofReal (r N ^ (-(q * η))) * ENNReal.ofReal (r N ^ η) ^ q := by
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hr N).le _) hq.le,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (hr N).le _), ← Real.rpow_mul (hr N).le,
              ← Real.rpow_add (hr N)]
            ring_nf
            simp
          _ ≤ _ := by gcongr
      calc
        σ ω (T N k) ≤ (ENNReal.ofReal (r N ^ (-(q * η))) * σ ω (T N k) ^ q) * σ ω (T N k) :=
          le_mul_of_one_le_left zero_le hq1
        _ = _ := by
          rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hq.le, ENNReal.rpow_one, mul_assoc,
            mul_comm (_ ^ q)]
    · simp
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hω.ne
    (ENNReal.tsum_le_tsum fun N => hU (N + N₀)))] with x hx hxa
  obtain ⟨M, hx⟩ := eventually_atTop.1 hx
  filter_upwards [eventually_ge_atTop (M + N₀)] with n hn
  have hxn := hx (n - N₀) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hxn
  obtain ⟨A, hA, hxA, _⟩ := exists_cubeCells_mem_subset_ball hR hd n hxa
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hA
  have hxQ : x ∈ Q n k := hxA
  by_contra! hlt
  refine hxn (mem_iUnion.2 ⟨k, ?_⟩)
  rwa [ite_eq_left (hlt.trans_le (measure_mono (ball_subset_closedCube (hr n) hxQ)))]

/-- Cube moments of order `1 + q` which beat the volume count by a power bound the lower local
dimension at almost every point. -/
theorem ae_le_lowerLocalDim_of_cube_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 0 < d) {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {q η c K : ℝ} (hq : 0 < q)
    (hc : 0 < c) (hK : 0 ≤ K)
    (hM : ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r), r ≤ 1 →
      AEMeasurable (fun ω => σ ω (closedCube a r hr) ^ (1 + q)) P ∧
      ∫⁻ ω, σ ω (closedCube a r hr) ^ (1 + q) ∂P ≤ ENNReal.ofReal (K * r ^ (d + q * η + c))) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, (η : EReal) ≤ lowerLocalDim (σ ω) x := by
  let R (m : ℕ) : ℝ := 2 * (m + 1)
  have hR m : 0 < R m := by positivity
  let a (m : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ => -(m + 1 : ℝ)
  filter_upwards [ae_all_iff.2 fun m => ae_eventually_ball_le hd hq hc (hR m) hM hK (a m)]
    with ω hω
  filter_upwards [ae_all_iff.2 hω] with x hx
  obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
  refine Addresses.le_lowerLocalDim_of_triadic (hR m) ((hx m ?_).mono fun N h => h.trans_eq
    (ENNReal.ofReal_rpow_of_pos (div_pos (hR m) (by positivity))).symm)
  change dist (WithLp.ofLp x) (fun i => a m i + R m / 2) < R m / 2
  rw [dist_pi_lt_iff (by have := hR m; positivity)]
  intro i
  have hi : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
  have hz : a m i + R m / 2 = 0 := by dsimp only [a, R]; ring
  rw [hz, dist_zero_right]
  have : R m / 2 = m + 1 := by dsimp only [R]; ring
  linarith

end MatrixChaos.Spectra
