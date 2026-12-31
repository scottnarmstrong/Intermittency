module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.IsExactDimensional
import MatrixChaos.Spectra.ExactDimension.Interpolation
import MatrixChaos.Common.Partition.Cells
import MatrixChaos.Frozen.openCube_isOpen
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # From summable bad-cell mass to local dimensions -/

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

private theorem ball_subset_tripleCube {a x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ closedCube a r hr) : ball x r ⊆ tripleCube a r hr := by
  intro y hy
  change dist (WithLp.ofLp x) (fun i => a i + r / 2) ≤ r / 2 at hx
  change dist (WithLp.ofLp y) (fun i => (a - WithLp.toLp 2 (fun _ : Fin d => r)) i + (3 * r) / 2)
    < (3 * r) / 2
  rw [dist_pi_lt_iff (by positivity)]
  intro i
  have hx' := (dist_pi_le_iff (by positivity)).1 hx i
  have hy' := (PiLp.dist_apply_le y x i).trans_lt (mem_ball.1 hy)
  simp only [Real.dist_eq, abs_le, abs_lt, PiLp.sub_apply] at hx' hy' ⊢
  exact ⟨by linarith [hx'.1, hy'.1], by linarith [hx'.2, hy'.2]⟩

private theorem ae_eventually_good_gridCube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 0 < d) {μ σ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d)) {s I δ : ℝ} (hδ : 0 < δ)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (h : ∀ n : ℕ,
      let r : ℝ := 1 / 3 ^ n
      have hr : 0 < r := by dsimp [r]; positivity
      have hrle : r ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
      let H := fun ω => ∑' k : Fin d → ℤ,
        {k | gridCube a r hr k ⊆ tripleCube a 1 one_pos ∧
          IsBadCube (μ ω) (σ ω) s I δ hδ a r hr hrle k}.indicator
          (fun k => σ ω (gridCube a r hr k)) k
      AEMeasurable H P ∧ (∫⁻ ω, H ω ∂P) ≤ ENNReal.ofReal (C * r ^ c)) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, x ∈ openCube a 1 one_pos →
      ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((1 / 3 ^ n : ℝ) ^ (s + δ)) ≤
          μ ω (ball x (3 * Real.sqrt d * (1 / 3 ^ n))) ∧
        μ ω (ball x (1 / 3 ^ n)) ≤ ENNReal.ofReal ((1 / 3 ^ n : ℝ) ^ (s - δ)) := by
  classical
  let r (n : ℕ) : ℝ := 1 / 3 ^ n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hrle (n : ℕ) : r n ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  let p n ω (k : Fin d → ℤ) := gridCube a (r n) (hr n) k ⊆ tripleCube a 1 one_pos ∧
    IsBadCube (μ ω) (σ ω) s I δ hδ a (r n) (hr n) (hrle n) k
  let H n ω := ∑' k : Fin d → ℤ, {k | p n ω k}.indicator
    (fun k => σ ω (gridCube a (r n) (hr n) k)) k
  have hsum : (∑' n, ENNReal.ofReal (C * r n ^ c)) ≠ ∞ := by
    have hbase : (1 / 3 : ℝ) ^ c < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hc
    have he (n : ℕ) : r n ^ c = ((1 / 3 : ℝ) ^ c) ^ n := by
      rw [show r n = (1 / 3 : ℝ) ^ n by change (1 / (3 : ℝ) ^ n) = _; rw [div_pow, one_pow],
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ) c,
        Real.rpow_mul_natCast (by norm_num)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)]
    · exact ENNReal.ofReal_ne_top
    · simp_rw [he]
      exact (summable_geometric_of_lt_one (by positivity) hbase).mul_left C
  have hfinite : ∀ᵐ ω ∂P, (∑' n, H n ω) < ∞ := by
    refine ae_lt_top' (AEMeasurable.tsum fun n => (h n).1) ?_
    rw [lintegral_tsum (fun n => (h n).1)]
    exact ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun n => (h n).2)
  filter_upwards [hfinite] with ω hω
  let U n := ⋃ k : Fin d → ℤ, if p n ω k then gridCube a (r n) (hr n) k else ∅
  have hU (n : ℕ) : σ ω (U n) ≤ H n ω := by
    apply (measure_iUnion_le _).trans
    apply ENNReal.tsum_le_tsum
    intro k
    by_cases hk : p n ω k <;> simp [hk]
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hω.ne (ENNReal.tsum_le_tsum hU))]
    with x hx
  intro hxa
  have hxt : x ∈ tripleCube a 1 one_pos :=
    ball_subset_tripleCube one_pos (show x ∈ closedCube a 1 one_pos from
      Metric.ball_subset_closedBall hxa) (mem_ball_self one_pos)
  have hopen : IsOpen (tripleCube a 1 one_pos) := openCube_isOpen _ _ _
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hopen x hxt
  have hscale : Tendsto (fun n => 3 * Real.sqrt d * r n) atTop (𝓝 0) := by
    have he (n : ℕ) : r n = (1 / 3 : ℝ) ^ n := by change (1 / (3 : ℝ) ^ n) = _; rw [div_pow, one_pow]
    simp_rw [he]
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num)).const_mul (3 * Real.sqrt d)
  filter_upwards [hx, hscale.eventually (eventually_lt_nhds hε)] with n hn hsmall
  obtain ⟨Q, hQ, hxQ, hQB⟩ := exists_cubeCells_mem_subset_ball one_pos hd n hxa
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hQ
  let j (i : Fin d) : ℤ := k i
  have hsub : gridCube a (r n) (hr n) j ⊆ tripleCube a 1 one_pos :=
    hQB.trans ((ball_subset_ball hsmall.le).trans hεU)
  have hgood : ¬ IsBadCube (μ ω) (σ ω) s I δ hδ a (r n) (hr n) (hrle n) j := by
    intro hb
    exact hn (mem_iUnion.2 ⟨j, by simpa only [ite_eq_left (show p n ω j from ⟨hsub, hb⟩)] using hxQ⟩)
  simp only [IsBadCube, not_or, not_not] at hgood
  exact ⟨hgood.1.1.trans (measure_mono hQB),
    (measure_mono (ball_subset_tripleCube (hr n) hxQ)).trans hgood.2.1.2⟩

/-- Summable bad-cell mass for each positive tolerance gives the limiting local dimension
at almost every point of the sampling measure. -/
theorem ae_localDims_of_badCells {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 0 < d) {μ σ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {s I : ℝ} (hs : 0 < s)
    (h : ∀ (a : EuclideanSpace ℝ (Fin d)) (δ : ℝ) (hδ : 0 < δ),
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ,
        let r : ℝ := 1 / 3 ^ n
        have hr : 0 < r := by dsimp [r]; positivity
        have hrle : r ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
        let H := fun ω => ∑' k : Fin d → ℤ,
          {k | gridCube a r hr k ⊆ tripleCube a 1 one_pos ∧
            IsBadCube (μ ω) (σ ω) s I δ hδ a r hr hrle k}.indicator
            (fun k => σ ω (gridCube a r hr k)) k
        AEMeasurable H P ∧ (∫⁻ ω, H ω ∂P) ≤ ENNReal.ofReal (C * r ^ c)) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, lowerLocalDim (μ ω) x = s ∧ upperLocalDim (μ ω) x = s := by
  let U := fun a : EuclideanSpace ℝ (Fin d) => openCube a 1 one_pos
  have hcover : univ ⊆ ⋃ a, U a := by
    intro x _
    refine mem_iUnion.2 ⟨x - WithLp.toLp 2 (fun _ : Fin d => 1 / 2), ?_⟩
    change dist (WithLp.ofLp x)
      (fun i => (x - WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ) / 2)) i + 1 / 2) < 1 / 2
    rw [show (fun i => (x - WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ) / 2)) i + 1 / 2) =
      WithLp.ofLp x by funext i; simp [PiLp.sub_apply]]
    simp
  obtain ⟨A, hA, hAc⟩ := isLindelof_univ.elim_countable_subcover U
    (fun a => openCube_isOpen a 1 one_pos) hcover
  have := hA.to_subtype
  let δ (j : ℕ) : ℝ := 1 / (j + 1)
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hall (a : A) (j : ℕ) :=
    let hb := (h a (δ j) (hδ j)).choose_spec.choose_spec
    ae_eventually_good_gridCube hd a (hδ j) hb.1 hb.2.1 hb.2.2
  filter_upwards [ae_all_iff.2 fun a : A => ae_all_iff.2 (hall a)] with ω hω
  filter_upwards [ae_all_iff.2 fun a : A => ae_all_iff.2 (hω a)] with x hx
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hAc (mem_univ x))
  let B : ℝ≥0 := ⟨3 * Real.sqrt d, by positivity⟩
  have hB : 0 < B := mul_pos (by norm_num) (Real.sqrt_pos.2 (by exact_mod_cast hd))
  apply localDims_eq_of_triadic_ball_bounds (μ ω) x hB hs
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [hx ⟨a, ha⟩ j hxa] with n hn
  have hbase : (0 : ℝ) < 1 / 3 ^ n := by positivity
  have hbase' : (1 / 3 ^ n : ℝ) ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hlow : ENNReal.ofReal ((1 / 3 ^ n : ℝ) ^ (s + δ j)) ≤
      μ ω (ball x ((B : ℝ) / 3 ^ n)) := by
    change _ ≤ μ ω (ball x (3 * Real.sqrt d / 3 ^ n))
    simpa only [← mul_div_assoc, mul_one] using hn.1
  exact ⟨(ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hbase hbase'
      (add_le_add_right hj.le s))).trans hlow,
    hn.2.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hbase hbase'
      (sub_le_sub_left hj.le s)))⟩

end MatrixChaos
