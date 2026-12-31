module

public import AnomalousScaling.Weighted.Defs.Window
public import AnomalousScaling.Frozen.Defs.latticePt
import AnomalousScaling.Ext.Increment.Geometry
import AnomalousScaling.Block.Defect12.Indicator
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Weighted.Defs.Continuity
import AnomalousScaling.Weighted.Basic.Pullback
import Mathlib.Analysis.MeanInequalities
import Mathlib.Order.Filter.ENNReal

/-!
# The increment observable of a window

AZ, Section 14.4 (`sections/14-increments.tex:189-194`): the average `𝒞'_V(u)` of the order-`p`
normalized increments of a function over the cells of a window. The value at a point is read from
the averages over the shrinking balls of the coordinates of the window, by an upper limit. So `𝒞'_V`
is defined on `L²(W_V)`, depends only on the class of the function, and gives the increments of the
continuous representative when there is one. This file proves the algebraic properties of an
observable (Definition 14.1(c)).
-/

public section

open MeasureTheory Filter Homogenization Homogenization.Book.Ch02
open scoped ENNReal Topology

namespace AnomalousScaling

variable {d : ℕ}

/-- The normalized increment of `f` between two points, read from the averages over balls. -/
@[expose] noncomputable def ballIncrement (r : ℝ) (x x' : Vec d) (f : Vec d → ℝ) : ℝ≥0∞ :=
  limsup (fun ε : ℝ ↦ ENNReal.ofReal
    (|(⨍ y in Metric.ball x' ε, f y) - ⨍ y in Metric.ball x ε, f y| / r)) (𝓝[>] (0 : ℝ))

/-- `𝒞'_V(u)`, the average over the cells of `V` of the powers of the normalized increments. -/
@[expose] noncomputable def incrementObservable (n : ℤ) (ϑ : cube (0 : Vec d) 0) (r : ℝ)
    (e' : Vec d) (p : ℝ) (V : Root.Window d) (u : Vec d → ℝ) : ℝ≥0∞ :=
  (∑ᶠ y : cellIndex d n (V.scale - 2),
    ballIncrement r (latticePt n y + (3 : ℝ) ^ n • ϑ.1)
      (latticePt n y + (3 : ℝ) ^ n • ϑ.1 + r • e')
      (fun z ↦ u (matVecMul (V.rot : Mat d) (z + V.centre))) ^ p) /
    (cellIndex d n (V.scale - 2)).ncard

/-- Where the ball averages converge, the ball increment is the increment of the limits. -/
theorem ballIncrement_eq {r : ℝ} {x x' : Vec d} {f : Vec d → ℝ} {a a' : ℝ}
    (h : Tendsto (fun ε ↦ ⨍ y in Metric.ball x ε, f y) (𝓝[>] 0) (𝓝 a))
    (h' : Tendsto (fun ε ↦ ⨍ y in Metric.ball x' ε, f y) (𝓝[>] 0) (𝓝 a')) :
    ballIncrement r x x' f = ENNReal.ofReal (|a' - a| / r) :=
  ((ENNReal.continuous_ofReal.tendsto _).comp ((h'.sub h).abs.div_const r)).limsup_eq

private theorem ballAverage_congr {U : Set (Vec d)} {x : Vec d} {f g : Vec d → ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hfg : f =ᵐ[volume.restrict U] g) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Metric.ball x ε ⊆ U ∧
      ⨍ y in Metric.ball x ε, f y = ⨍ y in Metric.ball x ε, g y := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε
  have hB := (Metric.ball_subset_ball hε.2.le).trans hsub
  exact ⟨hB, average_congr (ae_restrict_of_ae_restrict_of_subset hB hfg)⟩

private theorem ballAverage_add {x : Vec d} {ε : ℝ} {f g : Vec d → ℝ}
    (hf : IntegrableOn f (Metric.ball x ε)) (hg : IntegrableOn g (Metric.ball x ε)) :
    ⨍ y in Metric.ball x ε, (f y + g y) =
      (⨍ y in Metric.ball x ε, f y) + ⨍ y in Metric.ball x ε, g y := by
  simp only [setAverage_eq, smul_eq_mul]
  rw [integral_add hf hg, mul_add]

private theorem ballAverage_const {x : Vec d} {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    ⨍ _ in Metric.ball x ε, k = k := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball x ε)) :=
    isFiniteMeasure_restrict.2 Metric.isBounded_ball.measure_lt_top.ne
  have : NeZero (volume.restrict (Metric.ball x ε)) :=
    ⟨fun h ↦ (Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hε⟩).ne'
      (Measure.restrict_eq_zero.1 h)⟩
  exact average_const _ k

/-- The ball increment does not see a constant. -/
theorem ballIncrement_congr_add_const {U : Set (Vec d)} (hU : IsOpen U) {x x' : Vec d}
    (hx : x ∈ U) (hx' : x' ∈ U) {f g : Vec d → ℝ} (hg : IntegrableOn g U) (k : ℝ)
    (hfg : f =ᵐ[volume.restrict U] fun y ↦ g y + k) (r : ℝ) :
    ballIncrement r x x' f = ballIncrement r x x' g := by
  refine limsup_congr ?_
  filter_upwards [ballAverage_congr hU hx hfg, ballAverage_congr hU hx' hfg,
    self_mem_nhdsWithin] with ε h h' hε
  have hk (z : Vec d) : IntegrableOn (fun _ ↦ k) (Metric.ball z ε) :=
    integrableOn_const Metric.isBounded_ball.measure_lt_top.ne
  rw [h.2, h'.2, ballAverage_add (hg.mono_set h.1) (hk _),
    ballAverage_add (hg.mono_set h'.1) (hk _), ballAverage_const hε, ballAverage_const hε,
    add_sub_add_right_eq_sub]

/-- Homogeneity of the ball increment. -/
theorem ballIncrement_const_mul (r : ℝ) (x x' : Vec d) (f : Vec d → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ballIncrement r x x' (fun y ↦ c * f y) = ENNReal.ofReal c * ballIncrement r x x' f := by
  unfold ballIncrement
  rw [← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  refine congrArg (limsup · _) (funext fun ε ↦ ?_)
  have h (z : Vec d) : ⨍ y in Metric.ball z ε, c * f y = c * ⨍ y in Metric.ball z ε, f y := by
    simp only [setAverage_eq, smul_eq_mul, integral_const_mul]
    ring
  rw [h, h, ← mul_sub, abs_mul, abs_of_nonneg hc, mul_div_assoc, ENNReal.ofReal_mul hc]

/-- The upper limit at `0+` is subadditive. -/
private theorem limsup_nhdsGT_add_le (F G : ℝ → ℝ≥0∞) :
    limsup (fun ε ↦ F ε + G ε) (𝓝[>] (0 : ℝ)) ≤ limsup F (𝓝[>] 0) + limsup G (𝓝[>] 0) := by
  have hb := nhdsGT_basis (0 : ℝ)
  simp only [hb.limsup_eq_iInf_iSup, iInf_subtype']
  rw [ENNReal.iInf_add_iInf fun i j ↦ ⟨⟨min i.1 j.1, lt_min i.2 j.2⟩, add_le_add
    (biSup_mono fun ε hε ↦ ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩)
    (biSup_mono fun ε hε ↦ ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩)⟩]
  exact iInf_mono fun i ↦ iSup₂_le fun ε hε ↦
    add_le_add (le_iSup₂_of_le ε hε le_rfl) (le_iSup₂_of_le ε hε le_rfl)

/-- The triangle inequality for the ball increment. -/
theorem ballIncrement_add_le {U : Set (Vec d)} (hU : IsOpen U) {x x' : Vec d}
    (hx : x ∈ U) (hx' : x' ∈ U) {f g : Vec d → ℝ} (hf : IntegrableOn f U) (hg : IntegrableOn g U)
    {r : ℝ} (hr : 0 < r) :
    ballIncrement r x x' (fun y ↦ f y + g y) ≤ ballIncrement r x x' f + ballIncrement r x x' g := by
  refine le_trans (limsup_le_limsup ?_) (limsup_nhdsGT_add_le _ _)
  filter_upwards [ballAverage_congr hU hx (ae_eq_refl f), ballAverage_congr hU hx' (ae_eq_refl f),
    self_mem_nhdsWithin] with ε h h' hε
  rw [ballAverage_add (hf.mono_set h.1) (hg.mono_set h.1),
    ballAverage_add (hf.mono_set h'.1) (hg.mono_set h'.1), add_sub_add_comm,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (abs_add_le _ _) hr.le)

/-- The cubes centred at the origin are nested. -/
theorem cube_zero_sub_one_subset (l : ℤ) : cube (0 : Vec d) (l - 1) ⊆ cube 0 l := by
  refine inc_cube_subset ?_ le_rfl
  rw [Block.blk_cube_eq_ball]
  exact Metric.mem_ball_self (by positivity)

section Window

variable {n : ℤ} {ϑ : cube (0 : Vec d) 0} {r : ℝ} {e' : Vec d} {p : ℝ} {V : Root.Window d}

/-- The two points of a cell lie in the cube of the window, in its coordinates. -/
theorem increment_points_mem (hV : n + 2 ≤ V.scale)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : vecNorm e' = 1)
    (y : cellIndex d n (V.scale - 2)) :
    latticePt n y + (3 : ℝ) ^ n • ϑ.1 ∈ cube (0 : Vec d) (V.scale - 1) ∧
      latticePt n y + (3 : ℝ) ^ n • ϑ.1 + r • e' ∈ cube (0 : Vec d) (V.scale - 1) := by
  have h := inc_endpoints_subcubes hV (z := 0) (z' := y.1)
    (by simpa only [sub_zero] using y.2) ϑ hr he'
  rw [TwoLevel.latticePt_zero] at h
  exact ⟨h.2.1, h.2.2.1⟩

private theorem window_motion (V : Root.Window d) :
    MeasurePreserving (fun z ↦ matVecMul (V.rot : Mat d) (z + V.centre))
      (volume.restrict (cube (0 : Vec d) V.scale)) (volume.restrict V.carrier) :=
  measurePreserving_cubeMotion V.rot.2 V.centre
    ((Weighted.carrier_baseWindow V.scale).symm.trans (Weighted.carrier_baseWindow_eq_preimage V))

private theorem window_integrable {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict V.carrier)) :
    IntegrableOn (fun z ↦ u (matVecMul (V.rot : Mat d) (z + V.centre)))
      (cube (0 : Vec d) V.scale) := by
  have : IsFiniteMeasure (volume.restrict V.carrier) :=
    isFiniteMeasure_restrict.2 (Weighted.isDomain_window V).2.1.measure_lt_top.ne
  exact (window_motion V).integrable_comp_of_integrable (hu.integrable one_le_two)

private theorem mem_base (hV : n + 2 ≤ V.scale)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : vecNorm e' = 1)
    (y : cellIndex d n (V.scale - 2)) :
    latticePt n y + (3 : ℝ) ^ n • ϑ.1 ∈ cube (0 : Vec d) V.scale ∧
      latticePt n y + (3 : ℝ) ^ n • ϑ.1 + r • e' ∈ cube (0 : Vec d) V.scale := by
  have h := increment_points_mem (ϑ := ϑ) hV hr he' y
  exact ⟨cube_zero_sub_one_subset _ h.1, cube_zero_sub_one_subset _ h.2⟩

/-- The increment observable vanishes on the constants and depends only on the class. -/
theorem incrementObservable_congr_add_const (hV : n + 2 ≤ V.scale)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : vecNorm e' = 1)
    {u v : Vec d → ℝ} (hv : MemLp v 2 (volume.restrict V.carrier)) (k : ℝ)
    (h : u =ᵐ[volume.restrict V.carrier] fun x ↦ v x + k) :
    incrementObservable n ϑ r e' p V u = incrementObservable n ϑ r e' p V v := by
  refine congrArg (· / _) (finsum_congr fun y ↦ ?_)
  have hy := mem_base (ϑ := ϑ) hV hr he' y
  rw [ballIncrement_congr_add_const (cube_isDomain (0 : Vec d) V.scale).1 hy.1 hy.2
    (window_integrable hv) k ((window_motion V).quasiMeasurePreserving.ae h)]

/-- Homogeneity of the increment observable. -/
theorem incrementObservable_const_mul (hp : 0 ≤ p) (u : Vec d → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    incrementObservable n ϑ r e' p V (fun x ↦ c * u x) =
      ENNReal.ofReal c ^ p * incrementObservable n ϑ r e' p V u := by
  have : Finite (cellIndex d n (V.scale - 2)) := (finite_cellIndex d n _).to_subtype
  have := Fintype.ofFinite (cellIndex d n (V.scale - 2))
  simp only [incrementObservable, finsum_eq_sum_of_fintype, ← mul_div_assoc, Finset.mul_sum]
  refine congrArg (· / _) (Finset.sum_congr rfl fun y _ ↦ ?_)
  rw [ballIncrement_const_mul _ _ _ _ hc, ENNReal.mul_rpow_of_nonneg _ _ hp]

/-- The `1/p`-th power of the increment observable obeys the triangle inequality. -/
theorem incrementObservable_add_le (hV : n + 2 ≤ V.scale)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : vecNorm e' = 1) (hp : 1 ≤ p)
    {u v : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict V.carrier))
    (hv : MemLp v 2 (volume.restrict V.carrier)) :
    incrementObservable n ϑ r e' p V (fun x ↦ u x + v x) ^ (1 / p) ≤
      incrementObservable n ϑ r e' p V u ^ (1 / p) +
        incrementObservable n ϑ r e' p V v ^ (1 / p) := by
  have : Finite (cellIndex d n (V.scale - 2)) := (finite_cellIndex d n _).to_subtype
  have := Fintype.ofFinite (cellIndex d n (V.scale - 2))
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hpi : 0 ≤ 1 / p := div_nonneg zero_le_one hp0
  simp only [incrementObservable, finsum_eq_sum_of_fintype, ENNReal.div_rpow_of_nonneg _ _ hpi,
    ← ENNReal.add_div]
  refine ENNReal.div_le_div_right (le_trans (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun y _ ↦
    ENNReal.rpow_le_rpow ?_ hp0) hpi) (ENNReal.Lp_add_le _ _ _ hp)) _
  have hy := mem_base (ϑ := ϑ) hV hr he' y
  exact ballIncrement_add_le (cube_isDomain (0 : Vec d) V.scale).1 hy.1 hy.2
    (window_integrable hu) (window_integrable hv) ((zpow_pos three_pos _).trans hr.1)

/-- The pullback identity: the observable reads the function in the coordinates of the window. -/
theorem incrementObservable_pullback (u : Vec d → ℝ) :
    incrementObservable n ϑ r e' p V u =
      incrementObservable n ϑ r e' p (Weighted.baseWindow d V.scale)
        (fun z ↦ u (matVecMul (V.rot : Mat d) (z + V.centre))) := by
  have h (z : Vec d) : matVecMul (1 : Mat d) (z + 0) = z := by
    rw [add_zero]
    exact Matrix.one_mulVec z
  change _ = (∑ᶠ y : cellIndex d n (V.scale - 2), ballIncrement r _ _
    (fun z ↦ u (matVecMul (V.rot : Mat d) (matVecMul (1 : Mat d) (z + 0) + V.centre))) ^ p) / _
  simp only [h]
  rfl

end Window

private theorem mem_subcubeIndex_child {n l : ℤ} {h N : ℕ} (hN : n + N = l - h - 2)
    (z : Fin d → ℤ) : z ∈ cellIndex d 0 h ↔
      (fun i ↦ 3 ^ N * z i) ∈ subcubeIndex d n (l - h - 2) (l - 2) := by
  have hd : (l - h - 2 - n).toNat = N := by omega
  have e : (3 : ℝ) ^ (l - 2) = 3 ^ n * 3 ^ N * 3 ^ (h : ℤ) := by
    rw [← zpow_natCast (3 : ℝ) N, ← zpow_add₀ three_ne_zero, ← zpow_add₀ three_ne_zero]
    congr 1
    omega
  have hpos : (0 : ℝ) < 3 ^ n * 3 ^ N := by positivity
  simp only [subcubeIndex, cellIndex, Set.mem_ofPred_eq, hd, dvd_mul_right, implies_true,
    true_and, mem_openCubeSet_originCube_iff, Pi.smul_apply, smul_eq_mul, zpow_zero, one_mul, e]
  refine forall_congr' fun i ↦ ?_
  push_cast
  rw [← mul_lt_mul_iff_right₀ hpos (b := -(1 / 2) * (3 : ℝ) ^ (h : ℤ)),
    ← mul_lt_mul_iff_right₀ hpos (c := 1 / 2 * (3 : ℝ) ^ (h : ℤ))]
  refine and_congr ?_ ?_ <;>
    exact iff_of_eq (by congr 1 <;> ring)

/-- The children of a window and their cells enumerate the cells of the window. -/
private noncomputable def childCellEquiv {n l : ℤ} {h N : ℕ} (hN : n + N = l - h - 2) :
    cellIndex d 0 h × cellIndex d n (l - h - 2) ≃ cellIndex d n (l - 2) :=
  (Equiv.prodCongr (Equiv.ofBijective
    (fun z ↦ (⟨fun i ↦ 3 ^ N * z.1 i, (mem_subcubeIndex_child hN z.1).1 z.2⟩ :
      subcubeIndex d n (l - h - 2) (l - 2)))
    ⟨fun z z' hz ↦ Subtype.ext (funext fun i ↦ mul_left_cancel₀
        (pow_ne_zero N (three_ne_zero' ℤ)) (congrFun (congrArg Subtype.val hz) i)),
      fun w ↦ by
        have hd : (l - h - 2 - n).toNat = N := by omega
        choose z hz using fun i ↦ hd ▸ w.2.1 i
        have hw : (fun i ↦ 3 ^ N * z i) = w.1 := funext fun i ↦ (hz i).symm
        exact ⟨⟨z, (mem_subcubeIndex_child hN z).2 (hw ▸ w.2)⟩, Subtype.ext hw⟩⟩)
    (Equiv.refl _)).trans (Proof.blockCellEquiv (by omega) (by omega))

private theorem childCellEquiv_apply_val {n l : ℤ} {h N : ℕ} (hN : n + N = l - h - 2)
    (q : cellIndex d 0 h × cellIndex d n (l - h - 2)) :
    (childCellEquiv hN q).1 = fun i ↦ 3 ^ N * q.1.1 i + q.2.1 i := by
  rw [childCellEquiv, Equiv.trans_apply, Proof.blockCellEquiv_apply_val]
  rfl

/-- The tiling: the observable of a window is the average of those of its children. -/
theorem incrementObservable_eq_average_children {n : ℤ} (ϑ : cube (0 : Vec d) 0) (r : ℝ)
    (e' : Vec d) (p : ℝ) {h : ℕ} {w : Root.Window d} (hw : n + 2 ≤ w.scale - h)
    (u : Vec d → ℝ) :
    incrementObservable n ϑ r e' p w u =
      (∑ᶠ z ∈ cellIndex d 0 h,
        incrementObservable n ϑ r e' p (Weighted.childWindow h w z) u) /
        (cellIndex d 0 h).ncard := by
  classical
  obtain ⟨N, hN⟩ := Int.le.dest (show n ≤ w.scale - h - 2 by omega)
  let : Fintype (cellIndex d n (w.scale - 2)) := (finite_cellIndex d n _).fintype
  let : Fintype (cellIndex d n (w.scale - h - 2)) := (finite_cellIndex d n _).fintype
  let : Fintype (cellIndex d 0 h) := (finite_cellIndex d 0 _).fintype
  let F (R : Mat d) (c x : Vec d) : ℝ≥0∞ := ballIncrement r (x + (3 : ℝ) ^ n • ϑ.1)
    (x + (3 : ℝ) ^ n • ϑ.1 + r • e') (fun z ↦ u (matVecMul R (z + c))) ^ p
  have hshift (R : Mat d) (c a x : Vec d) : F R (c + a) x = F R c (a + x) := by
    have hav (t : Vec d) (ε : ℝ) : ⨍ y in Metric.ball t ε, u (matVecMul R (y + (c + a))) =
        ⨍ y in Metric.ball (a + t) ε, u (matVecMul R (y + c)) := by
      have hm : MeasurePreserving (fun y : Vec d ↦ a + y) := measurePreserving_add_left volume a
      have hpre : (fun y ↦ a + y) ⁻¹' Metric.ball (a + t) ε = Metric.ball t ε := by
        ext y
        simp only [Set.mem_preimage, Metric.mem_ball, dist_add_left]
      have h1 := hm.setIntegral_preimage_emb (measurableEmbedding_addLeft a)
        (fun y ↦ u (matVecMul R (y + c))) (Metric.ball (a + t) ε)
      have h2 : volume.real (Metric.ball t ε) = volume.real (Metric.ball (a + t) ε) := by
        rw [← hpre, measureReal_def, measureReal_def,
          hm.measure_preimage_emb (measurableEmbedding_addLeft a)]
      rw [setAverage_eq, setAverage_eq, ← h1, hpre, h2]
      refine congrArg (_ • ·) (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
      exact congrArg (fun v ↦ u (matVecMul R v)) (by abel)
    have e1 : a + x + (3 : ℝ) ^ n • ϑ.1 = a + (x + (3 : ℝ) ^ n • ϑ.1) := add_assoc _ _ _
    have e2 : a + (x + (3 : ℝ) ^ n • ϑ.1) + r • e' = a + (x + (3 : ℝ) ^ n • ϑ.1 + r • e') :=
      add_assoc _ _ _
    simp only [F, ballIncrement, hav, e1, e2]
  have hcell (z : cellIndex d 0 h) : incrementObservable n ϑ r e' p (Weighted.childWindow h w z) u =
      (∑ k : cellIndex d n (w.scale - h - 2),
        F w.rot w.centre (latticePt n (childCellEquiv hN (z, k)).1)) /
        (cellIndex d n (w.scale - h - 2)).ncard := by
    change (∑ᶠ k : cellIndex d n (w.scale - h - 2), F w.rot (w.centre +
      (3 : ℝ) ^ (w.scale - h - 2) • fun i ↦ (z.1 i : ℝ)) (latticePt n k)) / _ = _
    rw [finsum_eq_sum_of_fintype]
    refine congrArg (· / _) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [hshift, childCellEquiv_apply_val]
    congr 1
    funext i
    simp only [latticePt, ← hN, zpow_add₀ (three_ne_zero' ℝ), zpow_natCast, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hcard : (cellIndex d n (w.scale - 2)).ncard =
      (cellIndex d n (w.scale - h - 2)).ncard * (cellIndex d 0 h).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      ← Nat.card_congr (childCellEquiv hN), Nat.card_prod, mul_comm]
  rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  simp only [hcell]
  change (∑ᶠ y : cellIndex d n (w.scale - 2), F w.rot w.centre (latticePt n y)) / _ = _
  rw [finsum_eq_sum_of_fintype, hcard, ← (childCellEquiv hN).sum_comp, Fintype.sum_prod_type,
    Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)),
    mul_comm (_⁻¹ : ℝ≥0∞), mul_assoc, Finset.mul_sum]
  simp only [ENNReal.div_eq_inv_mul]

end AnomalousScaling
