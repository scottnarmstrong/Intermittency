module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeFaceGrad
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Genealogy.Descent.Average
import LagrangianIntermittency.Floor.Range.Cell
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Marginal
import ScalarMultifractal.Forced.Increments.Trace
import ScalarMultifractal.Increments.Upper
import ScalarMultifractal.Thin.Trees.Local

/-!
# Mean gradients over the cells of any grid, from the increments

`sections/14-forced.tex:163`. If the `p`th moments of the increments `u(x + r e_a) - u(x)` over a
cube are at most `r^{p-a-o(1)}` and `a + 1 < p`, then the averages of `|(∇u)_Q|^p` over the cells
`Q` of scale `-N` of the cube are at most `3^{(a+o(1))N}`. The grid is that of the cube: its centre
need not lie on the triadic lattice.
-/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open AnomalousScaling IntermittentField
open scoped ENNReal Pointwise

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The scales `3^{-N}` decrease to zero. -/
theorem tendsto_three_zpow_neg : Tendsto (fun N : ℤ ↦ (3 : ℝ) ^ (-N)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun N ↦ zpow_pos (by norm_num) _⟩
  have h := (tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp
    (tendsto_neg_atTop_atBot.comp (tendsto_intCast_atTop_atTop (R := ℝ)))
  refine h.congr fun N ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, ← Real.rpow_intCast, Int.cast_neg]

/-- Fubini's theorem over a cube, for one coordinate. -/
private theorem setLIntegral_cube_update (c : Vec d) (n : ℤ) (a : Fin d) {F : Vec d → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x in cube c n, ∫⁻ s in Set.Ioo (c a - (3 : ℝ) ^ n / 2) (c a + (3 : ℝ) ^ n / 2), F
      (Function.update x a s) =
      ENNReal.ofReal ((3 : ℝ) ^ n) * ∫⁻ x in cube c n, F x := by
  let μ (i : Fin d) : Measure ℝ :=
    volume.restrict (Set.Ioo (c i - (3 : ℝ) ^ n / 2) (c i + (3 : ℝ) ^ n / 2))
  have hμ : volume.restrict (cube c n) = Measure.pi μ := by
    rw [TwoLevel.chain_cube_eq_pi, volume_pi, Measure.restrict_pi_pi]
  have hm : μ a Set.univ = ENNReal.ofReal ((3 : ℝ) ^ n) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    congr 1
    ring
  have hG : Measurable fun x ↦ ∫⁻ s, F (Function.update x a s) ∂μ a := by
    simp_rw [← lmarginal_singleton]
    exact hF.lmarginal μ
  rw [hμ, ← lintegral_const_mul _ hF]
  refine lintegral_eq_of_lmarginal_eq {a} hG (hF.const_mul _) ?_
  simp_rw [lmarginal_singleton (μ := μ)]
  funext x
  simp only [Function.update_idem, lintegral_const, hm]
  have hFx : Measurable fun s ↦ F (Function.update x a s) := hF.comp (measurable_update x)
  rw [lintegral_const_mul _ hFx, mul_comm]

/-- The mean gradient over one cube and the increments in it. -/
private theorem volume_mul_faceGrad_le {p : ℝ} (hp : 1 < p) {θ : ℝ≥0∞} (h0 : θ ≠ 0) (h1 : θ < 1)
    {u : Vec d → ℝ}
    (hu : Continuous u) (c : Vec d) (n : ℤ) (a : Fin d) :
    volume (cube c n) * ‖(3 : ℝ) ^ n * cubeFaceGrad c n u a‖ₑ ^ p ≤ 2 ^ p * (1 - θ)⁻¹ ^ (p - 1) *
      ∑' i : ℕ, θ ^ i * (θ ^ i)⁻¹ ^ p * (2 ^ (i + 1) *
        ∫⁻ x in cube c n, ‖u (x + ((3 : ℝ) ^ n / 2 ^ (i + 1)) • Pi.single a 1) - u x‖ₑ ^ p) := by
  have hL : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) _
  set L : ℝ := (3 : ℝ) ^ n with hLd
  set lo : ℝ := c a - L / 2 with hlo
  have hhi : c a + L / 2 = lo + L := by rw [hlo]; ring
  set K : ℝ≥0∞ := 2 ^ p * (1 - θ)⁻¹ ^ (p - 1)
  let f (x : Vec d) : ℝ := u (Function.update x a (lo + L)) - u (Function.update x a lo)
  have hi (s : ℝ) : IntegrableOn (fun x ↦ u (Function.update x a s)) (cube c n) volume :=
    integrableOn_cube (hu.comp (by fun_prop))
  have hG : L * cubeFaceGrad c n u a = volumeAverage (cube c n) f := by
    simp only [cubeFaceGrad, cubeFaceAvg, volumeAverage, f, ← hLd, hhi, ← hlo]
    rw [mul_inv_cancel_left₀ hL.ne', integral_sub (hi _) (hi _), mul_sub]
  have hV0 := (volume_cube_pos c n).ne'
  have hVt := (volume_cube_lt_top c n).ne
  have hJ : volume (cube c n) * ‖L * cubeFaceGrad c n u a‖ₑ ^ p ≤ ∫⁻ x in cube c n, ‖f x‖ₑ ^ p := by
    have hb : ‖L * cubeFaceGrad c n u a‖ₑ ≤ ⨍⁻ x, ‖f x‖ₑ ∂volume.restrict (cube c n) := by
      rw [hG, volumeAverage, enorm_mul, setLAverage_eq, ENNReal.div_eq_inv_mul, enorm_inv (by
        exact (ENNReal.toReal_pos hV0 hVt).ne'), Real.enorm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hVt]
      exact mul_le_mul' le_rfl (enorm_integral_le_lintegral_enorm _)
    refine (mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow hb (by linarith)).trans
      (laverage_rpow_le (volume.restrict (cube c n)) _ hp.le))).trans_eq ?_
    rw [setLAverage_eq, ENNReal.mul_div_cancel hV0 hVt]
  let F (i : ℕ) (x : Vec d) : ℝ≥0∞ := ‖u (x + (L / 2 ^ (i + 1)) • Pi.single a 1) - u x‖ₑ ^ p
  have hF (i : ℕ) : Measurable (F i) := by
    have : Continuous fun x ↦ u (x + (L / 2 ^ (i + 1)) • Pi.single a 1) - u x := by fun_prop
    exact this.measurable.enorm.pow_const p
  have hFs (i : ℕ) (x : Vec d) (s : ℝ) :
      ‖u (Function.update x a (s + L / 2 ^ (i + 1))) - u (Function.update x a s)‖ₑ ^ p =
        F i (Function.update x a s) := by
    simp only [F]
    congr 4
    ext b
    by_cases hb : b = a
    · subst hb; simp
    · simp [hb]
  have hm (i : ℕ) : Measurable fun x ↦ ∫⁻ s in Set.Ioo lo (lo + L), F i
    (Function.update x a s) := by
    refine Measurable.lintegral_prod_right' (f := fun z : Vec d × ℝ ↦
      F i (Function.update z.1 a z.2)) ((hF i).comp ?_)
    exact (show Continuous fun z : Vec d × ℝ ↦ Function.update z.1 a z.2 by fun_prop).measurable
  refine hJ.trans ((lintegral_mono fun x ↦ enorm_sub_rpow_le_tsum hp h0 h1
    (φ := fun s ↦ u (Function.update x a s)) (hu.comp (by fun_prop)) lo hL).trans_eq ?_)
  simp only [hFs]
  rw [lintegral_const_mul _ (Measurable.tsum fun i ↦ ((hm i).const_mul _).const_mul _),
    lintegral_tsum fun i ↦ (((hm i).const_mul _).const_mul _).aemeasurable]
  congr 1
  refine tsum_congr fun i ↦ ?_
  rw [lintegral_const_mul _ ((hm i).const_mul _), lintegral_const_mul _ (hm i), ← hhi,
    setLIntegral_cube_update c n a (hF i), ← mul_assoc (ENNReal.ofReal _),
      ← ENNReal.ofReal_mul (by positivity)]
  congr 3
  rw [← hLd, inv_div, div_mul_cancel₀ _ hL.ne', ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]

/-- The sum over the cells of a cube. -/
private theorem sum_volume_mul_faceGrad_le {p : ℝ} (hp : 1 < p) {θ : ℝ≥0∞} (h0 : θ ≠ 0) (h1 : θ < 1)
    {u : Vec d → ℝ}
    (hu : Continuous u) {n m : ℤ} (hn : n ≤ m) (a : Fin d) :
    ∑ y ∈ (finite_cellIndex d n m).toFinset, volume (cube (latticePt n y) n) *
        ‖(3 : ℝ) ^ n * cubeFaceGrad (latticePt n y) n u a‖ₑ ^ p ≤ 2 ^ p * (1 - θ)⁻¹ ^ (p - 1) *
      ∑' i : ℕ, θ ^ i * (θ ^ i)⁻¹ ^ p * (2 ^ (i + 1) *
        ∫⁻ x in cube 0 m, ‖u (x + ((3 : ℝ) ^ n / 2 ^ (i + 1)) • Pi.single a 1) - u x‖ₑ ^ p) := by
  obtain ⟨hdis, hsub, -⟩ := cube_cellPartition hn (0 : Vec d)
  refine (Finset.sum_le_sum fun y _ ↦ volume_mul_faceGrad_le hp h0 h1 hu _ n a).trans ?_
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
  refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun i ↦ ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
  rw [← lintegral_biUnion_finset _ fun y _ ↦ measurableSet_cube _ _]
  · refine lintegral_mono_set (Set.iUnion₂_subset fun y hy ↦ ?_)
    simpa only [zero_add, latticePt] using hsub y ((Set.Finite.mem_toFinset _).1 hy)
  · simpa only [zero_add, latticePt, Set.Finite.coe_toFinset] using hdis

/-- The weights of the trace estimate for `θ = 2^{-(q-1)/p}` against moments of the increments of
order `r^q`. -/
private theorem weight_mul_le {p q : ℝ} (hp : 0 < p) {L : ℝ} (hL : 0 < L) (hq : 1 < q) (i : ℕ) :
    ((2 : ℝ≥0∞) ^ (-((q - 1) / p))) ^ i * (((2 : ℝ≥0∞) ^ (-((q - 1) / p))) ^ i)⁻¹ ^ p *
        (2 ^ (i + 1) * ENNReal.ofReal ((L / 2 ^ (i + 1)) ^ q)) ≤
      ((2 : ℝ≥0∞) ^ (-((q - 1) / p))) ^ i * ENNReal.ofReal (L ^ q) := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have e1 : (((2 : ℝ≥0∞) ^ (-((q - 1) / p))) ^ i)⁻¹ ^ p = 2 ^ ((q - 1) * i) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_neg, ← ENNReal.rpow_mul]
    congr 1
    field_simp
  have e2 : ENNReal.ofReal ((L / 2 ^ (i + 1)) ^ q) = 2 ^ (-(q * (i + 1))) *
    ENNReal.ofReal (L ^ q) := by
    rw [div_eq_mul_inv, Real.mul_rpow hL.le (by positivity), mul_comm,
      ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_neg,
      ← ENNReal.rpow_mul]
    congr 1
    push_cast
    ring
  have e3 : (2 : ℝ≥0∞) ^ (i + 1) = 2 ^ ((i : ℝ) + 1) := by
    rw [← ENNReal.rpow_natCast]; push_cast; rfl
  rw [e1, e2, e3, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.rpow_add _ _ h2 h2t, ← ENNReal.rpow_add _ _ h2 h2t]
  refine mul_le_of_le_one_left' ?_
  rw [← ENNReal.rpow_zero (x := 2)]
  exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- The averages of one component of the mean gradients over the cells of scale `n`, if the
increments over the distances `2^{-i-1} 3^n` have moments of order `r^q`, `q > 1`. -/
private theorem cellAvg_component_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (m : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Vec d → ℝ}, Continuous u → ∀ {n : ℤ}, n ≤ m → ∀ a : Fin d,
      (∀ r : ℝ, 0 < r → r ≤ (3 : ℝ) ^ n →
        ∫ x in cube 0 m, |u (x + r • Pi.single a 1) - u x| ^ p ≤ r ^ q) →
      cellAvg (cellIndex d n m) (fun y ↦ |cubeFaceGrad (latticePt n y) n u a| ^ p) ≤
        C * ((3 : ℝ) ^ n) ^ (q - p) := by
  have hp0 : 0 < p := by linarith
  set θ : ℝ≥0∞ := 2 ^ (-((q - 1) / p)) with hθ
  have h0 : θ ≠ 0 := (ENNReal.rpow_pos (by norm_num) ENNReal.ofNat_ne_top).ne'
  have h1 : θ < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    have : 0 < (q - 1) / p := div_pos (by linarith) hp0
    linarith)
  have hθ1 : (1 - θ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt h1).ne'
  set V := volume (cube (0 : Vec d) m) with hV
  have hV0 : V ≠ 0 := (volume_cube_pos _ _).ne'
  have hVt : V ≠ ⊤ := (volume_cube_lt_top _ _).ne
  set K : ℝ≥0∞ := V⁻¹ * (2 ^ p * (1 - θ)⁻¹ ^ (p - 1) * (1 - θ)⁻¹) with hK
  have hKt : K ≠ ⊤ := by
    have h3 : (1 - θ)⁻¹ ^ (p - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hθ1
    have h4 : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofNat_ne_top
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hV0)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top h4 h3) hθ1)
  refine ⟨K.toReal, ENNReal.toReal_nonneg, fun {u} hu {n} hn a hinc ↦ ?_⟩
  set L : ℝ := (3 : ℝ) ^ n with hLd
  have hL : 0 < L := zpow_pos (by norm_num) _
  have hpow (z : ℝ) : ‖z‖ₑ ^ p = ENNReal.ofReal (|z| ^ p) := by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have hI (i : ℕ) : ∫⁻ x in cube 0 m, ‖u (x + (L / 2 ^ (i + 1)) • Pi.single a 1) - u x‖ₑ ^ p ≤
      ENNReal.ofReal ((L / 2 ^ (i + 1)) ^ q) := by
    simp only [hpow]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · exact ENNReal.ofReal_le_ofReal
        (hinc _ (by positivity) (div_le_self hL.le (one_le_pow₀ one_le_two)))
    · exact integrableOn_cube
        ((show Continuous fun x ↦ |u (x + (L / 2 ^ (i + 1)) • Pi.single a 1) - u x| by
        fun_prop).rpow_const fun _ ↦ Or.inr hp0.le)
    · exact .of_forall fun _ ↦ by positivity
  have hS := (sum_volume_mul_faceGrad_le hp h0 h1 hu hn a).trans (mul_le_mul' le_rfl
    ((ENNReal.tsum_le_tsum fun i ↦ (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hI i))).trans
      (weight_mul_le hp0 hL hq i)).trans_eq (by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric])))
  simp only [hpow] at hS
  rw [Increments.sum_volume_mul_ofReal hn (fun y ↦ by positivity), ← mul_assoc] at hS
  set A := cellAvg (cellIndex d n m) (fun y ↦ |L * cubeFaceGrad (latticePt n y) n u a| ^ p) with hA
  have hA' : ENNReal.ofReal A ≤ K * ENNReal.ofReal (L ^ q) := by
    rw [hK, mul_assoc]
    exact (ENNReal.mul_le_iff_le_inv hV0 hVt).1 hS
  have hA2 : A ≤ K.toReal * L ^ q := by
    rw [← ENNReal.ofReal_toReal hKt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hA'
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hA'
  have hA3 : A = L ^ p * cellAvg (cellIndex d n m)
    (fun y ↦ |cubeFaceGrad (latticePt n y) n u a| ^ p) := by
    rw [← gndesc_cellAvg_const_mul (finite_cellIndex d n m)]
    simp only [hA, abs_mul, abs_of_pos hL, Real.mul_rpow hL.le (abs_nonneg _)]
  rw [hA3, mul_comm] at hA2
  rw [Real.rpow_sub hL, ← mul_div_assoc]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hL p)).2 hA2

/-- **Mean gradients from increments**, for the grid of a cube with any centre: if the increments
along the axes have moments of order `r^{p-a-o(1)}` over `x₀ + □_m` and `a + 1 < p`, then the
averages of `|(∇u)_Q|^p` over the cells of scale `-N` of `x₀ + □_m` are at most `3^{(a+o(1))N}`. -/
theorem eventually_cellAvg_faceGrad_le {p a : ℝ} (hp : 2 ≤ p) (hap : a + 1 < p) {u : Vec d → ℝ}
    (hu : Continuous u)
    (x₀ : Vec d) (m : ℤ)
    (hinc : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i : Fin d,
      ∫ x in cube x₀ m, |u (x + r • Pi.single i 1) - u x| ^ p ≤ r ^ (p - a - ε)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop, cellAvg (cellIndex d (-N) m)
      (fun y ↦ vecNorm (cubeFaceGrad (x₀ + latticePt (-N) y) (-N) u) ^ p) ≤
        (3 : ℝ) ^ ((N : ℝ) * (a + ε)) := by
  intro ε hε
  let η := min (ε / 2) ((p - a - 1) / 2)
  have hη : 0 < η := lt_min (by positivity) (by linarith)
  have hη1 : η ≤ ε / 2 := min_le_left _ _
  have hη2 : η ≤ (p - a - 1) / 2 := min_le_right _ _
  obtain ⟨C, hC, H⟩ := cellAvg_component_le (d := d) (p := p) (q := p - a - η) (by linarith)
    (by linarith) m
  let u' : Vec d → ℝ := fun x ↦ u (x₀ + x)
  have hu' : Continuous u' := by fun_prop
  obtain ⟨R, hR, hR'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hinc η hη)
  have hR0 : (0 : ℝ) < R := hR
  have ht : Tendsto (fun N : ℤ ↦ (3 : ℝ) ^ (-N)) atTop (𝓝[>] 0) := tendsto_three_zpow_neg
  filter_upwards [eventually_ge_atTop (-m), ht.eventually (Ioo_mem_nhdsGT hR0),
    ht.eventually (Thin.Trees.eventually_const_mul_rpow_le ((d : ℝ) ^ (p / 2 - 1) * (d * C))
      (show -(a + ε) < -(a + η) by linarith))] with N hN hNR hNc
  have hL : (0 : ℝ) < (3 : ℝ) ^ (-N) := zpow_pos (by norm_num) _
  have hcomp (i : Fin d) : cellAvg (cellIndex d (-N) m)
    (fun y ↦ |cubeFaceGrad (latticePt (-N) y) (-N) u' i| ^ p) ≤
      C * ((3 : ℝ) ^ (-N)) ^ (-(a + η)) := by
    have h := H hu' (n := -N) (by omega) i fun r hr hr' ↦ by
      refine le_trans (le_of_eq ?_) (hR' ⟨hr, hr'.trans_lt hNR.2⟩ i)
      have e : cube x₀ m = x₀ +ᵥ cube (0 : Vec d) m := by rw [cube, cube, vadd_vadd, add_zero]
      rw [e, ← Set.image_vadd]
      simp only [vadd_eq_add]
      rw [(measurePreserving_add_left volume x₀).setIntegral_image_emb
        (measurableEmbedding_addLeft x₀)]
      simp only [u', add_assoc]
    rwa [show p - a - η - p = -(a + η) by ring] at h
  have hS := finite_cellIndex d (-N) m
  calc cellAvg (cellIndex d (-N) m)
         (fun y ↦ vecNorm (cubeFaceGrad (x₀ + latticePt (-N) y) (-N) u) ^ p)
      ≤ cellAvg (cellIndex d (-N) m) (fun y ↦ (d : ℝ) ^ (p / 2 - 1) *
          ∑ i : Fin d, |cubeFaceGrad (latticePt (-N) y) (-N) u' i| ^ p) := by
        refine gndesc_cellAvg_mono hS fun y ↦ ?_
        rw [← cubeFaceGrad_translate]
        refine (LagrangianIntermittency.lirange_vecNorm_rpow_le _ hp).trans_eq ?_
        simp only [vecDot, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, u']
    _ = (d : ℝ) ^ (p / 2 - 1) * ∑ i : Fin d, cellAvg (cellIndex d (-N) m)
          (fun y ↦ |cubeFaceGrad (latticePt (-N) y) (-N) u' i| ^ p) := by
        rw [gndesc_cellAvg_const_mul hS, gndesc_cellAvg_sum hS]
    _ ≤ (d : ℝ) ^ (p / 2 - 1) * ∑ _ : Fin d, C * ((3 : ℝ) ^ (-N)) ^ (-(a + η)) := by
        gcongr with i
        exact hcomp i
    _ = (d : ℝ) ^ (p / 2 - 1) * (d * C) * ((3 : ℝ) ^ (-N)) ^ (-(a + η)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ ((3 : ℝ) ^ (-N)) ^ (-(a + ε)) := hNc
    _ = _ := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        push_cast
        ring

end ScalarMultifractal.Forced
