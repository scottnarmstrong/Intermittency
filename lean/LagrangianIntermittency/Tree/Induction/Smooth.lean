module

public import LagrangianIntermittency.Tree.Induction.CellMean
public import LagrangianIntermittency.Tree.Reduction.Defs
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Weighted.Defs.Window
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Inviscid.Cells.Diff
import LagrangianIntermittency.Decay.Low.Gaussian
import LagrangianIntermittency.Tree.Reduction.Measurable

/-! # Lemma 16.2, Step 4: translations of cubes, box averages and Gaussian averages

`sections/13-tree.tex:63-69`. The volume of the part of a cube of side `3^l` which a translation by
`u` removes is at most a fraction `d |u| 3^{-l}` of it. This gives the `L¹` modulus of translation
of `[f]_l`, the Lipschitz constant of a box average (which replaces the mollification
`ḡ = [g]_{s−K} * ζ_ρ` of the paper), and the oscillation of a Gaussian average `𝖦h`: the paper uses
`‖∇p‖_{L¹} ≤ C 3^{-s}`; here the translate `h(· + u) − h` is split into its means over the cells of
an intermediate scale `3^l`, which are small, and a part with mean zero on these cells, to which the
bound `e.tree.mean` applies. -/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Tree

noncomputable section

variable {d : ℕ}

private theorem lltree3_volume_real_cube (c : Vec d) (l : ℤ) :
    volume.real (cube c l) = ((3 : ℝ) ^ l) ^ d :=
  TwoLevel.chain_volume_cube c l

/-- A translation by `u` removes from a cube of side `3^l` at most the fraction `d |u| 3^{-l}` of
its volume. -/
theorem lltree3_volume_sdiff_le (c u : Vec d) (l : ℤ) :
    volume.real (cube c l \ cube (c + u) l) ≤ d * ‖u‖ / (3 : ℝ) ^ l * ((3 : ℝ) ^ l) ^ d := by
  have h3 : (0 : ℝ) < 3 ^ l := zpow_pos (by norm_num) _
  rcases le_or_gt ((3 : ℝ) ^ l) ‖u‖ with h | h
  · have hd : 1 ≤ (d : ℝ) := by
      rcases Nat.eq_zero_or_pos d with rfl | h0
      · rw [Subsingleton.elim u 0, norm_zero] at h
        exact absurd h3 (not_lt.2 h)
      · exact_mod_cast h0
    refine (measureReal_mono Set.sdiff_subset (volume_cube_lt_top c l).ne).trans ?_
    rw [lltree3_volume_real_cube]
    refine le_mul_of_one_le_left (by positivity) ((one_le_div h3).2 ?_)
    exact h.trans (le_mul_of_one_le_left (norm_nonneg _) hd)
  · set r : ℝ := ((3 : ℝ) ^ l - ‖u‖) / 2 with hr
    have hr0 : 0 < r := by rw [hr]; linarith
    set B : Set (Vec d) := Metric.ball (c + (2 : ℝ)⁻¹ • u) r with hB
    have hu : ‖(2 : ℝ)⁻¹ • u‖ = ‖u‖ / 2 := by
      rw [norm_smul, norm_inv, Real.norm_ofNat, inv_mul_eq_div]
    have hsub (a : Vec d) (ha : dist (c + (2 : ℝ)⁻¹ • u) a = ‖u‖ / 2) : B ⊆ cube a l := by
      rw [Dimension.cube_eq_ball]
      refine Metric.ball_subset_ball' ?_
      rw [ha, hr]
      linarith
    have h1 : B ⊆ cube c l := hsub c (by rw [dist_eq_norm, add_sub_cancel_left, hu])
    have h2 : B ⊆ cube (c + u) l := hsub (c + u) (by
      rw [dist_eq_norm, show c + (2 : ℝ)⁻¹ • u - (c + u) = -((2 : ℝ)⁻¹ • u) by module,
        norm_neg, hu])
    have hBv : volume.real B = ((3 : ℝ) ^ l - ‖u‖) ^ d := by
      rw [hB, measureReal_def, Real.volume_pi_ball _ hr0, Fintype.card_fin,
        ENNReal.toReal_ofReal (by positivity), hr, mul_div_cancel₀ _ two_ne_zero]
    have h3' : volume.real (cube c l \ cube (c + u) l) ≤
        ((3 : ℝ) ^ l) ^ d - ((3 : ℝ) ^ l - ‖u‖) ^ d := by
      refine (measureReal_mono (Set.sdiff_subset_sdiff_right h2)
        ((measure_mono Set.sdiff_subset).trans_lt (volume_cube_lt_top c l)).ne).trans_eq ?_
      rw [measureReal_sdiff h1 (by rw [hB]; exact measurableSet_ball)
        (volume_cube_lt_top c l).ne, lltree3_volume_real_cube, hBv]
    refine h3'.trans ?_
    set t : ℝ := ‖u‖ / (3 : ℝ) ^ l with ht
    have ht1 : t ≤ 1 := (div_le_one h3).2 h.le
    have hb := one_add_mul_le_pow (a := -t) (by linarith) d
    have e : (3 : ℝ) ^ l - ‖u‖ = (3 : ℝ) ^ l * (1 + -t) := by
      rw [ht]; field_simp; ring
    rw [e, mul_pow, mul_div_assoc, ← ht]
    have := mul_le_mul_of_nonneg_left hb (pow_nonneg h3.le d)
    nlinarith [this]

/-- The integrals of a bounded function over a cube and over its translate by `u`. -/
theorem lltree3_abs_setIntegral_sub_le (c u : Vec d) (l : ℤ) {h : Vec d → ℝ} (hm : Measurable h)
    {B : ℝ} (hB : ∀ y, |h y| ≤ B) :
    |(∫ y in cube (c + u) l, h y) - ∫ y in cube c l, h y| ≤
      2 * B * (d * ‖u‖ / (3 : ℝ) ^ l * ((3 : ℝ) ^ l) ^ d) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hi (a : Vec d) : IntegrableOn h (cube a l) :=
    IntegrableOn.of_bound (volume_cube_lt_top _ _) hm.aestronglyMeasurable B
      (ae_of_all _ fun x ↦ by simpa using hB x)
  have hsd (a b : Vec d) : |∫ y in cube a l \ cube b l, h y| ≤
      B * volume.real (cube a l \ cube b l) := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cube a l \ cube b l)
      (f := h) (C := B) ((measure_mono Set.sdiff_subset).trans_lt (volume_cube_lt_top _ _))
      fun x _ ↦ by simpa using hB x
    rwa [Real.norm_eq_abs] at this
  have e : (∫ y in cube (c + u) l, h y) - ∫ y in cube c l, h y =
      (∫ y in cube (c + u) l \ cube c l, h y) - ∫ y in cube c l \ cube (c + u) l, h y := by
    rw [← integral_inter_add_sdiff (measurableSet_cube c l) (hi (c + u)),
      ← integral_inter_add_sdiff (measurableSet_cube (c + u) l) (hi c),
      Set.inter_comm (cube c l)]
    ring
  have h1 := lltree3_volume_sdiff_le (c + u) (-u) l
  rw [add_neg_cancel_right, norm_neg] at h1
  rw [e, two_mul, add_mul]
  exact (abs_sub _ _).trans (add_le_add
    ((hsd _ _).trans (mul_le_mul_of_nonneg_left h1 hB0))
    ((hsd _ _).trans (mul_le_mul_of_nonneg_left (lltree3_volume_sdiff_le c u l) hB0)))

/-- The **`L¹` modulus of translation** of `[f]_l`, which is constant on the cells of `𝒞_l(□_k)`
and vanishes off them. -/
theorem lltree3_lintegral_cellMean_translate_le {l k : ℤ} (hlk : l ≤ k) {f : Vec d → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ y, |f y| ≤ B) (y : Vec d) :
    ∫⁻ x, ENNReal.ofReal |lltree3_cellMean l k f (x + y) - lltree3_cellMean l k f x| ≤
      ENNReal.ofReal (4 * B * (d * ‖y‖ / (3 : ℝ) ^ l * ((3 : ℝ) ^ k) ^ d)) := by
  have h3 : (0 : ℝ) < 3 ^ l := zpow_pos (by norm_num) _
  have : Fintype (cellIndex d l k) := (Weighted.finite_cellIndex_window hlk).fintype
  set Q : cellIndex d l k → Set (Vec d) := fun z ↦ cube (latticePt l z.1) l with hQ
  set Q' : cellIndex d l k → Set (Vec d) := fun z ↦ cube (latticePt l z.1 + -y) l with hQ'
  have hmem (z : cellIndex d l k) (x : Vec d) : x ∈ Q' z ↔ x + y ∈ Q z := by
    simp only [hQ, hQ', Dimension.cube_eq_ball, Metric.mem_ball, dist_eq_norm]
    rw [show x - (latticePt l z.1 + -y) = x + y - latticePt l z.1 by abel]
  set S : Set (Vec d) := ⋃ z, (Q z \ Q' z) ∪ (Q' z \ Q z) with hS
  have hQm (z) : MeasurableSet (Q z) := measurableSet_cube _ _
  have hQm' (z) : MeasurableSet (Q' z) := measurableSet_cube _ _
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun z ↦
    ((hQm z).diff (hQm' z)).union ((hQm' z).diff (hQm z))
  have hpt (x : Vec d) : ENNReal.ofReal
      |lltree3_cellMean l k f (x + y) - lltree3_cellMean l k f x| ≤
        S.indicator (fun _ ↦ ENNReal.ofReal (2 * B)) x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
      rw [two_mul]
      exact add_le_add (lltree3_abs_cellMean_le l k hB hf _) (lltree3_abs_cellMean_le l k hB hf _)
    have hiff (z : cellIndex d l k) : x ∈ Q z ↔ x + y ∈ Q z := by
      rw [← hmem]
      refine ⟨fun h ↦ by_contra fun h' ↦ hx ?_, fun h ↦ by_contra fun h' ↦ hx ?_⟩
      · exact Set.mem_iUnion.2 ⟨z, Or.inl ⟨h, h'⟩⟩
      · exact Set.mem_iUnion.2 ⟨z, Or.inr ⟨h, h'⟩⟩
    have e : lltree3_cellMean l k f (x + y) = lltree3_cellMean l k f x := by
      by_cases h : ∃ z : cellIndex d l k, x ∈ Q z
      · obtain ⟨z, hz⟩ := h
        rw [lltree3_cellMean_of_mem z.2 hz, lltree3_cellMean_of_mem z.2 ((hiff z).1 hz)]
      · push Not at h
        rw [lltree3_cellMean_of_notMem (fun z hz h' ↦ h ⟨z, hz⟩ h'),
          lltree3_cellMean_of_notMem fun z hz h' ↦ h ⟨z, hz⟩ ((hiff ⟨z, hz⟩).2 h')]
    rw [e, sub_self, abs_zero, ENNReal.ofReal_zero]
    exact zero_le
  -- the number of cells times their volume
  have hcard : (Fintype.card (cellIndex d l k) : ℝ) * ((3 : ℝ) ^ l) ^ d ≤ ((3 : ℝ) ^ k) ^ d := by
    obtain ⟨hdisj, hsub, -⟩ := cube_cellPartition hlk (0 : Vec d)
    have hc (z : Fin d → ℤ) : (0 : Vec d) + (3 : ℝ) ^ l • (fun i ↦ (z i : ℝ)) = latticePt l z := by
      rw [zero_add, latticePt]
    simp only [hc] at hdisj hsub
    have h := measureReal_iUnion_fintype (μ := volume) (f := Q)
      (fun a b h ↦ hdisj a.2 b.2 (Subtype.coe_ne_coe.2 h)) (fun z ↦ measurableSet_cube _ _)
      fun z ↦ (volume_cube_lt_top _ _).ne
    simp only [hQ, lltree3_volume_real_cube, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h
    rw [← h, ← lltree3_volume_real_cube (0 : Vec d) k]
    exact measureReal_mono (Set.iUnion_subset fun z ↦ hsub z.1 z.2) (volume_cube_lt_top _ _).ne
  have hone (z : cellIndex d l k) : volume ((Q z \ Q' z) ∪ (Q' z \ Q z)) ≤
      ENNReal.ofReal (2 * (d * ‖y‖ / (3 : ℝ) ^ l * ((3 : ℝ) ^ l) ^ d)) := by
    have h1 := lltree3_volume_sdiff_le (latticePt l z.1) (-y) l
    have h2 := lltree3_volume_sdiff_le (latticePt l z.1 + -y) y l
    rw [norm_neg] at h1
    rw [neg_add_cancel_right] at h2
    have hfin (a b : Vec d) : volume (cube a l \ cube b l) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt (volume_cube_lt_top _ _)).ne
    rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [← ofReal_measureReal (hfin _ _)]
      exact ENNReal.ofReal_le_ofReal h1
    · rw [← ofReal_measureReal (hfin _ _)]
      exact ENNReal.ofReal_le_ofReal h2
  have hvS : volume S ≤
      ENNReal.ofReal (2 * (d * ‖y‖ / (3 : ℝ) ^ l * ((3 : ℝ) ^ k) ^ d)) := by
    rw [hS]
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun z _ ↦ hone z).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hcard
      (show 0 ≤ 2 * (d * ‖y‖ / (3 : ℝ) ^ l) by positivity)
    linarith
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_indicator_const hSm]
  refine (mul_le_mul_right hvS _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The average of `h` over the cube of side `3^j` centred at `x`, as a function of `x`. -/
@[expose] def lltree3_boxAvg (j : ℤ) (h : Vec d → ℝ) (x : Vec d) : ℝ :=
  volumeAverage (cube 0 j) fun y ↦ h (x + y)

/-- `|ḡ| ≤ B` for the box average of a function bounded by `B`. -/
theorem lltree3_abs_boxAvg_le (j : ℤ) {h : Vec d → ℝ} {B : ℝ} (hB : ∀ y, |h y| ≤ B)
    (x : Vec d) : |lltree3_boxAvg j h x| ≤ B :=
  IntermittentField.ivcells_abs_volumeAverage_le (cube_isDomain _ _).2.1 ((abs_nonneg _).trans (hB 0))
    fun _ _ ↦ hB _

/-- `(a, x) ↦` the box average of `F(a, ·)` at `x` is Borel for Borel `F`. -/
theorem lltree3_measurable_boxAvg (j : ℤ) {α : Type*} [MeasurableSpace α] {F : α × Vec d → ℝ}
    (hF : Measurable F) :
    Measurable fun p : α × Vec d ↦ lltree3_boxAvg j (fun y ↦ F (p.1, y)) p.2 := by
  have h : Measurable fun q : (α × Vec d) × Vec d ↦ F (q.1.1, q.1.2 + q.2) :=
    hF.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd))
  simp only [lltree3_boxAvg, volumeAverage]
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (cube (0 : Vec d) j))).measurable.const_mul _

/-- The box average has the Lipschitz constant `2 d B 3^{-j}`. -/
theorem lltree3_abs_boxAvg_sub_le (j : ℤ) {h : Vec d → ℝ} (hm : Measurable h) {B : ℝ}
    (hB : ∀ y, |h y| ≤ B) (x x' : Vec d) :
    |lltree3_boxAvg j h x' - lltree3_boxAvg j h x| ≤ 2 * B * d * ‖x' - x‖ / (3 : ℝ) ^ j := by
  have h3 : (0 : ℝ) < 3 ^ j := zpow_pos (by norm_num) _
  have e (z : Vec d) : lltree3_boxAvg j h z =
      (((3 : ℝ) ^ j) ^ d)⁻¹ * ∫ y in cube z j, h y := by
    have hpre : (fun y ↦ z + y) ⁻¹' cube z j = cube (0 : Vec d) j := by
      ext y
      simp only [Set.mem_preimage, Dimension.cube_eq_ball, Metric.mem_ball, dist_eq_norm,
        add_sub_cancel_left, sub_zero]
    have ht : ∫ y in cube (0 : Vec d) j, h (z + y) = ∫ y in cube z j, h y := by
      rw [← hpre]
      exact (measurePreserving_add_left volume z).setIntegral_preimage_emb
        (MeasurableEquiv.addLeft z).measurableEmbedding h _
    rw [lltree3_boxAvg, volumeAverage, ← measureReal_def, lltree3_volume_real_cube, ht]
  have hs := lltree3_abs_setIntegral_sub_le x (x' - x) j hm hB
  rw [add_sub_cancel] at hs
  rw [e, e, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((3 : ℝ) ^ j) ^ d)⁻¹),
    inv_mul_le_iff₀ (by positivity)]
  exact hs.trans_eq (by ring)

/-- The box average of `[f]_l` over cubes of side `3^j` differs from `[f]_l` in `L¹` by at most
`2 d B 3^{j−l} |□_k|`. -/
theorem lltree3_lintegral_boxAvg_sub_le {j l k : ℤ} (hlk : l ≤ k) {f : Vec d → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ y, |f y| ≤ B) :
    ∫⁻ x, ENNReal.ofReal
        |lltree3_boxAvg j (lltree3_cellMean l k f) x - lltree3_cellMean l k f x| ≤
      ENNReal.ofReal (2 * B * d * (3 : ℝ) ^ j / (3 : ℝ) ^ l * ((3 : ℝ) ^ k) ^ d) := by
  set g := lltree3_cellMean l k f with hg
  have hgm : Measurable g := lltree3_measurable_cellMean_apply l k f
  have hgB := lltree3_abs_cellMean_le l k hB hf
  have h3j : (0 : ℝ) < 3 ^ j := zpow_pos (by norm_num) _
  have h3l : (0 : ℝ) < 3 ^ l := zpow_pos (by norm_num) _
  set V : ℝ := ((3 : ℝ) ^ j) ^ d with hV
  have hV0 : 0 < V := by positivity
  set μ : Measure (Vec d) := volume.restrict (cube 0 j) with hμ
  have hμu : μ Set.univ = ENNReal.ofReal V := by
    rw [hμ, Measure.restrict_apply_univ, ← ofReal_measureReal (volume_cube_lt_top _ _).ne,
      lltree3_volume_real_cube]
  have : IsFiniteMeasure μ := ⟨by rw [hμu]; exact ENNReal.ofReal_lt_top⟩
  have hD : Measurable fun q : Vec d × Vec d ↦ ENNReal.ofReal |g (q.1 + q.2) - g q.1| :=
    (((hgm.comp (measurable_fst.add measurable_snd)).sub (hgm.comp measurable_fst)).norm).ennreal_ofReal
  have hpt (x : Vec d) : ENNReal.ofReal |lltree3_boxAvg j g x - g x| ≤
      ENNReal.ofReal V⁻¹ * ∫⁻ y, ENNReal.ofReal |g (x + y) - g x| ∂μ := by
    have hi : Integrable (fun y ↦ g (x + y)) μ :=
      Integrable.of_bound (hgm.comp (measurable_const_add x)).aestronglyMeasurable B
        (ae_of_all _ fun y ↦ by simpa using hgB _)
    have e : lltree3_boxAvg j g x - g x = V⁻¹ * ∫ y, (g (x + y) - g x) ∂μ := by
      rw [lltree3_boxAvg, volumeAverage, ← measureReal_def, lltree3_volume_real_cube, ← hμ, ← hV,
        integral_sub hi (integrable_const _), integral_const, measureReal_def, hμu,
        ENNReal.toReal_ofReal hV0.le, smul_eq_mul]
      field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hV0), ENNReal.ofReal_mul (inv_pos.2 hV0).le]
    refine mul_le_mul_right ?_ _
    rw [← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun y ↦ ?_)
    rw [Real.enorm_eq_ofReal_abs]
  have hy (y : Vec d) (hy : y ∈ cube (0 : Vec d) j) :
      ∫⁻ x, ENNReal.ofReal |g (x + y) - g x| ≤
        ENNReal.ofReal (2 * B * d * (3 : ℝ) ^ j / (3 : ℝ) ^ l * ((3 : ℝ) ^ k) ^ d) := by
    rw [Dimension.cube_eq_ball, mem_ball_zero_iff] at hy
    refine (lltree3_lintegral_cellMean_translate_le hlk hB hf y).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h : 4 * B * (d * ‖y‖) ≤ 2 * B * d * (3 : ℝ) ^ j := by
      have := mul_le_mul_of_nonneg_left hy.le (show 0 ≤ 4 * B * (d : ℝ) by positivity)
      linarith
    have := mul_le_mul_of_nonneg_right h
      (show 0 ≤ ((3 : ℝ) ^ k) ^ d / (3 : ℝ) ^ l by positivity)
    calc _ = 4 * B * (d * ‖y‖) * (((3 : ℝ) ^ k) ^ d / (3 : ℝ) ^ l) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hD.aemeasurable]
  refine (mul_le_mul_right (setLIntegral_mono' (measurableSet_cube _ _) hy) _).trans_eq ?_
  rw [setLIntegral_const, ← Measure.restrict_apply_univ, ← hμ, hμu, mul_left_comm,
    ← ENNReal.ofReal_mul (inv_pos.2 hV0).le, inv_mul_cancel₀ hV0.ne', ENNReal.ofReal_one, mul_one]

/-- The **oscillation of a Gaussian average** of a function `|h| ≤ 1` vanishing outside `□_{m−2}`,
through the cells of an intermediate scale `3^l`. -/
theorem lltree3_abs_treeAvg_sub_le {v : ℝ≥0} (hv : v ≠ 0) {m l : ℤ} (hl : l ≤ m - 1)
    {h : Vec d → ℝ} (hm : Measurable h) (h1 : ∀ y, |h y| ≤ 1)
    (h0 : ∀ y ∉ cube (0 : Vec d) (m - 2), h y = 0) {x x' : Vec d}
    (hx : ‖x' - x‖ ≤ (3 : ℝ) ^ (m - 2)) :
    |treeAvg v h x' - treeAvg v h x| ≤
      4 * (2 ^ d * d * (3 : ℝ) ^ l / Real.sqrt v) + 2 * d * ‖x' - x‖ / (3 : ℝ) ^ l := by
  have h3l : (0 : ℝ) < 3 ^ l := zpow_pos (by norm_num) _
  set u : Vec d := x' - x with hu
  set g : Vec d → ℝ := fun y ↦ h (y + u) - h y with hg
  have hgm : Measurable g := (hm.comp (measurable_add_const u)).sub hm
  have hg2 (y : Vec d) : |g y| ≤ 2 := (abs_sub _ _).trans (by linarith [h1 (y + u), h1 y])
  have hg0 (y : Vec d) (hy : y ∉ cube (0 : Vec d) (m - 1)) : g y = 0 := by
    have e : (3 : ℝ) ^ (m - 1) = 3 * (3 : ℝ) ^ (m - 2) := by
      rw [← zpow_one_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      congr 1
      omega
    have h32 : (0 : ℝ) < 3 ^ (m - 2) := zpow_pos (by norm_num) _
    rw [Dimension.cube_eq_ball, mem_ball_zero_iff, not_lt, e] at hy
    have hy1 : y ∉ cube (0 : Vec d) (m - 2) := by
      rw [Dimension.cube_eq_ball, mem_ball_zero_iff, not_lt]
      linarith
    have hy2 : y + u ∉ cube (0 : Vec d) (m - 2) := by
      rw [Dimension.cube_eq_ball, mem_ball_zero_iff, not_lt]
      have := norm_le_add_norm_add y u
      linarith
    simp only [hg, h0 _ hy1, h0 _ hy2, sub_self]
  set a : Vec d → ℝ := lltree3_cellMean l (m - 1) g with ha
  have ham : Measurable a := lltree3_measurable_cellMean_apply _ _ _
  have haB (y : Vec d) : |a y| ≤ 2 * d * ‖u‖ / (3 : ℝ) ^ l := by
    by_cases hy : ∃ z ∈ cellIndex d l (m - 1), y ∈ cube (latticePt l z) l
    · obtain ⟨z, hz, hy⟩ := hy
      have e : ∫ w in cube (latticePt l z) l, g w =
          (∫ w in cube (latticePt l z + u) l, h w) - ∫ w in cube (latticePt l z) l, h w := by
        have hpre : (fun w ↦ w + u) ⁻¹' cube (latticePt l z + u) l = cube (latticePt l z) l := by
          ext w
          simp only [Set.mem_preimage, Dimension.cube_eq_ball, Metric.mem_ball, dist_add_right]
        have ht : ∫ w in cube (latticePt l z) l, h (w + u) =
            ∫ w in cube (latticePt l z + u) l, h w := by
          rw [← hpre]
          exact (measurePreserving_add_right volume u).setIntegral_preimage_emb
            (MeasurableEquiv.addRight u).measurableEmbedding h _
        have hi (f : Vec d → ℝ) (hf : Measurable f) (hfb : ∀ w, |f w| ≤ 1) :
            IntegrableOn f (cube (latticePt l z) l) :=
          IntegrableOn.of_bound (volume_cube_lt_top _ _) hf.aestronglyMeasurable 1
            (ae_of_all _ fun w ↦ by simpa using hfb w)
        rw [← ht]
        exact integral_sub (hi _ (hm.comp (measurable_add_const u)) fun w ↦ h1 _) (hi _ hm h1)
      have hs := lltree3_abs_setIntegral_sub_le (latticePt l z) u l hm h1
      rw [← e] at hs
      rw [ha, lltree3_cellMean_of_mem hz hy, volumeAverage, ← measureReal_def,
        lltree3_volume_real_cube, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((3 : ℝ) ^ l) ^ d)⁻¹),
        inv_mul_le_iff₀ (by positivity)]
      exact hs.trans_eq (by ring)
    · push Not at hy
      rw [ha, lltree3_cellMean_of_notMem hy, abs_zero]
      positivity
  have ha2 (y : Vec d) : |a y| ≤ 2 := lltree3_abs_cellMean_le _ _ zero_le_two hg2 y
  have hb (y : Vec d) : |g y - a y| ≤ 4 := (abs_sub _ _).trans (by linarith [hg2 y, ha2 y])
  have hmean : ∀ z ∈ cellIndex d l (m - 1), ∫ w in cube (latticePt l z) l, (g w - a w) = 0 := by
    intro z hz
    have hi (f : Vec d → ℝ) (hf : Measurable f) (hfb : ∀ w, |f w| ≤ 2) :
        IntegrableOn f (cube (latticePt l z) l) :=
      IntegrableOn.of_bound (volume_cube_lt_top _ _) hf.aestronglyMeasurable 2
        (ae_of_all _ fun w ↦ by simpa using hfb w)
    rw [integral_sub (hi g hgm hg2) (hi a ham ha2), ha, lltree3_setIntegral_cellMean hz, sub_self]
  have hG := Decay.lldec3_gaussian_cells x hv hl (hgm.sub ham) hb hmean
  set μ : Measure (Vec d) := Measure.pi fun i ↦ gaussianReal (x i) v with hμ
  have hint (f : Vec d → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ w, |f w| ≤ C) : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun w ↦ by simpa using hC w)
  have ediff : treeAvg v h x' - treeAvg v h x = ∫ w, g w ∂μ := by
    have e1 : treeAvg v h x' = treeAvg v (fun w ↦ h (w + u)) x := by
      rw [lltree2_treeAvg_eq, lltree2_treeAvg_eq]
      refine integral_congr_ae (ae_of_all _ fun w ↦ congrArg h ?_)
      rw [hu]
      abel
    rw [e1]
    exact (integral_sub (hint (fun w ↦ h (w + u)) (hm.comp (measurable_add_const u)) fun w ↦ h1 _)
      (hint h hm h1)).symm
  have esplit : ∫ w, g w ∂μ =
      (∫ w, (cube (0 : Vec d) (m - 1)).indicator (fun w ↦ g w - a w) w ∂μ) + ∫ w, a w ∂μ := by
    have e : (cube (0 : Vec d) (m - 1)).indicator (fun w ↦ g w - a w) = fun w ↦ g w - a w := by
      refine Set.indicator_eq_self.2 fun w hw ↦ by_contra fun h' ↦ hw ?_
      simp only [hg0 w h', ha, lltree3_cellMean_eq_zero hl g h', sub_self]
    rw [e, integral_sub (hint g hgm hg2) (hint a ham ha2), sub_add_cancel]
  have haint : |∫ w, a w ∂μ| ≤ 2 * d * ‖u‖ / (3 : ℝ) ^ l := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := a) (C := 2 * d * ‖u‖ / (3 : ℝ) ^ l)
      (ae_of_all _ fun w ↦ by simpa using haB w)
    simpa [hμ] using this
  rw [ediff, esplit]
  exact (abs_add_le _ _).trans (add_le_add hG haint)

end

end LagrangianIntermittency.Tree
