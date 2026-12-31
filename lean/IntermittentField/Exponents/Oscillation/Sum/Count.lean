module

public import IntermittentField.Exponents.Projections.Face
public import IntermittentField.Exponents.Oscillation.Limit
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable

/-!
# Counting the cells of the cubes `U_z` (08:194)

A cell lies in at most `3^{d j₀}` of the cubes `z + □_{j₀-J}`, `z ∈ 3^{-J} ℤ^d`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

/-- The integer points `m` with `3^t m` within `3^{j₀+t}/2` of `y` in every coordinate are at most `3^{d j₀}`. -/
theorem exosc_card_le_of_close (j₀ t : ℕ) (y : Fin d → ℤ) (S : Finset (Fin d → ℤ))
    (h : ∀ m ∈ S, ∀ a, 2 * |y a - 3 ^ t * m a| < 3 ^ (j₀ + t)) : S.card ≤ 3 ^ (d * j₀) := by
  have hN : (0 : ℤ) < 3 ^ j₀ := by positivity
  have hmap : ∀ m ∈ S, (fun a ↦ m a % 3 ^ j₀) ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (3 ^ j₀) :=
    fun m _ ↦ Fintype.mem_piFinset.2 fun a ↦ Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩
  have hinj : Set.InjOn (fun m : Fin d → ℤ ↦ fun a ↦ m a % 3 ^ j₀) S := by
    intro m hm m' hm' hmm
    funext a
    have hd : (3 : ℤ) ^ j₀ ∣ m a - m' a := Int.ModEq.dvd (congrFun hmm a).symm
    have h1 := h m hm a
    have h2 := h m' hm' a
    have e : (3 : ℤ) ^ t * |m a - m' a| = |(y a - 3 ^ t * m' a) - (y a - 3 ^ t * m a)| := by
      rw [← abs_of_pos (by positivity : (0 : ℤ) < 3 ^ t), ← abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 3 ^ t)]
      congr 1; ring
    have h3 : (3 : ℤ) ^ t * |m a - m' a| < 3 ^ j₀ * 3 ^ t := by
      rw [e, ← pow_add]
      linarith [abs_sub (y a - 3 ^ t * m' a) (y a - 3 ^ t * m a)]
    have h5 : |m a - m' a| < 3 ^ j₀ := lt_of_mul_lt_mul_left (by linarith) (by positivity : (0 : ℤ) ≤ 3 ^ t)
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hd h5)
  calc S.card ≤ (Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (3 ^ j₀)).card :=
        Finset.card_le_card_of_injOn _ hmap hinj
    _ = 3 ^ (d * j₀) := by
        rw [Fintype.card_piFinset]
        simp only [Int.card_Ico, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [mul_comm, pow_mul]
        norm_cast


/-- The centre of a depth-`n` descendant of `□_i` lies in `□_i`. -/
theorem exosc_center_mem {i : ℤ} {n : ℕ} {R : TriadicCube d}
    (hR : R ∈ descendantsAtDepth (originCube d i) n) :
    latticePt R.scale R.index ∈ cube (0 : Vec d) i := by
  rw [cube_zero_eq]
  refine openCubeSet_subset_of_mem_descendantsAtDepth hR ?_
  rw [openCubeSet_eq_cube]
  exact mem_cube_iff_norm_sub_lt.2 (by simp [latticePt]; positivity)

theorem exosc_index_lt {i : ℤ} {n : ℕ} {R : TriadicCube d}
    (hR : R ∈ descendantsAtDepth (originCube d i) n) (a : Fin d) : 2 * |R.index a| < 3 ^ n := by
  have hc := mem_cube_iff_norm_sub_lt.1 (exosc_center_mem hR)
  have hs : R.scale = i - n := scale_eq_sub_of_mem_descendantsAtDepth hR
  have h1 : |latticePt R.scale R.index a| < 3 ^ i / 2 := by
    refine lt_of_le_of_lt ?_ hc
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (latticePt R.scale R.index) a
  have h2 : latticePt R.scale R.index a = 3 ^ R.scale * R.index a := by simp [latticePt]
  have h3 : (0 : ℝ) < 3 ^ i := zpow_pos (by norm_num) _
  rw [h2, abs_mul, abs_of_pos (zpow_pos (by norm_num) _), hs, zpow_sub₀ (by norm_num), zpow_natCast] at h1
  have h5 : 2 * |(R.index a : ℝ)| < 3 ^ n := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)] at h1
    nlinarith
  exact_mod_cast h5


theorem exosc_fibre_le {i : ℤ} {s : ℤ} (j₀ t : ℕ) (Z : Finset (Fin d → ℤ))
    (hscale : ∀ R ∈ descendantsAtDepth (originCube d i) (j₀ + t), R.scale = s) (y : Fin d → ℤ) :
    (Finset.filter (fun q : (Fin d → ℤ) × TriadicCube d ↦ 3 ^ t * q.1 + q.2.index = y)
      (Z ×ˢ descendantsAtDepth (originCube d i) (j₀ + t))).card ≤ 3 ^ (d * j₀) := by
  classical
  set S := Finset.filter (fun q : (Fin d → ℤ) × TriadicCube d ↦ 3 ^ t * q.1 + q.2.index = y)
    (Z ×ˢ descendantsAtDepth (originCube d i) (j₀ + t)) with hS
  set T := Z.filter fun m ↦ ∀ a, 2 * |y a - 3 ^ t * m a| < 3 ^ (j₀ + t) with hT
  have hmaps : ∀ q ∈ S, q.1 ∈ T := by
    intro q hq
    obtain ⟨hq, hy⟩ := Finset.mem_filter.1 hq
    obtain ⟨hm, hR⟩ := Finset.mem_product.1 hq
    refine Finset.mem_filter.2 ⟨hm, fun a ↦ ?_⟩
    have : y a - 3 ^ t * q.1 a = q.2.index a := by rw [← hy]; simp
    rw [this]
    exact exosc_index_lt hR a
  have hinj : ∀ q ∈ S, ∀ q' ∈ S, q.1 = q'.1 → q = q' := by
    intro q hq q' hq' h1
    obtain ⟨hq, hy⟩ := Finset.mem_filter.1 hq
    obtain ⟨hq', hy'⟩ := Finset.mem_filter.1 hq'
    have hR := (Finset.mem_product.1 hq).2
    have hR' := (Finset.mem_product.1 hq').2
    have h2 : q.2.index = q'.2.index := by
      have := hy.trans hy'.symm
      rw [h1] at this
      exact add_left_cancel this
    have h3 : q.2.scale = q'.2.scale := (hscale _ hR).trans (hscale _ hR').symm
    have ext2 : ∀ R R' : TriadicCube d, R.scale = R'.scale → R.index = R'.index → R = R' := by
      intro R R' h1 h2; cases R; cases R'; simp_all
    exact Prod.ext h1 (ext2 _ _ h3 h2)
  exact (Finset.card_le_card_of_injOn (fun q ↦ q.1) (fun q hq ↦ hmaps q hq) (fun q hq q' hq' h ↦ hinj q hq q' hq' h)).trans
    (exosc_card_le_of_close j₀ t y _ fun m hm a ↦ (Finset.mem_filter.1 hm).2 a)

/-- The cells of the cubes `z_m + □_{j₀-J}` at depth `j₀ + t`: each lies in at most `3^{d j₀}` of them,
and the cubes lie in a region `W ⊆ D`; the cells counted are those meeting `W`. -/
theorem exosc_cell_sum_le {J : ℤ} (j₀ t : ℕ) (W : Set (Vec d)) (hW : W ⊆ cube 0 0) (Z : Finset (Fin d → ℤ))
    (w : (Fin d → ℤ) → ℝ) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hw : ∀ m ∈ Z, w m ≤ C₀ * (3 : ℝ) ^ (-(J * d : ℤ)))
    (hU : ∀ m ∈ Z, cube (latticePt (-J) m) ((j₀ : ℤ) - J) ⊆ W)
    (F : Vec d → ℤ → ℝ) (hF : ∀ c n, 0 ≤ F c n) :
    ∑ m ∈ Z, w m * descendantsAverage (originCube d ((j₀ : ℤ) - J)) (j₀ + t)
        (fun R ↦ F (latticePt (-J) m + latticePt R.scale R.index) R.scale) ≤
      C₀ * ∑ᶠ y ∈ {y ∈ cellIndex d (-(J + t)) 0 |
        (cube (latticePt (-(J + t)) y) (-(J + t)) ∩ W).Nonempty},
        (3 : ℝ) ^ (-((J + t) * d : ℤ)) * F (latticePt (-(J + t)) y) (-(J + t)) := by
  classical
  set Q := originCube d ((j₀ : ℤ) - J) with hQ
  set D := descendantsAtDepth Q (j₀ + t) with hD
  set f : (Fin d → ℤ) × TriadicCube d → (Fin d → ℤ) := fun q ↦ 3 ^ t * q.1 + q.2.index with hf
  set G : (Fin d → ℤ) → ℝ := fun y ↦ F (latticePt (-(J + t)) y) (-(J + t)) with hG
  have hscale : ∀ R ∈ D, R.scale = -(J + t) := fun R hR ↦ by
    rw [scale_eq_sub_of_mem_descendantsAtDepth hR]
    show (j₀ : ℤ) - J - ((j₀ + t : ℕ) : ℤ) = _
    push_cast; ring
  have hcell : ∀ m (R : TriadicCube d), R ∈ D →
      latticePt (-J) m + latticePt R.scale R.index = latticePt (-(J + t)) (f (m, R)) := by
    intro m R hR
    simp only [f, latticePt, hscale R hR]
    funext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply, Pi.ofNat_apply]
    push_cast
    rw [show -(J + (t : ℤ)) = -J - t by ring, zpow_sub₀ (by norm_num), zpow_natCast]
    field_simp
  have hND : ((D.card : ℕ) : ℝ) = (3 : ℝ) ^ (d * (j₀ + t)) := by
    rw [hD, descendantsAtDepth_card]; push_cast; ring
  have hN0 : (0 : ℝ) < D.card := by rw [hND]; positivity
  set Y := {y ∈ cellIndex d (-(J + t)) 0 | (cube (latticePt (-(J + t)) y) (-(J + t)) ∩ W).Nonempty} with hY
  have hYf : Y.Finite := (finite_cellIndex d _ 0).subset fun _ hy ↦ hy.1
  have hG0 : ∀ y, 0 ≤ G y := fun y ↦ hF _ _
  -- step 1: pull out the weights
  have h1 : ∑ m ∈ Z, w m * descendantsAverage Q (j₀ + t)
        (fun R ↦ F (latticePt (-J) m + latticePt R.scale R.index) R.scale) ≤
      C₀ * (3 : ℝ) ^ (-(J * d : ℤ)) * (D.card : ℝ)⁻¹ * ∑ q ∈ Z ×ˢ D, G (f q) := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have : descendantsAverage Q (j₀ + t)
          (fun R ↦ F (latticePt (-J) m + latticePt R.scale R.index) R.scale) =
        (D.card : ℝ)⁻¹ * ∑ R ∈ D, G (f (m, R)) := by
      simp only [descendantsAverage]
      congr 1
      exact Finset.sum_congr rfl fun R hR ↦ by rw [hcell m R hR, hscale R hR]
    rw [this]
    have hS : 0 ≤ ∑ R ∈ D, G (f (m, R)) := Finset.sum_nonneg fun R _ ↦ hG0 _
    calc w m * ((D.card : ℝ)⁻¹ * ∑ R ∈ D, G (f (m, R)))
        = (D.card : ℝ)⁻¹ * w m * ∑ R ∈ D, G (f (m, R)) := by ring
      _ ≤ (D.card : ℝ)⁻¹ * (C₀ * (3 : ℝ) ^ (-(J * d : ℤ))) * ∑ R ∈ D, G (f (m, R)) := by
          gcongr
          exact hw m hm
      _ = _ := by ring
  -- step 2: the map to the cells
  have hmaps : ∀ q ∈ Z ×ˢ D, f q ∈ hYf.toFinset := by
    intro q hq
    obtain ⟨hm, hR⟩ := Finset.mem_product.1 hq
    have hc : latticePt (-(J + t)) (f q) ∈ W := by
      rw [← hcell q.1 q.2 hR]
      refine hU q.1 hm ?_
      rw [cube]
      exact Set.vadd_mem_vadd_set (by rw [← cube_zero_eq]; exact exosc_center_mem hR)
    rw [Set.Finite.mem_toFinset, hY]
    refine ⟨?_, latticePt (-(J + t)) (f q), ?_, hc⟩
    · show latticePt (-(J + t)) (f q) ∈ openCubeSet (originCube d 0)
      rw [← cube_zero_eq]
      exact hW hc
    · rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]; positivity
  have hfib : ∀ y, (Finset.filter (fun q ↦ f q = y) (Z ×ˢ D)).card ≤ 3 ^ (d * j₀) :=
    exosc_fibre_le j₀ t Z (fun R hR ↦ hscale R hR)
  have h2 : ∑ q ∈ Z ×ˢ D, G (f q) ≤ (3 : ℝ) ^ (d * j₀) * ∑ y ∈ hYf.toFinset, G y := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have : ∑ q ∈ Finset.filter (fun q ↦ f q = y) (Z ×ˢ D), G (f q) =
        (Finset.filter (fun q ↦ f q = y) (Z ×ˢ D)).card * G y := by
      rw [Finset.sum_congr rfl (fun q hq ↦ by rw [(Finset.mem_filter.1 hq).2]), Finset.sum_const, nsmul_eq_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib y) (hG0 y)
  have e : (3 : ℝ) ^ (-(J * d : ℤ)) * ((3 : ℝ) ^ (d * (j₀ + t)))⁻¹ * (3 : ℝ) ^ (d * j₀) =
      (3 : ℝ) ^ (-((J + t) * d : ℤ)) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring
  rw [finsum_mem_eq_finite_toFinset_sum _ hYf, ← Finset.mul_sum]
  refine h1.trans ?_
  rw [hND]
  calc C₀ * (3 : ℝ) ^ (-(J * d : ℤ)) * ((3 : ℝ) ^ (d * (j₀ + t)))⁻¹ * ∑ q ∈ Z ×ˢ D, G (f q)
      ≤ C₀ * (3 : ℝ) ^ (-(J * d : ℤ)) * ((3 : ℝ) ^ (d * (j₀ + t)))⁻¹ * ((3 : ℝ) ^ (d * j₀) * ∑ y ∈ hYf.toFinset, G y) := by
        gcongr
    _ = C₀ * ((3 : ℝ) ^ (-((J + t) * d : ℤ)) * ∑ y ∈ hYf.toFinset, G y) := by rw [← e]; ring

end IntermittentField
