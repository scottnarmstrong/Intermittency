module

public import SpontaneousStochasticity.Ergodic.LatticeCells
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Interior lattice cells and boundary volume for real dilates -/

public section

namespace SpontaneousStochasticity.Ergodic

open Filter Homogenization MeasureTheory Set
open scoped ENNReal Pointwise Topology

variable {d : ℕ}

/-- An integer radius enclosing all cells that meet the real dilate. -/
@[expose] noncomputable def dilateLatticeRadius (A R : ℝ) : ℕ := ⌈A * R + 1⌉₊

/-- The cells of the enclosing lattice cube that are contained in the dilate. -/
@[expose] noncomputable def dilateInteriorCells (U : Set (Vec d)) (A R : ℝ) :
    Finset (Fin d → ℤ) := by
  classical
  exact (latticeCube 0 (dilateLatticeRadius A R)).filter (fun z => latticeCell z ⊆ R • U)

/-- The union of the selected unit cells, pulled back by dilation by `R`. -/
@[expose] def rescaledLatticeUnion (s : Finset (Fin d → ℤ)) (R : ℝ) : Set (Vec d) :=
  (fun x : Vec d => R • x) ⁻¹' ⋃ z ∈ s, latticeCell z

theorem dilateInteriorCells_subset_cube (U : Set (Vec d)) (A R : ℝ) :
    dilateInteriorCells U A R ⊆ latticeCube 0 (dilateLatticeRadius A R) := by
  classical
  exact Finset.filter_subset _ _

private theorem latticeCast_norm_le_radius {z : Fin d → ℤ} {T A R : ℝ}
    (h : ‖latticeCast z‖ ≤ T) (hT : T ≤ A * R + 1) :
    z ∈ latticeCube 0 (dilateLatticeRadius A R) := by
  apply mem_latticeCube_iff.mpr
  intro i
  have hh := (norm_le_pi_norm (latticeCast z) i).trans (h.trans (hT.trans (Nat.le_ceil _)))
  rw [Real.norm_eq_abs] at hh
  change |(z i : ℝ)| ≤ (dilateLatticeRadius A R : ℝ) at hh
  simpa only [Pi.zero_apply, sub_zero] using (show |z i| ≤ (dilateLatticeRadius A R : ℤ) by exact_mod_cast hh)

theorem mem_dilateInteriorCells {U : Set (Vec d)} {A R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x ∈ U, ‖x‖ ≤ A) {z : Fin d → ℤ} :
    z ∈ dilateInteriorCells U A R ↔ latticeCell z ⊆ R • U := by
  simp only [dilateInteriorCells, Finset.mem_filter, and_iff_right_iff_imp]
  intro hz
  obtain ⟨x, hx, he⟩ := Set.mem_smul_set.mp (hz (latticeCell_center_mem z))
  have hnorm : ‖latticeCast z‖ ≤ R * A := by
    rw [← he, norm_smul, Real.norm_of_nonneg hR]
    exact mul_le_mul_of_nonneg_left (hA x hx) hR
  apply latticeCast_norm_le_radius hnorm
  linarith

theorem dilateLattice_cover {U : Set (Vec d)} {A R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ x ∈ U, ‖x‖ ≤ A) :
    R • U ⊆ ⋃ z ∈ latticeCube (0 : Fin d → ℤ) (dilateLatticeRadius A R), latticeCell z := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hy
  apply latticeCell_mem_centered_cover
  rw [norm_smul, Real.norm_of_nonneg hR]
  have h := mul_le_mul_of_nonneg_left (hA x hx) hR
  exact (by linarith only [h] : R * ‖x‖ + 1 / 2 ≤ A * R + 1).trans (Nat.le_ceil _)

theorem dilateLattice_normalized_card {A R : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R) :
    (R ^ d)⁻¹ * (latticeCube (0 : Fin d → ℤ) (dilateLatticeRadius A R)).card ≤ (2 * A + 5) ^ d := by
  rw [latticeCube_card, Nat.cast_pow, ← inv_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hn := Nat.ceil_lt_add_one (a := A * R + 1) (by positivity)
  change (↑(dilateLatticeRadius A R) : ℝ) < A * R + 1 + 1 at hn
  rw [← div_eq_inv_mul, div_le_iff₀ hp]
  push_cast
  nlinarith only [hn, hR]

theorem rescaledLatticeUnion_measurable (s : Finset (Fin d → ℤ)) (R : ℝ) :
    MeasurableSet (rescaledLatticeUnion s R) := by
  have hm : Measurable (fun x : Vec d => R • x) := measurable_id.const_smul R
  exact hm (Finset.measurableSet_biUnion _ fun z _ => latticeCell_measurable z)

theorem volumeReal_dilate_preimage (s : Set (Vec d)) {R : ℝ} (hR : 0 < R) :
    volume.real ((fun x : Vec d => R • x) ⁻¹' s) = (R ^ d)⁻¹ * volume.real s := by
  have hpre : ((fun x : Vec d => R • x) ⁻¹' s) = R⁻¹ • s := by
    simpa only [inv_inv] using preimage_smul_inv₀ (inv_ne_zero hR.ne') s
  rw [Measure.real, Measure.real, hpre,
    Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hR.le),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, inv_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

theorem rescaledLatticeUnion_volume (s : Finset (Fin d → ℤ)) {R : ℝ} (hR : 0 < R) :
    volume.real (rescaledLatticeUnion s R) = (R ^ d)⁻¹ * (s.card : ℝ) := by
  rw [rescaledLatticeUnion, volumeReal_dilate_preimage _ hR, Measure.real,
    volume_iUnion_latticeCells, ENNReal.toReal_natCast]

private theorem rescaledLatticeUnion_sdiff (s t : Finset (Fin d → ℤ)) (R : ℝ) :
    rescaledLatticeUnion (s \ t) R = rescaledLatticeUnion s R \ rescaledLatticeUnion t R := by
  ext x
  simp only [rescaledLatticeUnion, Set.mem_preimage, Set.mem_sdiff, Set.mem_iUnion, exists_prop,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨z, ⟨hz, hzt⟩, hxz⟩
    refine ⟨⟨z, hz, hxz⟩, ?_⟩
    rintro ⟨y, hyt, hxy⟩
    have hzy : z = y := by
      by_contra hn
      exact Set.disjoint_left.mp (latticeCell_pairwiseDisjoint hn) hxz hxy
    exact hzt (hzy ▸ hyt)
  · rintro ⟨⟨z, hz, hxz⟩, h⟩
    exact ⟨z, ⟨hz, fun hzt => h ⟨z, hzt, hxz⟩⟩, hxz⟩

theorem rescaledInterior_subset {U : Set (Vec d)} {A R : ℝ} (hR : 0 < R) :
    rescaledLatticeUnion (dilateInteriorCells U A R) R ⊆ U := by
  classical
  intro x hx
  obtain ⟨z, hz, hzx⟩ := Set.mem_iUnion₂.mp hx
  have h := (Finset.mem_filter.mp hz).2 hzx
  simpa only [inv_smul_smul₀ hR.ne'] using (mem_smul_set_iff_inv_smul_mem₀ hR.ne' U (R • x)).mp h

private theorem eventually_mem_rescaledInterior_shift
    {U : Set (Vec d)} (hU : IsOpen U) {A : ℝ}
    (hA : ∀ x ∈ U, ‖x‖ ≤ A) (a : Fin d → ℤ) {x : Vec d} (hx : x ∈ U) :
    ∀ᶠ R : ℝ in atTop, x ∈ rescaledLatticeUnion
      ((dilateInteriorCells U A R).map (Equiv.addRight a).toEmbedding) R := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop ((1 + ‖latticeCast a‖) / δ)]
    with R hR hlarge
  have hRp : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨z, hz, _⟩ := latticeCell_partition (R • x - latticeCast a)
  have hzU : latticeCell z ⊆ R • U := by
    intro y hy
    rw [mem_smul_set_iff_inv_smul_mem₀ hRp.ne']
    apply hball
    rw [Metric.mem_ball]
    have h1 := latticeCell_dist_center_le hy
    have h2 := latticeCell_dist_center_le hz
    have h3 := dist_triangle y (latticeCast z) (R • x - latticeCast a)
    rw [dist_comm (latticeCast z) (R • x - latticeCast a)] at h3
    have h4 : dist (R • x - latticeCast a) (R • x) = ‖latticeCast a‖ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    have h5 := dist_triangle y (R • x - latticeCast a) (R • x)
    have h6 : dist y (R • x) ≤ 1 + ‖latticeCast a‖ := by linarith only [h1, h2, h3, h4, h5]
    have heq : dist (R⁻¹ • y) x = R⁻¹ * dist y (R • x) := by
      nth_rewrite 1 [← inv_smul_smul₀ hRp.ne' x]
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRp.le),
        ← dist_eq_norm]
    rw [heq, ← div_eq_inv_mul, div_lt_iff₀ hRp]
    have hr := (div_lt_iff₀ hδ).mp hlarge
    nlinarith only [h6, hr]
  have hzS := (mem_dilateInteriorCells hRp.le hA).2 hzU
  refine Set.mem_iUnion₂.mpr ⟨z + a, Finset.mem_map.mpr ⟨z, hzS, rfl⟩, ?_⟩
  rw [← latticeCell_translate, mem_translateSet_iff_sub_mem]
  exact hz

/-- The part of a bounded open set missed by the interior cells has vanishing
volume, also after a fixed lattice translation of the cells. -/
theorem tendsto_volume_missing_interior
    {U : Set (Vec d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {A : ℝ} (hA : ∀ x ∈ U, ‖x‖ ≤ A) (a : Fin d → ℤ) :
    Tendsto (fun R : ℝ => volume (U \ rescaledLatticeUnion
      ((dilateInteriorCells U A R).map (Equiv.addRight a).toEmbedding) R)) atTop (𝓝 0) := by
  rw [← measure_empty (μ := (volume : Measure (Vec d)))]
  apply tendsto_measure_of_tendsto_indicator atTop
    (fun R => hU.measurableSet.diff (rescaledLatticeUnion_measurable _ R))
    hU.measurableSet (hUb.measure_lt_top).ne (Eventually.of_forall fun _ => Set.sdiff_subset)
  intro x
  by_cases hx : x ∈ U
  · filter_upwards [eventually_mem_rescaledInterior_shift hU hA a hx] with R hR
    simp [hR]
  · exact Eventually.of_forall fun _ => by simp [hx]

theorem tendsto_normalized_interior_card
    {U : Set (Vec d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {A : ℝ} (hA : ∀ x ∈ U, ‖x‖ ≤ A) :
    Tendsto (fun R : ℝ => (R ^ d)⁻¹ * (dilateInteriorCells U A R).card) atTop (𝓝 (volume.real U)) := by
  have ht : Tendsto (fun R : ℝ => volume (rescaledLatticeUnion (dilateInteriorCells U A R) R))
      atTop (𝓝 (volume U)) := by
    apply tendsto_measure_of_tendsto_indicator atTop
      (fun R => rescaledLatticeUnion_measurable _ R) hU.measurableSet (hUb.measure_lt_top).ne
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hR => rescaledInterior_subset hR)
    intro x
    by_cases hx : x ∈ U
    · have h := eventually_mem_rescaledInterior_shift hU hA 0 hx
      filter_upwards [h] with R hR
      have he : (dilateInteriorCells U A R).map (Equiv.addRight (0 : Fin d → ℤ)).toEmbedding =
          dilateInteriorCells U A R := by
        ext z
        constructor
        · intro hz
          obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp hz
          change y + 0 = z at heq
          rw [add_zero] at heq
          exact heq ▸ hy
        · intro hz
          exact Finset.mem_map.mpr ⟨z, hz, by change z + 0 = z; exact add_zero _⟩
      simpa only [hx, iff_true, he] using hR
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact ⟨fun h => rescaledInterior_subset hR h, fun h => (hx h).elim⟩
  apply ((ENNReal.continuousAt_toReal (hUb.measure_lt_top).ne).tendsto.comp ht).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact rescaledLatticeUnion_volume _ hR

theorem tendsto_normalized_interior_boundary
    {U : Set (Vec d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {A : ℝ} (hA : ∀ x ∈ U, ‖x‖ ≤ A) (a : Fin d → ℤ) :
    Tendsto (fun R : ℝ =>
      let s := dilateInteriorCells U A R
      let t := s.map (Equiv.addRight a).toEmbedding
      (R ^ d)⁻¹ * (↑(s \ t).card + ↑(t \ s).card)) atTop (𝓝 0) := by
  have hz := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (tendsto_volume_missing_interior hU hUb hA a)
  have hlim : Tendsto (fun R : ℝ => 2 * volume.real (U \ rescaledLatticeUnion
      ((dilateInteriorCells U A R).map (Equiv.addRight a).toEmbedding) R)) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_apply, ENNReal.toReal_zero, mul_zero] using hz.const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    let s := dilateInteriorCells U A R
    let t := s.map (Equiv.addRight a).toEmbedding
    have hcard : (s \ t).card = (t \ s).card := by
      apply le_antisymm <;> rw [Finset.card_sdiff_le_card_sdiff_iff, Finset.card_map]
    change (R ^ d)⁻¹ * (↑(s \ t).card + ↑(t \ s).card) ≤
      2 * volume.real (U \ rescaledLatticeUnion t R)
    rw [← hcard, ← two_mul, ← mul_left_comm, ← rescaledLatticeUnion_volume _ hR,
      rescaledLatticeUnion_sdiff]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hUb.measure_lt_top).ne
      (measure_mono (fun x hx => ⟨rescaledInterior_subset hR hx.1, hx.2⟩))

end SpontaneousStochasticity.Ergodic
