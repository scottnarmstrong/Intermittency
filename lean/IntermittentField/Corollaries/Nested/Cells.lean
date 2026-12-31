module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.SecondOrder.Crude.Chain
public import IntermittentField.Frozen.Defs.cellOf
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Block.Decoupling.Reindex
import IntermittentField.Dissipation.Moments.Osc.Ancestors
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Split.MomentU
import IntermittentField.Genealogy.Split.Start.Geom

/-! # Cells of a uniform point (Corollary 3.7, `06:123–125`)

The uniform law `crsepnUnif d k` on `□_k` (also used by Corollary 3.11). For `n ≤ n'` and `u` in the cell of index
`y` and scale `n`, the cell of scale `n'` containing `u` is the one centred at `latticePt n (soCentre n (n' + 2) y)`
(`latticePt_soCentre_cellOf`). If `U` is uniform in `□_k` and independent of the shells, a functional of
`(cell of U, shells)` has the expectation of the cell average of the functional (`integral_prod_cellOf`), and the
properties of the slices `ω ↦ F y ω` follow from those of the product function, since each cell has positive
probability. -/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The uniform probability measure on `□_M` (`unif` of `tendsto_separations`). -/
@[expose] noncomputable def crsepnUnif (d : ℕ) (M : ℤ) : Measure (Vec d) :=
  ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℤ) * M))) • volume.restrict (cube (0 : Vec d) M)

instance crsepnUnif_isProbabilityMeasure (d : ℕ) (M : ℤ) : IsProbabilityMeasure (crsepnUnif d M) := by
  refine ⟨?_⟩
  rw [crsepnUnif, Measure.smul_apply, Measure.restrict_apply_univ, gndesc_strip_volume_cube,
    smul_eq_mul, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  rw [zpow_neg, ← zpow_natCast, ← zpow_mul, mul_comm M, inv_mul_cancel₀ (by positivity)]
  simp

namespace Corollaries.Nested

/-- The cell of scale `n'` containing `u` is the one centred at `3^n · soCentre n (n' + 2) y`. -/
theorem latticePt_soCentre_cellOf {n n' : ℤ} (h : n ≤ n') {u : Vec d} {y : Fin d → ℤ}
    (hy : cellOf n u = y) :
    latticePt n (SecondOrder.soCentre n (n' + 2) y) = latticePt n' (cellOf n' u) := by
  set c := SecondOrder.soCentre n (n' + 2) y with hc
  choose z hz using SecondOrder.soCentre_dvd n (n' + 2) y
  have hcz : latticePt n c = latticePt n' z := by
    rw [← osc_latticePt_scale h]
    congr 1
    funext i
    rw [hc, hz, show n' + 2 - 2 - n = n' - n by ring]
  have hm := SecondOrder.sub_soCentre_mem (show n + 2 ≤ n' + 2 by omega) y
  rw [add_sub_cancel_right, ← hc] at hm
  have h0 : cellOf n' (latticePt n (y - c)) = 0 :=
    IntermittentField.cellOf_eq_of_mem (by
      rw [TwoLevel.latticePt_zero, cube, Set.mem_vadd_set_iff_neg_vadd_mem, neg_zero, zero_vadd]
      exact hm)
  have e : latticePt n y = latticePt n' z + latticePt n (y - c) := by
    rw [← hcz, ← latticePt_add, add_sub_cancel]
  have : cellOf n' (latticePt n y) = z := by
    rw [e, gnsplit_cellOf_lattice_add le_rfl, h0]
    simp
  rw [hcz, ← this, ← hy, gnsplit_cellOf_cellOf h]

/-- For the uniform point of `□_k`, the expectation of a function of the cell of scale `n ≤ k` is its cell average. -/
private theorem integral_cellOf_crsepnUnif {n k : ℤ} (hnk : n ≤ k) (Φ : (Fin d → ℤ) → ℝ) :
    ∫ u, Φ (cellOf n u) ∂crsepnUnif d k = cellAvg (cellIndex d n k) fun y ↦ Φ y := by
  classical
  set P := crsepnUnif d k with hP
  set S := cellIndex d n k with hSdef
  have hS : S.Finite := finite_cellIndex d n k
  have := hS.to_subtype
  let := Fintype.ofFinite S
  have hBm : ∀ y : Fin d → ℤ, MeasurableSet {z : Vec d | cellOf n z = y} := fun y ↦
    gndesc_measurable_cellOf n (measurableSet_singleton y)
  have hdens : P.map id ≤ (ENNReal.ofReal 1 / volume (cube (0 : Vec d) k)) •
      volume.restrict (cube (0 : Vec d) k) := by
    rw [Measure.map_id, ← gnsplit_dens_form 1 zero_le_one, one_mul, hP, crsepnUnif]
  have hlaw := fun y ↦ gndesc_cellOf_law_le (P := P) (x := id) aemeasurable_id zero_le_one hnk hdens y
  have hae : ∀ᵐ u ∂P, u ∈ cube (0 : Vec d) k := gndesc_ae_mem_cube aemeasurable_id hdens
  have hmem : ∀ᵐ u ∂P, cellOf n u ∈ S := hae.mono fun u hu ↦ gndesc_cellOf_mem hnk hu
  set a : S → ℝ := fun y ↦ (P {z | cellOf n z = y}).toReal with ha
  have hsum : ∑ y : S, a y = 1 := by
    have hU : P (⋃ y : S, {z : Vec d | cellOf n z = y}) = 1 := by
      rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion fun y : S ↦ hBm y)]
      refine measure_mono_null (fun u hu ↦ ?_) (ae_iff.1 hmem)
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hu
      exact fun h ↦ hu ⟨cellOf n u, h⟩ rfl
    have hdisj : Pairwise (Function.onFun Disjoint fun y : S ↦ {z : Vec d | cellOf n z = y}) :=
      fun y y' hyy' ↦ Set.disjoint_left.2 fun z hz hz' ↦ hyy' (Subtype.ext
        ((show cellOf n z = y from hz).symm.trans (show cellOf n z = y' from hz')))
    rw [measure_iUnion hdisj fun y ↦ hBm y, tsum_fintype] at hU
    have := congrArg ENNReal.toReal hU
    rwa [ENNReal.toReal_sum fun y _ ↦ measure_ne_top _ _, ENNReal.toReal_one] at this
  have hcard : (Fintype.card S : ℝ) ≠ 0 := by
    intro h0
    rw [Nat.cast_eq_zero, Fintype.card_eq_zero_iff] at h0
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have hNat : (Nat.card S : ℝ) = Fintype.card S := by rw [Nat.card_eq_fintype_card]
  have hle : ∀ y ∈ Finset.univ, a y ≤ ((Nat.card S : ℝ))⁻¹ := fun y _ ↦ by
    have hne : (ENNReal.ofReal 1 * (Nat.card S : ℝ≥0∞)⁻¹) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.inv_ne_top.2 (by rw [← hNat] at hcard; exact_mod_cast hcard))
    have := ENNReal.toReal_mono hne (hlaw y)
    simpa [ha] using this
  have hsum' : ∑ y : S, ((Nat.card S : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNat, mul_inv_cancel₀ hcard]
  have heq : ∀ y : S, a y = ((Nat.card S : ℝ))⁻¹ := fun y ↦
    (Finset.sum_eq_sum_iff_of_le hle).1 (hsum.trans hsum'.symm) y (Finset.mem_univ y)
  have hdec : ∀ᵐ u ∂P, Φ (cellOf n u) =
      ∑ y : S, {z : Vec d | cellOf n z = y}.indicator (fun _ ↦ Φ y) u := hmem.mono fun u hu ↦ by
    rw [Finset.sum_eq_single (⟨cellOf n u, hu⟩ : S)]
    · simp
    · intro y _ hy
      exact Set.indicator_of_notMem (fun h ↦ hy (Subtype.ext h.symm)) _
    · simp
  rw [integral_congr_ae hdec, integral_finsetSum (μ := P) Finset.univ
    (f := fun (y : S) u ↦ {z : Vec d | cellOf n z = y}.indicator (fun _ ↦ Φ y) u)
    fun y _ ↦ (integrable_const (Φ y)).indicator (hBm y)]
  simp only [integral_indicator_const _ (hBm _)]
  have : ∀ y : S, P.real {z : Vec d | cellOf n z = y} = ((Nat.card S : ℝ))⁻¹ := heq
  simp only [this, smul_eq_mul]
  rw [← Finset.mul_sum, cellAvg, finsum_eq_sum_of_fintype]
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Each cell of `𝒞_n(□_k)` has positive uniform probability. -/
private theorem cell_of_ae {n k : ℤ} (hnk : n ≤ k) {p : (Fin d → ℤ) → Prop}
    (h : ∀ᵐ u ∂crsepnUnif d k, p (cellOf n u)) {y : Fin d → ℤ} (hy : y ∈ cellIndex d n k) : p y := by
  classical
  by_contra hp
  have h0 : ∫ u, (if cellOf n u = y then (1 : ℝ) else 0) ∂crsepnUnif d k = 0 := by
    refine integral_eq_zero_of_ae (h.mono fun u hu ↦ ?_)
    have : cellOf n u ≠ y := fun e ↦ hp (e ▸ hu)
    simp [this]
  have := (finite_cellIndex d n k).to_subtype
  let := Fintype.ofFinite (cellIndex d n k)
  have : Nonempty (cellIndex d n k) := ⟨⟨y, hy⟩⟩
  rw [integral_cellOf_crsepnUnif hnk (fun z ↦ if z = y then 1 else 0), cellAvg,
    finsum_eq_sum_of_fintype] at h0
  refine (div_pos (Finset.sum_pos' (fun z _ ↦ by split_ifs <;> norm_num)
    ⟨⟨y, hy⟩, Finset.mem_univ _, by simp⟩) ?_).ne' h0
  exact_mod_cast Nat.card_pos

variable {P : Measure Ω} [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E]

/-- Slices of an a.e. measurable function of (cell of `U`, shells) are a.e. measurable. -/
theorem aemeasurable_slice {n k : ℤ} (hnk : n ≤ k) {F : (Fin d → ℤ) → Ω → E}
    (h : AEMeasurable (fun p : Vec d × Ω ↦ F (cellOf n p.1) p.2) ((crsepnUnif d k).prod P))
    {y : Fin d → ℤ} (hy : y ∈ cellIndex d n k) : AEMeasurable (F y) P := by
  obtain ⟨g, hg, hfg⟩ := h
  refine cell_of_ae hnk (p := fun y ↦ AEMeasurable (F y) P) ?_ hy
  filter_upwards [Measure.ae_ae_of_ae_prod hfg] with u hu
  exact (hg.comp measurable_prodMk_left).aemeasurable.congr (hu.mono fun ω h ↦ h.symm)

/-- Slices of an integrable function of (cell of `U`, shells) are integrable. -/
theorem integrable_slice {n k : ℤ} (hnk : n ≤ k) {G : (Fin d → ℤ) → Ω → ℝ}
    (h : Integrable (fun p : Vec d × Ω ↦ G (cellOf n p.1) p.2) ((crsepnUnif d k).prod P))
    {y : Fin d → ℤ} (hy : y ∈ cellIndex d n k) : Integrable (G y) P :=
  cell_of_ae hnk (p := fun y ↦ Integrable (G y) P) h.prod_right_ae hy

/-- The expectation over (uniform point, shells) is the expectation of the cell average. -/
theorem integral_prod_cellOf {n k : ℤ} (hnk : n ≤ k) {G : (Fin d → ℤ) → Ω → ℝ}
    (h : Integrable (fun p : Vec d × Ω ↦ G (cellOf n p.1) p.2) ((crsepnUnif d k).prod P)) :
    ∫ p, G (cellOf n p.1) p.2 ∂(crsepnUnif d k).prod P =
      ∫ ω, cellAvg (cellIndex d n k) (fun y ↦ G y ω) ∂P := by
  rw [integral_prod_symm _ h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    integral_cellOf_crsepnUnif hnk (fun y ↦ G y ω))

end Corollaries.Nested

end IntermittentField
