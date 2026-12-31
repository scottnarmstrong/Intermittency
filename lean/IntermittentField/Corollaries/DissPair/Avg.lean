module

public import IntermittentField.Corollaries.DissPair.Cell
public import AnomalousScaling.Frozen.Defs.cellAvg
import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.CountGeo.Paths

/-! # Averages over cells: expectations, the product estimate and the embedding `y ↦ 3^{N₀} y + a` -/

public section

open MeasureTheory AnomalousScaling Homogenization
open scoped ENNReal Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The expectation of an average of nonnegative integrable functions. -/
theorem dpair_lintegral_cellAvg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set (Fin d → ℤ)} (hS : S.Finite) (F : S → Ω → ℝ) (hF : ∀ y, Integrable (F y) μ)
    (hn : ∀ y ω, 0 ≤ F y ω) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg S fun y ↦ F y ω) ∂μ =
      ENNReal.ofReal (cellAvg S fun y ↦ ∫ ω, F y ω ∂μ) := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  rw [gndesc_lintegral_cellAvg hS F (fun y ↦ (hF y).aemeasurable) hn]
  simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  have hI : ∀ y, ∫⁻ ω, ENNReal.ofReal (F y ω) ∂μ = ENNReal.ofReal (∫ ω, F y ω ∂μ) := fun y ↦
    (ofReal_integral_eq_lintegral_ofReal (hF y) (Filter.Eventually.of_forall (hn y))).symm
  simp_rw [hI]
  rcases isEmpty_or_nonempty S with h | h
  · simp
  · have hc : 0 < (Fintype.card S : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_sum_of_nonneg fun y _ ↦ integral_nonneg (hn y),
      ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]

/-- The expectation of an average of integrable functions is the average of the expectations. -/
theorem dpair_integral_cellAvg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set (Fin d → ℤ)} (hS : S.Finite) (F : S → Ω → ℝ) (hF : ∀ y, Integrable (F y) μ) :
    ∫ ω, cellAvg S (fun y ↦ F y ω) ∂μ = cellAvg S fun y ↦ ∫ ω, F y ω ∂μ := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  rw [integral_div, integral_finsetSum _ fun y _ ↦ hF y]

theorem dpair_integrable_cellAvg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set (Fin d → ℤ)} (hS : S.Finite) (F : S → Ω → ℝ) (hF : ∀ y, Integrable (F y) μ) :
    Integrable (fun ω ↦ cellAvg S (fun y ↦ F y ω)) μ := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  exact (integrable_finsetSum _ fun y _ ↦ hF y).div_const _

theorem dpair_abs_mul_le {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) :
    |a * b| ≤ θ / 2 * b ^ 2 + a ^ 2 / (2 * θ) := by
  have h := sq_nonneg (θ * |b| - |a|)
  rw [abs_mul, ← sq_abs a, ← sq_abs b]
  rw [show θ / 2 * |b| ^ 2 + |a| ^ 2 / (2 * θ) = (θ ^ 2 * |b| ^ 2 + |a| ^ 2) / (2 * θ) by
    field_simp]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem dpair_abs_mul_sub_le {θ : ℝ} (hθ : 0 < θ) (u v w : ℝ) :
    |u * v - w ^ 2| ≤ θ / 2 * (v ^ 2 + w ^ 2) + ((u - w) ^ 2 + (v - w) ^ 2) / (2 * θ) := by
  have h1 := dpair_abs_mul_le hθ (u - w) v
  have h2 := dpair_abs_mul_le hθ (v - w) w
  rw [mul_comm] at h2
  have h3 : u * v - w ^ 2 = (u - w) * v + w * (v - w) := by ring
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  have : ((u - w) ^ 2 + (v - w) ^ 2) / (2 * θ) = (u - w) ^ 2 / (2 * θ) + (v - w) ^ 2 / (2 * θ) := by
    ring
  nlinarith

/-- `|E[uv] - E[w²]|` is controlled by the second moments of `v`, `w`, `u - w`, `v - w`. -/
theorem dpair_integral_mul_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u v w : Ω → ℝ}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) (hw : AEMeasurable w μ)
    (hu2 : Integrable (fun ω ↦ u ω ^ 2) μ) (hv2 : Integrable (fun ω ↦ v ω ^ 2) μ)
    (hw2 : Integrable (fun ω ↦ w ω ^ 2) μ) {θ : ℝ} (hθ : 0 < θ) :
    |∫ ω, u ω * v ω ∂μ - ∫ ω, w ω ^ 2 ∂μ| ≤
      θ / 2 * (∫ ω, v ω ^ 2 ∂μ + ∫ ω, w ω ^ 2 ∂μ) +
        ((∫ ω, (u ω - w ω) ^ 2 ∂μ) + ∫ ω, (v ω - w ω) ^ 2 ∂μ) / (2 * θ) := by
  have hsq : ∀ {f g : Ω → ℝ}, AEMeasurable f μ → AEMeasurable g μ →
      Integrable (fun ω ↦ f ω ^ 2) μ → Integrable (fun ω ↦ g ω ^ 2) μ →
      Integrable (fun ω ↦ (f ω - g ω) ^ 2) μ := by
    intro f g hf hg hf2 hg2
    refine Integrable.mono' ((hf2.const_mul 2).add (hg2.const_mul 2))
      ((hf.sub hg).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f ω + g ω)]
  have huv : Integrable (fun ω ↦ u ω * v ω) μ := by
    refine Integrable.mono' ((hu2.add hv2).div_const 2) (hu.mul hv).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u ω + v ω), sq_nonneg (u ω - v ω)]
  have h1 := hsq hu hw hu2 hw2
  have h2 := hsq hv hw hv2 hw2
  rw [← integral_sub huv hw2]
  have key := norm_integral_le_of_norm_le (f := fun ω ↦ u ω * v ω - w ω ^ 2)
    (g := fun ω ↦ θ / 2 * (v ω ^ 2 + w ω ^ 2) +
    ((u ω - w ω) ^ 2 + (v ω - w ω) ^ 2) / (2 * θ))
    (((hv2.add hw2).const_mul _).add ((h1.add h2).div_const _))
    (Filter.Eventually.of_forall fun ω ↦ by
      simp only [Real.norm_eq_abs]; exact dpair_abs_mul_sub_le hθ (u ω) (v ω) (w ω))
  rw [Real.norm_eq_abs] at key
  refine key.trans (le_of_eq ?_)
  · have e1 : ∫ ω, (θ / 2 * (v ω ^ 2 + w ω ^ 2)) ∂μ = θ / 2 * (∫ ω, v ω ^ 2 ∂μ + ∫ ω, w ω ^ 2 ∂μ) := by
      rw [integral_const_mul, integral_add hv2 hw2]
    have e2 : ∫ ω, ((u ω - w ω) ^ 2 + (v ω - w ω) ^ 2) / (2 * θ) ∂μ =
        ((∫ ω, (u ω - w ω) ^ 2 ∂μ) + ∫ ω, (v ω - w ω) ^ 2 ∂μ) / (2 * θ) := by
      rw [integral_div, integral_add h1 h2]
    have hA : Integrable (fun ω ↦ θ / 2 * (v ω ^ 2 + w ω ^ 2)) μ := (hv2.add hw2).const_mul _
    have hB : Integrable (fun ω ↦ ((u ω - w ω) ^ 2 + (v ω - w ω) ^ 2) / (2 * θ)) μ :=
      (h1.add h2).div_const _
    have e3 := integral_add hA hB
    rw [e1, e2] at e3
    exact e3

theorem mem_cellIndex_iff_cube {n k : ℤ} {z : Fin d → ℤ} :
    z ∈ cellIndex d n k ↔ latticePt n z ∈ cube (0 : Vec d) k := by
  simp [cellIndex, cube, latticePt]

theorem dpair_iota_mem {n n' k : ℤ} (N₀ : ℕ) (hn' : n' = n - N₀) (hnk : n ≤ k) {y a : Fin d → ℤ}
    (hy : y ∈ cellIndex d n k) (ha : a ∈ cellIndex d n' n) :
    dpairIota N₀ y a ∈ cellIndex d n' k := by
  have hn'n : n' ≤ n := by omega
  have h1 := (cube_cellPartition hnk 0).2.1 y hy
  have h2 := dpairQ_subset (x := latticePt n y) hn'n (n := n) (a := a) (by simpa [dpairIdx] using ha)
  rw [mem_cellIndex_iff_cube, latticePt_dpairIota N₀ hn']
  have hc : latticePt n y + latticePt n' a ∈ dpairQ (latticePt n y) n' a := by
    rw [dpairQ, mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
    positivity
  have := h1 (by simpa [latticePt] using h2 hc)
  simpa [latticePt] using this

/-- The embedding `y ↦ 3^{N₀} y + a` of the cells of scale `n` into those of scale `n - N₀`. -/
theorem dpair_cellAvg_iota_le {n n' k : ℤ} (N₀ : ℕ) (hn' : n' = n - N₀) (hnk : n ≤ k)
    {a : Fin d → ℤ} (ha : a ∈ cellIndex d n' n) (φ : (Fin d → ℤ) → ℝ) (hφ : ∀ y, 0 ≤ φ y) :
    cellAvg (cellIndex d n k) (fun y ↦ φ (dpairIota N₀ y a)) ≤
      (3 : ℝ) ^ (d * N₀) * cellAvg (cellIndex d n' k) (fun y ↦ φ y) := by
  have hfin := finite_cellIndex d n k
  have hfin' := finite_cellIndex d n' k
  have := hfin.to_subtype
  have := Fintype.ofFinite (cellIndex d n k)
  have := hfin'.to_subtype
  have := Fintype.ofFinite (cellIndex d n' k)
  have hc : (Fintype.card (cellIndex d n' k) : ℝ) =
      (3 : ℝ) ^ (d * N₀) * Fintype.card (cellIndex d n k) := by
    have e1 := TwoLevel.ncard_cellIndex_eq_pow (d := d) hnk
    have e2 := TwoLevel.ncard_cellIndex_eq_pow (d := d) (show n' ≤ k by omega)
    have e3 : (k - n').toNat = (k - n).toNat + N₀ := by omega
    rw [e3, mul_add, pow_add] at e2
    rw [Set.ncard_eq_toFinset_card' (cellIndex d n k)] at e1
    rw [Set.ncard_eq_toFinset_card' (cellIndex d n' k)] at e2
    simp only [Set.toFinset_card] at e1 e2
    rw [e2]; push_cast
    rw [e1]; push_cast
    ring_nf
  have hcn : (0 : ℝ) < Fintype.card (cellIndex d n k) := by
    rw [Nat.cast_pos]; exact Fintype.card_pos_iff.2 ⟨⟨0, by
      rw [mem_cellIndex_iff_cube, mem_cube_iff_norm_sub_lt]
      have : latticePt n (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
      rw [this, sub_self, norm_zero]; positivity⟩⟩
  set j : cellIndex d n k → cellIndex d n' k := fun y ↦
    ⟨dpairIota N₀ y.1 a, dpair_iota_mem N₀ hn' hnk y.2 ha⟩ with hj
  have hinj : Function.Injective j := by
    intro y y' h
    have h' : dpairIota N₀ y.1 a = dpairIota N₀ y'.1 a := congrArg Subtype.val h
    simp only [dpairIota, add_left_inj] at h'
    exact Subtype.ext (by
      ext i; have := congrFun h' i
      simpa using this)
  simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  have hsum : ∑ y : cellIndex d n k, φ (dpairIota N₀ y.1 a) ≤ ∑ y' : cellIndex d n' k, φ y'.1 := by
    calc ∑ y : cellIndex d n k, φ (dpairIota N₀ y.1 a) = ∑ y' ∈ Finset.univ.image j, φ y'.1 :=
          (Finset.sum_image (f := fun y' : cellIndex d n' k ↦ φ y'.1) (fun x _ y _ h ↦ hinj h)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hφ _
  rw [hc]
  calc _ ≤ (∑ y' : cellIndex d n' k, φ y'.1) / Fintype.card (cellIndex d n k) :=
        div_le_div_of_nonneg_right hsum hcn.le
    _ = _ := by field_simp

end

end IntermittentField
