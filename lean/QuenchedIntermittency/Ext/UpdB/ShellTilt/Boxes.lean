module

public import QuenchedIntermittency.Ext.UpdB.ShellTilt.Sites
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import Mathlib.MeasureTheory.Integral.Bochner.Set
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Covariance

/-! # The sites in a large cube

Step C1 of `sections/13-bshells.tex` (line 294): the sites whose cells lie in `cu_R` number at least
`c 3^{dR}`, and a field which vanishes off their blocks is integrated cell by cell. -/

public section

open MeasureTheory Homogenization Algsuperdiff.Frozen.Assumptions AnomalousScaling

namespace QuenchedIntermittency.ShellTilt

variable {d : ℕ}

/-- The sites `z` with `|z_i| ≤ n`. -/
@[expose] def boxSites (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(n : ℤ)) n

theorem card_boxSites (d n : ℕ) : (boxSites d n).card = (2 * n + 1) ^ d := by
  rw [boxSites, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

theorem siteCell_subset_cube {n : ℕ} {R : ℤ} (h : (spacing d : ℝ) * (2 * n + 1) < (3 : ℝ) ^ R)
    {z : Fin d → ℤ} (hz : z ∈ boxSites d n) : siteCell z ⊆ cube (0 : Vec d) R := fun x hx ↦ by
  rw [mem_cube_iff_norm_sub_lt, sub_zero]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (r := (spacing d : ℝ) * (2 * n + 1) / 2)
    (by positivity)).2 fun i ↦ ?_) (by linarith)
  have hi := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hz i)
  have h₁ : -(n : ℝ) ≤ z i := by exact_mod_cast hi.1
  have h₂ : (z i : ℝ) ≤ n := by exact_mod_cast hi.2
  have hD : (0 : ℝ) ≤ spacing d := Nat.cast_nonneg _
  have h₃ := mul_le_mul_of_nonneg_left h₁ hD
  have h₄ := mul_le_mul_of_nonneg_left h₂ hD
  have h₅ := hx i
  simp only [site] at h₅
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h₅.1, h₅.2]

theorem disjoint_siteCell {z w : Fin d → ℤ} (h : z ≠ w) : Disjoint (siteCell z) (siteCell w) := by
  refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have hD : (0 : ℝ) < spacing d := by linarith [spacing_ge d, Real.sqrt_nonneg (d : ℝ)]
  have h₁ := hx i
  have h₂ := hx' i
  simp only [site] at h₁ h₂
  rcases lt_or_gt_of_ne hi with hi | hi
  · have h₃ : (z i : ℝ) + 1 ≤ w i := by exact_mod_cast hi
    nlinarith only [h₁.2, h₂.1, mul_le_mul_of_nonneg_left h₃ hD.le]
  · have h₃ : (w i : ℝ) + 1 ≤ z i := by exact_mod_cast hi
    nlinarith only [h₁.1, h₂.2, mul_le_mul_of_nonneg_left h₃ hD.le]

/-- A function which vanishes off finitely many disjoint pieces is integrated piece by piece. -/
private theorem setIntegral_eq_sum_of_disjoint {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (Z : Finset ι) {s : ι → Set X} {U : Set X} (hU : MeasurableSet U)
    (hs : ∀ z ∈ Z, MeasurableSet (s z)) (hd : ∀ z w, z ≠ w → Disjoint (s z) (s w))
    (hsU : ∀ z ∈ Z, s z ⊆ U) {f : X → ℝ} (hf : ∀ z ∈ Z, IntegrableOn f (s z) μ)
    (h0 : ∀ x, (∀ z ∈ Z, x ∉ s z) → f x = 0) :
    ∫ x in U, f x ∂μ = ∑ z ∈ Z, ∫ x in s z, f x ∂μ := by
  rw [← integral_biUnion_finset Z hs (fun z _ w _ hzw ↦ hd z w hzw) hf]
  have hsub : ⋃ z ∈ Z, s z ⊆ U := Set.iUnion₂_subset hsU
  have hout : ∀ x ∈ U \ ⋃ z ∈ Z, s z, f x = 0 := fun x hx ↦ h0 x fun z hz hxz ↦ hx.2 (by
    simp only [Set.mem_iUnion]
    exact ⟨z, hz, hxz⟩)
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hsub hout

/-- A continuous function which vanishes off the blocks of the sites is integrated cell by cell. -/
theorem setIntegral_cube_eq_sum {Z : Finset (Fin d → ℤ)} {R : ℤ}
    (h : ∀ z ∈ Z, siteCell z ⊆ cube (0 : Vec d) R) {f : Vec d → ℝ} (hf : Continuous f)
    (h0 : ∀ x, (∀ z ∈ Z, x ∉ siteBlock z) → f x = 0) :
    ∫ x in cube (0 : Vec d) R, f x = ∑ z ∈ Z, ∫ x in siteCell z, f x :=
  setIntegral_eq_sum_of_disjoint Z (measurableSet_cube _ _) (fun z _ ↦ measurableSet_siteCell z)
    (fun _ _ hzw ↦ disjoint_siteCell hzw) h
    (fun z _ ↦ (hf.continuousOn.integrableOn_compact (isCompact_closedBall (site z) _)).mono_set
      (siteCell_subset_closedBall z))
    fun x hx ↦ h0 x fun z hz hxz ↦ hx z hz (siteBlock_subset_siteCell z hxz)

/-- In a large cube there are at least `(3^R / (4 D₀))^d` sites. -/
theorem exists_boxSites {R : ℤ} (h : 4 * (spacing d : ℝ) ≤ (3 : ℝ) ^ R) :
    ∃ n : ℕ, (spacing d : ℝ) * (2 * n + 1) < (3 : ℝ) ^ R ∧
      ((3 : ℝ) ^ R / (4 * spacing d)) ^ d ≤ (boxSites d n).card := by
  have hD : (0 : ℝ) < spacing d := by linarith [spacing_ge d, Real.sqrt_nonneg (d : ℝ)]
  let y : ℝ := (3 : ℝ) ^ R / (4 * spacing d)
  have hy : y * (4 * spacing d) = (3 : ℝ) ^ R := div_mul_cancel₀ _ (by positivity)
  have hy₁ : 1 ≤ y := (one_le_div (by positivity)).2 h
  have h₁ := Nat.floor_le (zero_le_one.trans hy₁)
  have h₂ := Nat.lt_floor_add_one y
  refine ⟨⌊y⌋₊, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left h₁ hD.le
    nlinarith only [this, hy, hD, mul_le_mul_of_nonneg_left hy₁ hD.le]
  · rw [card_boxSites]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) d

end QuenchedIntermittency.ShellTilt
