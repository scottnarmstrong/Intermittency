module

public import IntermittentField.Exponents.Replacement.Setup
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Model.Core.Facts

/-!
# The index set of the cubes `𝒯` of Lemma 8.3

The set `exreplIdx d` of indices `k` with `27 ≤ |k|_∞ ≤ 54` is finite (`exreplIdxFin`), the cubes
`x₀ + 3^{i-3}k + □_{i-2}` lie in the annulus `𝒜`, and each point lies in at most `3^d` of them
(`sections/08-exponents.tex:104–118`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

theorem mem_exreplIdx_iff {k : Fin d → ℤ} :
    k ∈ exreplIdx d ↔ (∃ a, 27 ≤ |k a|) ∧ ∀ a, |k a| ≤ 54 := by
  have hn : ∀ a, ‖(fun a ↦ (k a : ℝ) : Vec d) a‖ = ((|k a| : ℤ) : ℝ) := fun a ↦ by
    simp [Real.norm_eq_abs]
  have h0 : k ∈ exreplIdx d ↔ 27 ≤ ‖(fun a ↦ (k a : ℝ) : Vec d)‖ ∧
      ‖(fun a ↦ (k a : ℝ) : Vec d)‖ ≤ 54 := Iff.rfl
  rw [h0, pi_norm_le_iff_of_nonneg (by norm_num)]
  simp only [hn]
  refine and_congr ⟨fun h ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩ (forall_congr' fun a ↦ by exact_mod_cast Iff.rfl)
  · by_contra h'
    push Not at h'
    exact absurd h (not_le.2 ((pi_norm_lt_iff (by norm_num)).2 fun a ↦ by
      rw [hn]; exact_mod_cast h' a))
  · exact (hn a ▸ norm_le_pi_norm (fun a ↦ (k a : ℝ) : Vec d) a).trans' (by exact_mod_cast ha)

/-- The finite index set of `𝒯`. -/
@[expose] noncomputable def exreplIdxFin (d : ℕ) : Finset (Fin d → ℤ) :=
  open scoped Classical in
  (Fintype.piFinset fun _ ↦ Finset.Icc (-54 : ℤ) 54).filter (· ∈ exreplIdx d)

theorem mem_exreplIdxFin {k : Fin d → ℤ} : k ∈ exreplIdxFin d ↔ k ∈ exreplIdx d := by
  classical
  rw [exreplIdxFin, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun a ↦ ?_, h⟩⟩
  rw [Finset.mem_Icc, ← abs_le]
  exact (mem_exreplIdx_iff.1 h).2 a

/-- The cubes of `𝒯` lie in the annulus `𝒜`. -/
theorem exreplCube_subset_annulus (x₀ : Vec d) (i : ℤ) {k : Fin d → ℤ} (hk : k ∈ exreplIdx d) :
    cube (exreplCentre x₀ i k) (i - 2) ⊆ exreplAnnulus x₀ i := by
  intro x hx
  rw [mem_cube_iff_norm_sub_lt] at hx
  obtain ⟨hlo, hhi⟩ : 27 ≤ ‖(fun a ↦ (k a : ℝ) : Vec d)‖ ∧ ‖(fun a ↦ (k a : ℝ) : Vec d)‖ ≤ 54 := hk
  have h3 : (0 : ℝ) < 3 ^ i := zpow_pos three_pos i
  have hs : (3 : ℝ) ^ (i - 2) = 3 ^ i / 9 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have hs3 : (3 : ℝ) ^ (i - 3) = 3 ^ i / 27 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have hc : ‖exreplCentre x₀ i k - x₀‖ = 3 ^ i / 27 * ‖(fun a ↦ (k a : ℝ) : Vec d)‖ := by
    rw [exreplCentre, add_sub_cancel_left, norm_smul, hs3, Real.norm_of_nonneg (by positivity)]
  have key1 := norm_sub_le_norm_sub_add_norm_sub x (exreplCentre x₀ i k) x₀
  have key2 := norm_sub_le_norm_sub_add_norm_sub (exreplCentre x₀ i k) x x₀
  rw [norm_sub_rev (exreplCentre x₀ i k) x] at key2
  rw [hs] at hx
  refine ⟨?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 3 ^ i / 27)]
  · nlinarith [mul_le_mul_of_nonneg_left hhi (by positivity : (0 : ℝ) ≤ 3 ^ i / 27)]

open scoped Classical in
/-- Each point lies in at most `3^d` cubes of `𝒯`. -/
theorem exrepl_card_cubes_le (x₀ : Vec d) (i : ℤ) (x : Vec d) :
    ((exreplIdxFin d).filter fun k ↦ x ∈ cube (exreplCentre x₀ i k) (i - 2)).card ≤ 3 ^ d := by
  set y : Fin d → ℝ := fun a ↦ ((3 : ℝ) ^ (i - 3))⁻¹ * (x - x₀) a with hy
  have h3 : (0 : ℝ) < 3 ^ (i - 3) := zpow_pos three_pos _
  have h2 : (3 : ℝ) ^ (i - 2) = 3 * 3 ^ (i - 3) := by
    rw [show i - 2 = i - 3 + 1 by ring, zpow_add_one₀ (by norm_num), mul_comm]
  have hsub : ((exreplIdxFin d).filter fun k ↦ x ∈ cube (exreplCentre x₀ i k) (i - 2)) ⊆
      Fintype.piFinset fun a ↦ Finset.Icc (⌊y a - 3 / 2⌋ + 1) (⌊y a - 3 / 2⌋ + 3) := by
    intro k hk
    rw [Finset.mem_filter, mem_cube_iff_norm_sub_lt] at hk
    rw [Fintype.mem_piFinset]
    intro a
    have := (norm_le_pi_norm _ a).trans_lt hk.2
    simp only [exreplCentre, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, h2, abs_lt] at this
    have hk1 : y a - 3 / 2 < k a ∧ (k a : ℝ) < y a + 3 / 2 := by
      rw [hy]
      constructor
      · have : (3 : ℝ) ^ (i - 3) * (((3 : ℝ) ^ (i - 3))⁻¹ * (x - x₀) a - 3 / 2) <
            3 ^ (i - 3) * k a := by
          rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ h3.ne', Pi.sub_apply]; linarith [this.1]
        exact lt_of_mul_lt_mul_left this h3.le
      · have : (3 : ℝ) ^ (i - 3) * (k a) <
            3 ^ (i - 3) * (((3 : ℝ) ^ (i - 3))⁻¹ * (x - x₀) a + 3 / 2) := by
          rw [mul_add, ← mul_assoc, mul_inv_cancel₀ h3.ne', Pi.sub_apply]; linarith [this.2]
        exact lt_of_mul_lt_mul_left this h3.le
    rw [Finset.mem_Icc]
    have e1 := Int.floor_le (y a - 3 / 2)
    have e2 := Int.lt_floor_add_one (y a - 3 / 2)
    constructor
    · have : (⌊y a - 3 / 2⌋ : ℝ) < k a := by linarith [hk1.1]
      exact_mod_cast this
    · have : (k a : ℝ) < ⌊y a - 3 / 2⌋ + 4 := by linarith [hk1.2]
      have : k a < ⌊y a - 3 / 2⌋ + 4 := by exact_mod_cast this
      omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  simp

open scoped ENNReal in
/-- The cubes of `𝒯` have overlap multiplicity at most `3^d` inside `𝒜`:
`∑_T ∫_T h ≤ 3^d ∫_𝒜 h` for `h ≥ 0`. -/
theorem exrepl_sum_lintegral_le (x₀ : Vec d) (i : ℤ) {h : Vec d → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (exreplAnnulus x₀ i))) :
    ∑ k ∈ exreplIdxFin d, ∫⁻ x in cube (exreplCentre x₀ i k) (i - 2), h x ≤
      3 ^ d * ∫⁻ x in exreplAnnulus x₀ i, h x := by
  classical
  set μ := volume.restrict (exreplAnnulus x₀ i)
  have hT : ∀ k ∈ exreplIdxFin d, ∫⁻ x in cube (exreplCentre x₀ i k) (i - 2), h x =
      ∫⁻ x, (cube (exreplCentre x₀ i k) (i - 2)).indicator h x ∂μ := fun k hk ↦ by
    rw [lintegral_indicator (measurableSet_cube _ _), Measure.restrict_restrict
      (measurableSet_cube _ _), Set.inter_eq_left.2
      (exreplCube_subset_annulus x₀ i (mem_exreplIdxFin.1 hk))]
  rw [Finset.sum_congr rfl hT, ← lintegral_finsetSum' _ fun k hk ↦
    hh.indicator (measurableSet_cube _ _), ← lintegral_const_mul'' _ hh]
  refine lintegral_mono fun x ↦ ?_
  simp only [Set.indicator_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  gcongr
  exact_mod_cast exrepl_card_cubes_le x₀ i x

end IntermittentField
