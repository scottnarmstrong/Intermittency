module

public import AnomalousScaling.FirstOrder.OneShell5.Grid
public import AnomalousScaling.FirstOrder.OneShell5.CapCopies
public import AnomalousScaling.FirstOrder.OneShellA.Family
import AnomalousScaling.FirstOrder.OneShellA.Moments
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion

/-!
# The enclosing-grid maximum for the three configurations

Relate the common maximum to the two lists of fields used by the shell
estimates and to both factors in the cap.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm matrixOperatorNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The largest cutoff error on the enclosing grid, over the three
configurations and both cutoffs. -/
@[expose] noncomputable def oneShellGridMax {d : ℕ} [NeZero d] (M : ABKModel d)
    (t σ : ℝ) (L' L m k : ℤ)
    (z : (ℤ → ShellField d) × ShellField d × ShellField d) : ℝ≥0∞ :=
  ⨆ j : (Fin 3 × Fin 2) × (Finset.Icc L' m) × cellIndex d (L' - 2) m,
    ENNReal.ofReal (foError t σ (latticePt (L' - 2) j.2.2.1) j.2.1.1
      (coeffField M.nu (![m, L] j.1.2) (fun u ↦ oneShellBandCopies k (j.1.1, u) z)).toFun)

/-- The three configurations as functions on the joint sample. -/
theorem oneShell_measurable_configuration {d : ℕ} (k : ℤ) (a : Fin 3) :
    Measurable fun (p : (ℤ → ShellField d) × ShellField d × ShellField d) u ↦
      oneShellBandCopies k (a, u) p := by
  fin_cases a
  · exact measurable_fst
  · exact measurable_update'.comp (measurable_fst.prodMk measurable_snd.fst)
  · exact measurable_update'.comp (measurable_fst.prodMk measurable_snd.snd)

/-- The enclosing-grid maximum is measurable on the joint sample. -/
theorem measurable_oneShellGridMax {d : ℕ} [NeZero d] (M : ABKModel d) {t σ : ℝ}
    (ht : 0 < t) (hσ : 0 < σ) (L' L m k : ℤ) :
    Measurable (oneShellGridMax M t σ L' L m k) := by
  refine Measurable.iSup fun a ↦ ?_
  exact ((osa_measurable_foError M _ _ _ ht hσ).comp
    (oneShell_measurable_configuration k a.1.1)).ennreal_ofReal

/-- The good-event test and the sum of errors for any of the lists in
Steps 3 and 4 are controlled by the enclosing-grid maximum. -/
theorem oneShell_grid_controls_sample {d : ℕ} [NeZero d] (M : ABKModel d)
    {n L' L m k : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    {s σ δ : ℝ} (hδ : 0 ≤ δ) {ι : Type*} (a : ι → Fin 3 × Fin 2)
    (p : (ℤ → ShellField d) × ShellField d × ShellField d) :
    let l : Fin 2 → ℤ := ![m, L]
    let η (b : ι) : CoeffField d :=
      (coeffField M.nu (l (a b).2) (fun u ↦ oneShellBandCopies k ((a b).1, u) p)).toFun
    let x := osaX i ∘ Prod.snd ∘ a
    let mV := l ∘ Prod.snd ∘ a
    let Y := oneShellGridMax M (s / 8) σ L' L m k p
    ENNReal.ofReal (foSigma s σ L' m x mV η) ≤ (Finset.Icc L' m).card * Y ∧
      (¬ IsFoGood s σ L' δ x mV η → ENNReal.ofReal δ < Y) := by
  intro l η x mV Y
  have hl (b : Fin 2) : l b ≤ m := by
    fin_cases b
    · exact le_rfl
    · exact hs.2.2
  have hx (b : Fin 2) : cube (osaX i b) (l b) ⊆ cube (0 : Vec d) m := by
    have hz : latticePt n (0 : Fin d → ℤ) = 0 := by
      simp only [latticePt, Pi.zero_apply, Int.cast_zero]
      exact smul_zero _
    fin_cases b
    · change cube (latticePt n 0) m ⊆ cube 0 m
      rw [hz]
    · change cube (latticePt n i.1.1) L ⊆ cube 0 m
      rw [← hz]
      exact osa_sub₂ hs i
  obtain ⟨hζ, hE⟩ := oneShell_grid_controls_errors (s := s) (σ := σ) (η := η)
    (x := x) (mV := mV) hδ (fun b ↦ hl (a b).2) (fun b ↦ hx (a b).2)
  have hmax : (⨆ j : ι × (Finset.Icc L' m) × cellIndex d (L' - 2) m,
      ENNReal.ofReal (foError (s / 8) σ (latticePt (L' - 2) j.2.2.1) j.2.1.1 (η j.1))) ≤ Y :=
    iSup_le fun j ↦ le_iSup_of_le (a j.1, j.2.1, j.2.2) le_rfl
  exact ⟨hζ.trans (mul_le_mul_right hmax _), fun h ↦ (hE h).trans_le hmax⟩

/-- The four errors in the two cap factors are among the terms in the
enclosing-grid maximum. -/
theorem oneShell_grid_cap_le {d : ℕ} [NeZero d] (M : ABKModel d)
    {n L' L m k : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    {t σ : ℝ} (ht : 0 < t)
    (z : (ℤ → ShellField d) × ShellField d × ShellField d) :
    let Y := oneShellGridMax M t σ L' L m k z
    let Φ := (1 + Y) ^ 2 *
      (ENNReal.ofReal (2 + matrixOperatorNorm (blockFresh M hs i z.1)) +
       ENNReal.ofReal (2 + matrixOperatorNorm (blockFresh M hs i (Function.update z.1 k z.2.1))))
    ENNReal.ofReal (oneShellCapFactor M hs i t σ z.1 +
      oneShellCapFactor M hs i t σ (Function.update z.1 k z.2.1)) ≤ Φ := by
  intro Y Φ
  let l : Fin 2 → ℤ := ![m, L]
  let f (a : Fin 3) := fun u ↦ oneShellBandCopies k (a, u) z
  have hpt (a : Fin 3) (b : Fin 2) :
      ENNReal.ofReal (foError t σ (osaX i b) (l b) (coeffField M.nu (l b) (f a)).toFun) ≤ Y := by
    have hl : l b ∈ Finset.Icc L' m := by
      apply Finset.mem_Icc.2
      fin_cases b
      · exact ⟨hs.2.1.trans hs.2.2, le_rfl⟩
      · exact ⟨hs.2.1, hs.2.2⟩
    obtain ⟨w, hw⟩ := (osa_geometry hs i).1 b
    have hpt (x : Vec d) (l : ℤ) : x ∈ cube x l := by
      rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
      exact div_pos (zpow_pos three_pos _) two_pos
    have hc : osaX i b ∈ cube (0 : Vec d) m := by
      have hz : latticePt n (0 : Fin d → ℤ) = 0 := by
        simp only [latticePt, Pi.zero_apply, Int.cast_zero]
        exact smul_zero _
      rw [← hz]
      fin_cases b
      · exact hpt _ _
      · exact osa_sub₂ hs i (hpt _ _)
    have hw' : w ∈ cellIndex d (L' - 2) m := by
      rw [hw, latticePt] at hc
      exact (AnomalousScaling.TwoLevel.two_window_grid_centre_mem_iff (z := (0 : Vec d))).1
        (by simpa only [zero_add] using hc)
    rw [hw]
    exact le_iSup_of_le ((a, b), ⟨l b, hl⟩, ⟨w, hw'⟩) le_rfl
  have hcap (a : Fin 3) :
      (ENNReal.ofReal (oneShellCapFactor M hs i t σ (f a))) ≤
        (1 + Y) ^ 2 * ENNReal.ofReal (2 + matrixOperatorNorm (blockFresh M hs i (f a))) := by
    let u (b : Fin 2) := foError t σ (osaX i b) (l b) (coeffField M.nu (l b) (f a)).toFun
    let A := matrixOperatorNorm (blockFresh M hs i (f a))
    have hu (b : Fin 2) : 0 ≤ u b := foError_nonneg ht ..
    have hA : 0 ≤ A := matrixOperatorNorm_nonneg _
    have hex (b : Fin 2) : ENNReal.ofReal ((1 + u b) ^ 2) ≤ (1 + Y) ^ 2 := by
      rw [ENNReal.ofReal_pow (add_nonneg zero_le_one (hu b)), ENNReal.ofReal_add zero_le_one (hu b), ENNReal.ofReal_one]
      exact pow_le_pow_left' (add_le_add_right (hpt a b) 1) 2
    change ENNReal.ofReal ((1 + u 0) ^ 2 + (1 + u 1) ^ 2 * (1 + A)) ≤ _
    rw [ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one hA)), ENNReal.ofReal_mul (sq_nonneg _),
      show (2 + A) = 1 + (1 + A) by ring, ENNReal.ofReal_add zero_le_one (add_nonneg zero_le_one hA),
      ENNReal.ofReal_one, mul_add, mul_one]
    rw [ENNReal.ofReal_add zero_le_one hA, ENNReal.ofReal_one]
    exact add_le_add (hex 0) (mul_le_mul_left (hex 1) _)
  have hnon (a : Fin 3) : 0 ≤ oneShellCapFactor M hs i t σ (f a) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
      (add_nonneg zero_le_one (matrixOperatorNorm_nonneg _)))
  change ENNReal.ofReal (oneShellCapFactor M hs i t σ (f 0) + oneShellCapFactor M hs i t σ (f 1)) ≤ Φ
  rw [ENNReal.ofReal_add (hnon 0) (hnon 1)]
  exact (add_le_add (hcap 0) (hcap 1)).trans_eq (mul_add _ _ _).symm

end AnomalousScaling.FirstOrder
