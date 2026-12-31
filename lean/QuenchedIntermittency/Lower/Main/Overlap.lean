module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import Mathlib.Data.Int.Basic
import Mathlib.Data.ZMod.Basic

/-! # The multiplicity of the enlarged windows

The windows of Step 4, `05-lower.tex:38`, have centres on the cell grid.
At a fixed point their indices are distinct modulo the ratio of sides
in at least one coordinate. -/

public section

open MeasureTheory Homogenization AnomalousScaling

namespace QuenchedIntermittency

/-- Summing the integrals over grid windows costs at most their volume
ratio to the cells. -/
theorem qilowC_grid_window_integrals {d : ℕ} (l : ℤ) (b : ℕ)
    (G : Finset (Fin d → ℤ)) {U : Set (Vec d)}
    (hG : ∀ i ∈ G, cube (latticePt l i) (l + b) ⊆ U)
    {f : Vec d → ℝ} (hf : IntegrableOn f U) (hf₀ : ∀ x, 0 ≤ f x) :
    (∑ i ∈ G, ∫ x in cube (latticePt l i) (l + b), f x) ≤
      ((3 : ℝ) ^ b) ^ d * ∫ x in U, f x := by
  classical
  let V (i : Fin d → ℤ) := cube (latticePt l i) (l + b)
  let N : ℕ := 3 ^ b
  have hN : 0 < N := by dsimp [N]; positivity
  let : NeZero N := ⟨hN.ne'⟩
  have h3 : 0 < (3 : ℝ) ^ l := zpow_pos three_pos _
  have h3b : (3 : ℝ) ^ (l + (b : ℤ)) = (3 : ℝ) ^ l * N := by
    rw [zpow_add₀ three_ne_zero, zpow_natCast]
    simp only [N, Nat.cast_pow, Nat.cast_ofNat]
  have hcard (x : Vec d) : (G.filter (fun i ↦ x ∈ V i)).card ≤ N ^ d := by
    let r (i : Fin d → ℤ) (j : Fin d) : ZMod N := (i j : ℤ)
    have h := Finset.card_le_card_of_injOn r (s := G.filter (fun i ↦ x ∈ V i)) (t := (Finset.univ : Finset (Fin d → ZMod N)))
      (fun _ _ ↦ Finset.mem_univ _) ?_
    · simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] using h
    · intro i hi j hj hij
      have hxᵢ := mem_cube_iff_norm_sub_lt.1 (Finset.mem_filter.1 hi).2
      have hxⱼ := mem_cube_iff_norm_sub_lt.1 (Finset.mem_filter.1 hj).2
      ext k
      have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun hij k)
      have hd := norm_sub_le_norm_sub_add_norm_sub (latticePt l j) x (latticePt l i)
      rw [norm_sub_rev (latticePt l j) x] at hd
      have hn := (norm_le_pi_norm (latticePt l j - latticePt l i) k).trans hd
      change ‖(3 : ℝ) ^ l * (j k : ℝ) - (3 : ℝ) ^ l * (i k : ℝ)‖ ≤ _ at hn
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos h3] at hn
      rw [h3b] at hxᵢ hxⱼ
      have hlt : |(j k : ℝ) - (i k : ℝ)| < N :=
        lt_of_mul_lt_mul_left (hn.trans_lt (by linarith only [hxᵢ, hxⱼ])) h3.le
      have hz' : |j k - i k| < (N : ℤ) := by
        exact_mod_cast (show ((|j k - i k| : ℤ) : ℝ) < N by rwa [Int.cast_abs, Int.cast_sub])
      have hz : (j k - i k).natAbs < (N : ℤ).natAbs := by
        rw [Int.natAbs_natCast]
        exact_mod_cast (Int.natCast_natAbs (j k - i k)).symm ▸ hz'
      exact (sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hz)).symm
  let F (i : Fin d → ℤ) := (V i).indicator f
  have hF (i) (hi : i ∈ G) : Integrable (F i) (volume.restrict U) := by
    apply (integrable_indicator_iff (measurableSet_cube _ _)).2
    rw [IntegrableOn, Measure.restrict_restrict (measurableSet_cube _ _), Set.inter_eq_left.2 (hG i hi)]
    exact hf.mono_set (hG i hi)
  have he (i) (hi : i ∈ G) : (∫ x in V i, f x) = ∫ x in U, F i x := by
    rw [integral_indicator (measurableSet_cube _ _),
      Measure.restrict_restrict (measurableSet_cube _ _), Set.inter_eq_left.2 (hG i hi)]
  change (∑ i ∈ G, ∫ x in V i, f x) ≤ _
  rw [Finset.sum_congr rfl he, ← integral_finsetSum G hF, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum G hF) (hf.const_mul _) fun x ↦ ?_
  simp only [F, Set.indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hf₀ x)
  exact_mod_cast (hcard x)

end QuenchedIntermittency
