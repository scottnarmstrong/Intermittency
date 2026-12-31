module

public import SpontaneousStochasticity.Interfaces.Smoothrate
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Function.L2Space

/-! # The normalized indicators of the triadic cells -/

public section

namespace SpontaneousStochasticity.Smoothrate

open Homogenization MeasureTheory Resolvent Set
open Interfaces.Smoothrate
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal

/-- Side length of a depth-`ell` cell in the centered triadic cube. -/
@[expose] noncomputable def operatorCellSide (M : ℕ+) (ell : ℕ) : ℝ :=
  (3 : ℝ) ^ (((M : ℕ) : ℤ) - (ell : ℤ))

/-- The open cell corresponding to the coordinate indices of its indicator. -/
@[expose] noncomputable def operatorOpenCell {d : ℕ} (M : ℕ+) (ell : ℕ)
    (n : Fin d → Fin (3 ^ ell)) : Set (Vec d) :=
  openCube (fun i => ((n i : ℕ) + (1 / 2 : ℝ)) * operatorCellSide M ell - (3 : ℝ) ^ (M : ℕ) / 2)
    (operatorCellSide M ell)

theorem operatorCellSide_pos (M : ℕ+) (ell : ℕ) : 0 < operatorCellSide M ell :=
  zpow_pos zero_lt_three _

theorem operatorCellSide_mul (M : ℕ+) (ell : ℕ) :
    (3 : ℝ) ^ ell * operatorCellSide M ell = (3 : ℝ) ^ (M : ℕ) := by
  rw [← zpow_natCast, operatorCellSide, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
    show (ell : ℤ) + ((M : ℕ) - (ell : ℤ)) = ((M : ℕ) : ℤ) by omega, zpow_natCast]

theorem measurableSet_operatorOpenCell {d : ℕ} (M : ℕ+) (ell : ℕ)
    (n : Fin d → Fin (3 ^ ell)) : MeasurableSet (operatorOpenCell M ell n) :=
  (killed_openCube_domain _ _).isOpen.measurableSet

theorem operatorOpenCell_iff {d : ℕ} (M : ℕ+) (ell : ℕ)
    (n : Fin d → Fin (3 ^ ell)) (x : Vec d) :
    x ∈ operatorOpenCell M ell n ↔ ∀ i,
      (n i : ℕ) * operatorCellSide M ell - (3 : ℝ) ^ (M : ℕ) / 2 < x i ∧
        x i < ((n i : ℕ) + 1) * operatorCellSide M ell - (3 : ℝ) ^ (M : ℕ) / 2 := by
  simp only [operatorOpenCell, openCube, mem_pi, mem_univ, mem_Ioo, true_implies]
  apply forall_congr'
  intro i
  rw [show ((n i : ℕ) + (1 / 2 : ℝ)) * operatorCellSide M ell -
      (3 : ℝ) ^ (M : ℕ) / 2 - operatorCellSide M ell / 2 =
        (n i : ℕ) * operatorCellSide M ell - (3 : ℝ) ^ (M : ℕ) / 2 by ring,
    show ((n i : ℕ) + (1 / 2 : ℝ)) * operatorCellSide M ell -
      (3 : ℝ) ^ (M : ℕ) / 2 + operatorCellSide M ell / 2 =
        ((n i : ℕ) + 1) * operatorCellSide M ell - (3 : ℝ) ^ (M : ℕ) / 2 by ring]

theorem operatorOpenCell_subset {d : ℕ} (M : ℕ+) (ell : ℕ)
    (n : Fin d → Fin (3 ^ ell)) :
    operatorOpenCell M ell n ⊆ openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)) := by
  intro x hx
  have hc := (operatorOpenCell_iff M ell n x).mp hx
  intro i _
  obtain ⟨hl, hu⟩ := hc i
  have hs := operatorCellSide_pos M ell
  have h₀ : (0 : ℝ) ≤ (n i : ℕ) := Nat.cast_nonneg _
  have hn : ((n i : ℕ) : ℝ) + 1 ≤ (3 : ℝ) ^ ell := by
    exact_mod_cast (Nat.succ_le_of_lt (n i).isLt)
  have hmul := mul_le_mul_of_nonneg_right hn hs.le
  rw [operatorCellSide_mul] at hmul
  change 0 - (3 : ℝ) ^ (M : ℕ) / 2 < x i ∧ x i < 0 + (3 : ℝ) ^ (M : ℕ) / 2
  exact ⟨by linarith only [hl, mul_nonneg h₀ hs.le], by linarith only [hu, hmul]⟩

theorem operatorOpenCell_disjoint {d : ℕ} (M : ℕ+) (ell : ℕ)
    {a b : Fin d → Fin (3 ^ ell)} (hab : a ≠ b) :
    Disjoint (operatorOpenCell M ell a) (operatorOpenCell M ell b) := by
  have hex : ∃ i, a i ≠ b i := not_forall.mp (fun h => hab (funext h))
  obtain ⟨i, hi⟩ := hex
  refine disjoint_left.2 fun x hxa hxb => ?_
  have hA := (operatorOpenCell_iff M ell a x).mp hxa i
  have hB := (operatorOpenCell_iff M ell b x).mp hxb i
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hh : ((a i : ℕ) : ℝ) + 1 ≤ (b i : ℕ) :=
      by exact_mod_cast (Nat.succ_le_of_lt (show (a i : ℕ) < (b i : ℕ) from hlt))
    linarith only [hA.2, hB.1, mul_le_mul_of_nonneg_right hh (operatorCellSide_pos M ell).le]
  · have hh : ((b i : ℕ) : ℝ) + 1 ≤ (a i : ℕ) :=
      by exact_mod_cast (Nat.succ_le_of_lt (show (b i : ℕ) < (a i : ℕ) from hgt))
    linarith only [hB.2, hA.1, mul_le_mul_of_nonneg_right hh (operatorCellSide_pos M ell).le]

theorem operatorCellIndicator_ae_eq {d : ℕ} (M : ℕ+) (ell : ℕ)
    (n : Fin d → Fin (3 ^ ell)) :
    (operatorCellIndicator M ell n : Vec d → ℝ) =ᵐ[
      volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))]
      (operatorOpenCell M ell n).indicator (fun _ => ((operatorCellSide M ell) ^ d) ^ (-1 / 2 : ℝ)) := by
  unfold operatorCellIndicator
  exact MemLp.coeFn_toLp _

/-- The normalized indicators are bounded loads on the exact cube. -/
theorem operatorCellIndicator_memLp_top {d : ℕ} (M : ℕ+) (ell : ℕ)
    (n : Fin d → Fin (3 ^ ell)) :
    MemLp (operatorCellIndicator M ell n : Vec d → ℝ) ∞
      (volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))) := by
  let c := ((operatorCellSide M ell) ^ d) ^ (-1 / 2 : ℝ)
  let m := volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))
  have hc : MemLp (fun _ : Vec d => c) ∞ m := memLp_top_const c
  exact ((hc.indicator (measurableSet_operatorOpenCell M ell n)).ae_eq
    (operatorCellIndicator_ae_eq M ell n).symm)

theorem operatorCellIndicator_eLpNorm_toReal_le {d : ℕ} (M : ℕ+) (ell : ℕ)
    (n : Fin d → Fin (3 ^ ell)) :
    (eLpNorm (operatorCellIndicator M ell n : Vec d → ℝ) ∞
      (volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))))).toReal ≤
        ((operatorCellSide M ell) ^ d) ^ (-1 / 2 : ℝ) := by
  let c := ((operatorCellSide M ell) ^ d) ^ (-1 / 2 : ℝ)
  let m := volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))
  have hm : Measurable ((operatorOpenCell M ell n).indicator (fun _ => c)) :=
    measurable_const.indicator (measurableSet_operatorOpenCell M ell n)
  rw [eLpNorm_congr_ae (operatorCellIndicator_ae_eq M ell n), eLpNorm_exponent_top hm.aestronglyMeasurable]
  have hc : 0 ≤ c := Real.rpow_nonneg (pow_nonneg (operatorCellSide_pos M ell).le _) _
  have hb := eLpNormEssSup_indicator_const_le (μ := m) (operatorOpenCell M ell n) c
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hc] at hb
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hc)

private theorem operatorCellIndicator_inner {d : ℕ} (M : ℕ+) (ell : ℕ)
    (a b : Fin d → Fin (3 ^ ell)) [Decidable (a = b)] :
    inner ℝ (operatorCellIndicator M ell a) (operatorCellIndicator M ell b) =
      if a = b then 1 else 0 := by
  let c := ((operatorCellSide M ell) ^ d) ^ (-1 / 2 : ℝ)
  let m := volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))
  rw [MeasureTheory.L2.inner_def]
  have ha := operatorCellIndicator_ae_eq M ell a
  have hb := operatorCellIndicator_ae_eq M ell b
  split_ifs with h
  · subst b
    have hprod :
        (fun x => inner ℝ ((operatorCellIndicator M ell a : Vec d → ℝ) x)
          ((operatorCellIndicator M ell a : Vec d → ℝ) x)) =ᵐ[m]
          (operatorOpenCell M ell a).indicator (fun _ => c ^ 2) := by
      filter_upwards [ha] with x hx
      rw [hx, Real.inner_apply]
      by_cases hxD : x ∈ operatorOpenCell M ell a
      · simp only [indicator_of_mem hxD, pow_two, c]
      · simp only [indicator_of_notMem hxD, mul_zero]
    have hV : m (operatorOpenCell M ell a) = ENNReal.ofReal ((operatorCellSide M ell) ^ d) := by
      dsimp only [m]
      rw [Measure.restrict_apply (measurableSet_operatorOpenCell M ell a),
        inter_eq_left.mpr (operatorOpenCell_subset M ell a)]
      exact Classical.volume_openCube_side _ (operatorCellSide_pos M ell)
    rw [integral_congr_ae hprod, integral_indicator_const _ (measurableSet_operatorOpenCell M ell a),
      Measure.real, hV, ENNReal.toReal_ofReal (pow_nonneg (operatorCellSide_pos M ell).le _),
      smul_eq_mul]
    have hpos : 0 < (operatorCellSide M ell) ^ d := pow_pos (operatorCellSide_pos M ell) _
    have hc : c ^ 2 = ((operatorCellSide M ell) ^ d)⁻¹ := by
      rw [show c = ((operatorCellSide M ell) ^ d) ^ (-1 / 2 : ℝ) from rfl,
        ← Real.rpow_mul_natCast hpos.le, show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num,
        Real.rpow_neg_one]
    rw [hc, mul_inv_cancel₀ hpos.ne']
  · have hprod :
        (fun x => inner ℝ ((operatorCellIndicator M ell a : Vec d → ℝ) x)
          ((operatorCellIndicator M ell b : Vec d → ℝ) x)) =ᵐ[m] (fun _ => 0) := by
      filter_upwards [ha, hb] with x hxa hxb
      rw [hxa, hxb, Real.inner_apply]
      by_cases hx : x ∈ operatorOpenCell M ell a
      · have hx' : x ∉ operatorOpenCell M ell b :=
          (disjoint_left.1 (operatorOpenCell_disjoint M ell h)) hx
        rw [indicator_of_notMem hx', mul_zero]
      · rw [indicator_of_notMem hx, zero_mul]
    rw [integral_congr_ae hprod, integral_zero]

/-- The normalized cell indicators form an orthonormal family on the open cube. -/
theorem orthonormal_operatorCellIndicator {d : ℕ} (M : ℕ+) (ell : ℕ) :
    Orthonormal ℝ (operatorCellIndicator (d := d) M ell) := by
  classical
  exact orthonormal_iff_ite.mpr (fun a b => operatorCellIndicator_inner M ell a b)

end SpontaneousStochasticity.Smoothrate
