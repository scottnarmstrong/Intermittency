module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.NormNum

/-! # Moment exponents for the weighted even load in the radial budget -/

public section

namespace SpontaneousStochasticity.Reinsert

open MeasureTheory
open scoped ENNReal

private theorem reinsertion_load_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Ω → ℝ≥0∞} {p q r : ℝ} (hr : 0 < r) (hrp : r < p) (hq : 0 < q)
    (hexp : 1 / r = 1 / p + 1 / q)
    (ha : MemLp a (ENNReal.ofReal p) μ) (hb : MemLp b (ENNReal.ofReal q) μ) :
    MemLp (fun ω => a ω * b ω) (ENNReal.ofReal r) μ ∧
      eLpNorm (fun ω => a ω * b ω) (ENNReal.ofReal r) μ ≤
        eLpNorm a (ENNReal.ofReal p) μ * eLpNorm b (ENNReal.ofReal q) μ := by
  have hp := hr.trans hrp
  have hab : AEStronglyMeasurable (fun ω => a ω * b ω) μ := (ha.aestronglyMeasurable.aemeasurable.mul
    hb.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hbound :
      eLpNorm (fun ω => a ω * b ω) (ENNReal.ofReal r) μ ≤
        eLpNorm a (ENNReal.ofReal p) μ * eLpNorm b (ENNReal.ofReal q) μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hr)
      ENNReal.ofReal_ne_top hab,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
        ENNReal.ofReal_ne_top ha.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq)
        ENNReal.ofReal_ne_top hb.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hp.le,
      ENNReal.toReal_ofReal hq.le, enorm_eq_self, Pi.mul_apply] using
      ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hr hrp hexp μ
        ha.aestronglyMeasurable.aemeasurable hb.aestronglyMeasurable.aemeasurable
  exact ⟨memLp_iff.mpr (hbound.trans_lt (ENNReal.mul_lt_top ha.eLpNorm_lt_top hb.eLpNorm_lt_top)),
    hbound⟩

/-- The Hölder estimate for a load majorized by a shell factor times a
first-order norm, using the slack required at sections/05-contraction.tex:346. -/
theorem reinsertion_even_load_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F H N : Ω → ℝ≥0∞} (hF : AEMeasurable F μ)
    (hH : MemLp H 24 μ) (hN : MemLp N 6 μ)
    (hle : ∀ᵐ ω ∂μ, F ω ≤ H ω * N ω) :
    MemLp F (ENNReal.ofReal (24 / 5)) μ ∧
      eLpNorm F (ENNReal.ofReal (24 / 5)) μ ≤ eLpNorm H 24 μ * eLpNorm N 6 μ := by
  have hH' : MemLp H (ENNReal.ofReal 24) μ := by simpa using hH
  have hN' : MemLp N (ENNReal.ofReal 6) μ := by simpa using hN
  obtain ⟨hprod, hnorm⟩ := reinsertion_load_mul
    (r := 24 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hH' hN'
  have hmono := eLpNorm_mono_enorm_ae (p := ENNReal.ofReal (24 / 5))
    (g := fun ω => H ω * N ω) hF.aestronglyMeasurable
    (by simpa only [enorm_eq_self] using hle)
  exact ⟨memLp_iff.mpr (hmono.trans_lt hprod.eLpNorm_lt_top), hmono.trans (by simpa using hnorm)⟩

private theorem reinsertion_defect_factor_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ∞)
    {E : Ω → ℝ≥0∞} (hE : MemLp E (q * 2) μ) :
    MemLp (fun ω => 1 + E ω ^ 2) q μ ∧
      eLpNorm (fun ω => 1 + E ω ^ 2) q μ ≤ 1 + (eLpNorm E (q * 2) μ) ^ 2 := by
  let X := fun ω => E ω ^ (2 : ℕ)
  have he : eLpNorm X q μ = (eLpNorm E (q * 2) μ) ^ (2 : ℕ) := by
    simpa only [X, enorm_eq_self, ENNReal.rpow_two, ENNReal.ofReal_ofNat] using
      eLpNorm_enorm_rpow (p := q) E hE.aestronglyMeasurable (by norm_num : (0 : ℝ) < 2)
  have hs : MemLp X q μ := memLp_iff.mpr (he.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hE.eLpNorm_lt_top.ne)))
  have hone : MemLp (fun _ : Ω => (1 : ℝ≥0∞)) q μ := memLp_const_enorm (by simp)
  have honeNorm : eLpNorm (fun _ : Ω => (1 : ℝ≥0∞)) q μ = 1 := by
    rw [eLpNorm_const' _ (ne_of_gt (zero_lt_one.trans_le hq)) hq']
    simp
  have hadd := eLpNorm_add_le (f := fun _ : Ω => (1 : ℝ≥0∞)) (g := X) (μ := μ) hq
  rw [honeNorm, he] at hadd
  exact ⟨hone.add hs, hadd⟩

/-- The radial budget's defect multiplier has an order-24 moment from the
order-48 moment of the cutoff defect. -/
theorem reinsertion_even_defect_factor_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → ℝ≥0∞} (hE : MemLp E 48 μ) :
    MemLp (fun ω => 1 + E ω ^ 2) 24 μ ∧
      eLpNorm (fun ω => 1 + E ω ^ 2) 24 μ ≤ 1 + (eLpNorm E 48 μ) ^ 2 := by
  have h : (24 : ℝ≥0∞) * 2 = 48 := by norm_num
  have hm := reinsertion_defect_factor_moment (q := 24) (by norm_num) (by simp) (h.symm ▸ hE)
  simpa only [h] using hm

/-- The weighted even load belongs to `L⁴` as used in the comparison inverse,
after establishing the separate moments of the load and defect multiplier. -/
theorem reinsertion_weighted_even_load_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F W : Ω → ℝ≥0∞} (hF : MemLp F (ENNReal.ofReal (24 / 5)) μ)
    (hW : MemLp W 24 μ) :
    MemLp (fun ω => W ω * F ω) 4 μ ∧
      eLpNorm (fun ω => W ω * F ω) 4 μ ≤
        eLpNorm W 24 μ * eLpNorm F (ENNReal.ofReal (24 / 5)) μ := by
  have hW' : MemLp W (ENNReal.ofReal 24) μ := by simpa using hW
  simpa using reinsertion_load_mul (r := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hW' hF

/-- Hölder's inequality for the first-order radial budget, with the
exponents in sections/05-contraction.tex:331. -/
theorem reinsertion_first_radial_budget_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E D F : Ω → ℝ≥0∞}
    (hE : MemLp E 80 μ) (hD : MemLp D 20 μ) (hF : MemLp F (ENNReal.ofReal (40 / 3)) μ) :
    MemLp (fun ω => E ω * D ω + (1 + E ω ^ 2) * F ω) 10 μ ∧
      eLpNorm (fun ω => E ω * D ω + (1 + E ω ^ 2) * F ω) 10 μ ≤
        eLpNorm E 20 μ * eLpNorm D 20 μ +
          (1 + eLpNorm E 80 μ ^ 2) * eLpNorm F (ENNReal.ofReal (40 / 3)) μ := by
  have hE₂ : MemLp E (ENNReal.ofReal 20) μ := by
    simpa using MemLp.mono_exponent hE (by norm_num : (20 : ℝ≥0∞) ≤ 80)
  have hD₂ : MemLp D (ENNReal.ofReal 20) μ := by simpa using hD
  have h : (40 : ℝ≥0∞) * 2 = 80 := by norm_num
  obtain ⟨hW, hWb⟩ := reinsertion_defect_factor_moment (q := 40) (by norm_num) (by simp) (h.symm ▸ hE)
  have hW' : MemLp (fun ω => 1 + E ω ^ 2) (ENNReal.ofReal 40) μ := by simpa using hW
  obtain ⟨hED, hEDb⟩ := reinsertion_load_mul
    (r := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE₂ hD₂
  obtain ⟨hWF, hWFb⟩ := reinsertion_load_mul
    (r := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hW' hF
  constructor
  · have hAdd : MemLp (fun ω => E ω * D ω + (1 + E ω ^ 2) * F ω) (ENNReal.ofReal 10) μ :=
      MemLp.add hED hWF
    simpa only [ENNReal.ofReal_ofNat] using hAdd
  · refine (eLpNorm_add_le (f := fun ω => E ω * D ω)
      (g := fun ω => (1 + E ω ^ 2) * F ω) (by norm_num)).trans (add_le_add ?_ ?_)
    · simpa only [ENNReal.ofReal_ofNat] using hEDb
    · exact (by simpa only [ENNReal.ofReal_ofNat] using hWFb :
        eLpNorm (fun ω => (1 + E ω ^ 2) * F ω) 10 μ ≤
          eLpNorm (fun ω => 1 + E ω ^ 2) 40 μ *
            eLpNorm F (ENNReal.ofReal (40 / 3)) μ).trans
        (mul_le_mul_left (by simpa only [h] using hWb) _)

/-- The even radial budget uses the separate order-24 defect multiplier and
order-24/5 fractional load before taking the order-four product. -/
theorem reinsertion_even_radial_budget_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E D F : Ω → ℝ≥0∞}
    (hE : MemLp E 48 μ) (hD : MemLp D 8 μ) (hF : MemLp F (ENNReal.ofReal (24 / 5)) μ) :
    MemLp (fun ω => E ω * D ω + (1 + E ω ^ 2) * F ω) 4 μ ∧
      eLpNorm (fun ω => E ω * D ω + (1 + E ω ^ 2) * F ω) 4 μ ≤
        eLpNorm E 8 μ * eLpNorm D 8 μ +
          (1 + eLpNorm E 48 μ ^ 2) * eLpNorm F (ENNReal.ofReal (24 / 5)) μ := by
  have hE₈ : MemLp E (ENNReal.ofReal 8) μ := by
    simpa using MemLp.mono_exponent hE (by norm_num : (8 : ℝ≥0∞) ≤ 48)
  have hD' : MemLp D (ENNReal.ofReal 8) μ := by simpa using hD
  obtain ⟨hED, hEDb⟩ := reinsertion_load_mul
    (r := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE₈ hD'
  obtain ⟨hW, hWb⟩ := reinsertion_even_defect_factor_moment hE
  obtain ⟨hWF, hWFb⟩ := reinsertion_weighted_even_load_moment hF hW
  have hED' : MemLp (fun ω => E ω * D ω) 4 μ := by simpa using hED
  refine ⟨hED'.add hWF, (eLpNorm_add_le (f := fun ω => E ω * D ω)
    (g := fun ω => (1 + E ω ^ 2) * F ω) (by norm_num)).trans (add_le_add ?_ ?_)⟩
  · simpa only [ENNReal.ofReal_ofNat] using hEDb
  · exact hWFb.trans (mul_le_mul_left hWb _)

end SpontaneousStochasticity.Reinsert
