module

public import AnomalousScaling.Root.Algebra.Expansion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! # Finite maxima of root expansions

AZ Lemma 7.3(b), Section 07, lines 129–132 and 198–202.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root.Algebra.Expansion

noncomputable section

private theorem finiteMax_eLpNorm_le {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℕ} (hM : 1 ≤ M) {q : ℝ} (hq : 1 ≤ q)
    {F : Fin M → Ω → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) :
    eLpNorm (fun ω => ⨆ i, F i ω) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (Real.exp 1) *
        ⨆ i, eLpNorm (F i) (ENNReal.ofReal (max q (1 + Real.log M))) μ := by
  let s := max q (1 + Real.log M)
  have hs : 0 < s := zero_lt_one.trans_le (hq.trans (le_max_left ..))
  have hs0 : ENNReal.ofReal s ≠ 0 := by simp [hs]
  have hsup := Measurable.iSup hF
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let K := ⨆ i, ∫⁻ ω, F i ω ^ s ∂μ
  have hmoment : (∫⁻ ω, (⨆ i, F i ω) ^ s ∂μ) ≤ M * K := by
    calc
      _ ≤ ∫⁻ ω, ∑ i : Fin M, F i ω ^ s ∂μ := by
        apply lintegral_mono fun ω => ?_
        obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => F i ω)
        rw [← hi]
        exact Finset.single_le_sum (f := fun i => F i ω ^ s) (fun _ _ => zero_le)
          (Finset.mem_univ i)
      _ = ∑ i : Fin M, ∫⁻ ω, F i ω ^ s ∂μ :=
        lintegral_finsetSum _ fun i _ => (hF i).pow_const _
      _ ≤ M * K := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
            le_iSup (fun j => ∫⁻ ω, F j ω ^ s ∂μ) i) :
              ∑ i : Fin M, (∫⁻ ω, F i ω ^ s ∂μ) ≤ ∑ _ : Fin M, K)
  have hK : K ^ (1 / s) ≤ ⨆ i, eLpNorm (F i) (ENNReal.ofReal s) μ := by
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ∫⁻ ω, F i ω ^ s ∂μ)
    rw [show K = ∫⁻ ω, F i ω ^ s ∂μ from hi.symm]
    refine le_iSup_of_le i ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hs0 ENNReal.ofReal_ne_top
      (hF i).aestronglyMeasurable, ENNReal.toReal_ofReal hs.le]
    simp only [enorm_eq_self, le_refl]
  have hMreal : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have he : (M : ℝ≥0∞) ^ (1 / s) ≤ ENNReal.ofReal (Real.exp 1) := by
    rw [← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg (x := (M : ℝ)) (p := 1 / s) (by positivity)
        (by positivity), Real.rpow_def_of_pos (zero_lt_one.trans_le hMreal)]
    gcongr
    rw [mul_one_div, div_le_one hs]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_max_right ..)
  calc
    _ ≤ eLpNorm (fun ω => ⨆ i, F i ω) (ENNReal.ofReal s) μ :=
      eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (le_max_left ..))
    _ ≤ (M * K) ^ (1 / s) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hs0 ENNReal.ofReal_ne_top
        hsup.aestronglyMeasurable, ENNReal.toReal_ofReal hs.le]
      simpa only [enorm_eq_self] using ENNReal.rpow_le_rpow hmoment (by positivity : 0 ≤ 1 / s)
    _ ≤ _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      exact mul_le_mul' he hK

variable {Ω Atom ι : Type*} {m : MeasurableSpace Ω} [Countable ι] {μ : @Measure Ω m}
  {outside : MeasurableSpace Ω} {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞}

/-- A finite maximum with common indices replaces each coefficient by its maximum. -/
@[expose] def finiteMax {M : ℕ} {Y : Fin M → Ω → ℝ≥0∞}
    (E : ∀ j, Expansion ι μ outside countExp error (Y j)) (index : ι → PureIndex Atom)
    (hindex : ∀ j, (E j).index = index) :
    Expansion ι μ outside countExp error (fun ω => ⨆ j, Y j ω) where
  coeff i ω := ⨆ j, (E j).coeff i ω
  measurable_coeff i := Measurable.iSup fun j => (E j).measurable_coeff i
  index := index
  dominates := by
    have h := ae_all_iff.2 fun j => (E j).dominates
    filter_upwards [h] with ω hω
    refine iSup_le fun j => (hω j).trans (ENNReal.tsum_le_tsum fun i => ?_)
    rw [hindex j]
    exact mul_le_mul' (le_iSup (fun k => (E k).coeff i ω) j) le_rfl

theorem norm_finiteMax_le [hμ : @IsProbabilityMeasure Ω m μ] (hout : outside ≤ m)
    {M : ℕ} (hM : 1 ≤ M) {Y : Fin M → Ω → ℝ≥0∞}
    (E : ∀ j, Expansion ι μ outside countExp error (Y j)) (index : ι → PureIndex Atom)
    (hindex : ∀ j, (E j).index = index) (CX : ℝ) (radiusProfile : ℕ → ℝ≥0∞)
    {q : ℝ} (hq : 1 ≤ q) :
    (finiteMax E index hindex).norm CX radiusProfile (ENNReal.ofReal q) ≤
      ENNReal.ofReal (Real.exp 1) *
        ∑' i, (index i).profile CX radiusProfile *
          ⨆ j, eLpNorm ((E j).coeff i) (ENNReal.ofReal (max q (1 + Real.log M))) μ := by
  unfold norm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← mul_left_comm]
  exact mul_le_mul' le_rfl <| finiteMax_eLpNorm_le (m := m) (μ := μ) hM hq
    (fun j => ((E j).measurable_coeff i).mono hout le_rfl)

end
end AnomalousScaling.Root.Algebra.Expansion
