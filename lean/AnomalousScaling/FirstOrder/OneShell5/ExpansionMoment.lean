module

public import AnomalousScaling.Root.Algebra.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Ordinary moments from finite root expansions

For ordinary fourth moments we can integrate the same majorants as
for the root bound. To get an eighth moment of the good-event polynomial,
apply the fourth-moment estimate to its square.
-/

public section

open MeasureTheory
open AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- Hölder in the extended fourth moment. -/
private theorem eLpNorm_oneShell_mul_eight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ≥0∞} (hX : Measurable X) (hY : Measurable Y) :
    eLpNorm (fun ω ↦ X ω * Y ω) 4 μ ≤ eLpNorm X 8 μ * eLpNorm Y 8 μ := by
  change eLpNorm (X * Y) 4 μ ≤ _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (hX.mul hY).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hX.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hY.aestronglyMeasurable]
  simp only [Pi.mul_apply, enorm_eq_self, ENNReal.toReal_ofNat, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
  have he (z : ℝ≥0∞) : (z ^ (4 : ℝ)) ^ (2 : ℝ) = z ^ (8 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hX.pow_const (4 : ℝ)).aemeasurable (hY.pow_const (4 : ℝ)).aemeasurable
  simp only [Pi.mul_apply, he] at hh
  refine (ENNReal.rpow_le_rpow hh (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-- The index of a natural power of a finite expansion is finite. -/
noncomputable def oneShell_powerFintype (ι : Type*) [Fintype ι] (n : ℕ) :
    Fintype (Expansion.PowerIndex ι n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype ι)
  | succ n ih =>
    let : Fintype (Expansion.PowerIndex ι n) := ih
    exact inferInstanceAs (Fintype (Expansion.PowerIndex ι n × ι))

/-- Hölder for the fourth moment of a finite expansion whose pure factors
satisfy the profile bounds at order eight. -/
theorem oneShell_eLpNorm_four_le_expansion {Ω Atom ι : Type*} {m : MeasurableSpace Ω}
    [Fintype ι] {μ : @Measure Ω m} {outside : MeasurableSpace Ω} (hout : outside ≤ m)
    {ce : Ω → ℝ≥0∞} {err : Atom × ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (hY : Measurable[m] Y) (E : Expansion ι μ outside ce err Y) (CX : ℝ) (profile : ℕ → ℝ≥0∞)
    (hp : ∀ i, Measurable[m] ((E.index i).eval ce err))
    (hP : ∀ i, eLpNorm ((E.index i).eval ce err) 8 μ ≤ (E.index i).profile CX profile) :
    eLpNorm Y 4 μ ≤ E.norm CX profile 8 := by
  let : MeasurableSpace Ω := m
  unfold Expansion.norm
  let P (i : ι) := (E.index i).eval ce err
  have hc (i : ι) : Measurable[m] (E.coeff i) := (E.measurable_coeff i).mono hout le_rfl
  have hdom : ∀ᵐ ω ∂μ, ‖Y ω‖ₑ ≤ ‖(∑ i, E.coeff i * P i : Ω → ℝ≥0∞) ω‖ₑ := by
    filter_upwards [E.dominates] with ω hw
    simpa only [enorm_eq_self, Finset.sum_apply, Pi.mul_apply, tsum_fintype, P] using hw
  refine (eLpNorm_mono_enorm_ae hY.aestronglyMeasurable hdom).trans ?_
  refine (eLpNorm_sum_le (μ := μ) (p := 4) (by norm_num)).trans ?_
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := (eLpNorm_oneShell_mul_eight (hc i) (hp i)).trans
    (mul_le_mul_right (hP i) (eLpNorm (E.coeff i) 8 μ))
  exact h.trans_eq (mul_comm _ _)

/-- The square of an error polynomial can be used to control its ordinary
eighth moment with pure-factor bounds at order eight. -/
theorem oneShell_eLpNorm_eight_le_expansion {Ω Atom ι : Type*} {m : MeasurableSpace Ω}
    [Fintype ι] {μ : @Measure Ω m} {outside : MeasurableSpace Ω} (hout : outside ≤ m)
    {ce : Ω → ℝ≥0∞} {err : Atom × ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (hY : Measurable[m] Y) (E : Expansion ι μ outside ce err Y) (CX : ℝ) (profile : ℕ → ℝ≥0∞)
    (hp : ∀ i, Measurable[m] (((E.power 1).index i).eval ce err))
    (hP : ∀ i, eLpNorm (((E.power 1).index i).eval ce err) 8 μ ≤
      ((E.power 1).index i).profile CX profile) :
    eLpNorm Y 8 μ ≤ E.norm CX profile 16 := by
  let : MeasurableSpace Ω := m
  let : Fintype (Expansion.PowerIndex ι 1) := oneShell_powerFintype ι 1
  have hpY : Measurable[m] (fun ω ↦ Y ω ^ (2 : ℕ)) := hY.pow_const _
  have h := oneShell_eLpNorm_four_le_expansion hout hpY (E.power 1) CX profile hp hP
  have h₂ := E.norm_power_le hout CX profile (q := 8) (by norm_num) (by norm_num) 1
  norm_num at h₂
  have h3 := h.trans h₂
  have hPow (z : ℝ≥0∞) : (z ^ (2 : ℕ)) ^ (4 : ℝ) = z ^ (8 : ℝ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hEq : eLpNorm (fun ω ↦ Y ω ^ (2 : ℕ)) 4 μ = eLpNorm Y 8 μ ^ (2 : ℕ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hpY.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hY.aestronglyMeasurable]
    simp only [enorm_eq_self, ENNReal.toReal_ofNat, hPow]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hEq] at h3
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h3

/-- Ordinary integration of the remainder using the finite root
majorants for the good and exceptional terms. -/
theorem oneShell_eLpNorm_remainder_expansions {Ω Atom ι κ : Type*} {m : MeasurableSpace Ω}
    [Fintype ι] [Fintype κ] {μ : @Measure Ω m} {outside : MeasurableSpace Ω} (hout : outside ≤ m)
    {ce : Ω → ℝ≥0∞} {err : Atom × ℕ → Ω → ℝ≥0∞}
    {X U B R : Ω → ℝ≥0∞} {E : Set Ω} (hE : MeasurableSet[m] E) (a : ℝ≥0∞)
    (hX : Measurable[m] X) (hU : Measurable[m] U) (hB : Measurable[m] B) (hRm : Measurable[m] R)
    (hR : R ≤ᵐ[μ] fun z ↦ E.indicator (fun w ↦ a * (X w * U w)) z + B z)
    (EU : Expansion ι μ outside ce err U) (EB : Expansion κ μ outside ce err B)
    (CX : ℝ) (profile : ℕ → ℝ≥0∞)
    (hUm : ∀ i, Measurable[m] (((EU.power 1).index i).eval ce err))
    (hBm : ∀ j, Measurable[m] ((EB.index j).eval ce err))
    (hUn : ∀ i, eLpNorm (((EU.power 1).index i).eval ce err) 8 μ ≤
      ((EU.power 1).index i).profile CX profile)
    (hBn : ∀ j, eLpNorm ((EB.index j).eval ce err) 8 μ ≤ (EB.index j).profile CX profile) :
    eLpNorm R 4 μ ≤ a * eLpNorm X 8 μ * EU.norm CX profile 16 + EB.norm CX profile 8 := by
  let : MeasurableSpace Ω := m
  let F : Ω → ℝ≥0∞ := fun w ↦ a * (X w * U w)
  have hF : Measurable F := (hX.mul hU).const_mul a
  have hh : ∀ᵐ ω ∂μ, ‖R ω‖ₑ ≤ ‖(E.indicator F + B) ω‖ₑ := by
    exact hR.mono fun ω hw ↦ by simpa only [enorm_eq_self, Pi.add_apply] using hw
  refine ((eLpNorm_mono_enorm_ae hRm.aestronglyMeasurable hh).trans (eLpNorm_add_le (by norm_num))).trans
    (add_le_add ?_ (oneShell_eLpNorm_four_le_expansion hout hB EB CX profile hBm hBn))
  refine (eLpNorm_indicator_le _ hE).trans ?_
  have hsc : eLpNorm F 4 μ ≤ a * eLpNorm (fun w ↦ X w * U w) 4 μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 4 hF.aestronglyMeasurable
      (ae_of_all _ fun w ↦ by simp only [enorm_eq_self, F, le_rfl])
  refine hsc.trans ((mul_le_mul_right (eLpNorm_oneShell_mul_eight hX hU) a).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_right (oneShell_eLpNorm_eight_le_expansion hout hU EU CX profile hUm hUn) _


end AnomalousScaling.FirstOrder
