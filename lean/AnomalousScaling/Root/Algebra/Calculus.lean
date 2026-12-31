module

public import AnomalousScaling.Root.Algebra.Expansion
public import Mathlib.Basic.ENNReal.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Sums and products of root expansions

AZ Lemma 7.3(a), Section 07, lines 120–127 and 191–196. Products also apply
to the enlarged outside σ-algebras of the copies in line 185.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root.Algebra.Expansion

noncomputable section

private theorem eLpNorm_mul_le {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ≥0∞} {p q r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] (hr : 0 < r) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun ω => f ω * g ω) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  have hrp := ENNReal.HolderTriple.le p q r
  have hrq := ENNReal.HolderTriple.le q p r
  have hp0 := (hr.trans_le hrp).ne'
  have hq0 := (hr.trans_le hrq).ne'
  have hrt := (hrp.trans_lt hp.lt_top).ne
  have hpR := ENNReal.toReal_pos hp0 hp
  have hqR := ENNReal.toReal_pos hq0 hq
  have hrR := ENNReal.toReal_pos hr.ne' hrt
  have hadd := congrArg ENNReal.toReal (ENNReal.HolderTriple.inv_add_inv_eq_inv p q r)
  rw [ENNReal.toReal_add (by simpa) (by simpa),
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv] at hadd
  have hw : r.toReal / p.toReal + r.toReal / q.toReal = 1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, hadd, mul_inv_cancel₀ hrR.ne']
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    (hf.aemeasurable.pow_const p.toReal) (hg.aemeasurable.pow_const q.toReal)
    (div_nonneg hrR.le hpR.le) (div_nonneg hrR.le hqR.le) hw
  have he (x : ℝ≥0∞) (v : ℝ) (hv : v ≠ 0) : (x ^ v) ^ (r.toReal / v) = x ^ r.toReal := by
    rw [← ENNReal.rpow_mul, div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hv, mul_one]
  simp only [he _ _ hpR.ne', he _ _ hqR.ne'] at h
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun ω => f ω * g ω) hr.ne' hrt
      (hf.aemeasurable.mul hg.aemeasurable).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq hg]
  simp only [enorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hrR.le, one_div]
  refine (ENNReal.rpow_le_rpow h (inv_nonneg.mpr hrR.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hrR.le),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have hw' (v : ℝ) : r.toReal / v * r.toReal⁻¹ = v⁻¹ := by
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hrR.ne', one_mul]
  rw [hw', hw']

variable {Ω Atom ι κ : Type*} {m : MeasurableSpace Ω} [Countable ι] [Countable κ]
  {μ : @Measure Ω m} {outside outside' : MeasurableSpace Ω}
  {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {Y Z : Ω → ℝ≥0∞}

private theorem tsum_sum_eq {ι κ : Type*} {f : ι ⊕ κ → ℝ≥0∞} :
    ∑' i, f i = (∑' i, f (.inl i)) + ∑' j, f (.inr j) :=
  ENNReal.summable.tsum_sum ENNReal.summable

/-- Concatenation leaves each coefficient and index as it was. -/
@[expose] def add (E : Expansion ι μ outside countExp error Y)
    (F : Expansion κ μ outside countExp error Z) :
    Expansion (ι ⊕ κ) μ outside countExp error (fun ω => Y ω + Z ω) where
  coeff := Sum.elim E.coeff F.coeff
  measurable_coeff := Sum.rec E.measurable_coeff F.measurable_coeff
  index := Sum.elim E.index F.index
  dominates := by
    filter_upwards [E.dominates, F.dominates] with ω hY hZ
    rw [tsum_sum_eq]
    exact add_le_add hY hZ

theorem norm_add (E : Expansion ι μ outside countExp error Y)
    (F : Expansion κ μ outside countExp error Z) (CX : ℝ)
    (radiusProfile : ℕ → ℝ≥0∞) (q : ℝ≥0∞) :
    (E.add F).norm CX radiusProfile q = E.norm CX radiusProfile q + F.norm CX radiusProfile q :=
  tsum_sum_eq

theorem admissible_add (E : Expansion ι μ outside countExp error Y)
    (F : Expansion κ μ outside countExp error Z) {D aStar : ℕ}
    (hE : ∀ i, (E.index i).Admissible D aStar) (hF : ∀ j, (F.index j).Admissible D aStar) :
    ∀ k, ((E.add F).index k).Admissible D aStar :=
  Sum.rec hE hF

private theorem tsum_prod_mul {ι κ : Type*} {f : ι → ℝ≥0∞} {g : κ → ℝ≥0∞} :
    ∑' p : ι × κ, f p.1 * g p.2 = (∑' i, f i) * ∑' j, g j := by
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]

/-- Pair the coefficients and append the pure indices. The outside may contain
both coefficient σ-algebras, in particular when upper shells are copied. -/
@[expose] def mul (E : Expansion ι μ outside countExp error Y)
    (F : Expansion κ μ outside' countExp error Z) {combined : MeasurableSpace Ω}
    (hE : outside ≤ combined) (hF : outside' ≤ combined) :
    Expansion (ι × κ) μ combined countExp error (fun ω => Y ω * Z ω) where
  coeff p ω := E.coeff p.1 ω * F.coeff p.2 ω
  measurable_coeff p :=
    ((E.measurable_coeff p.1).mono hE le_rfl).mul ((F.measurable_coeff p.2).mono hF le_rfl)
  index p := (E.index p.1).append (F.index p.2)
  dominates := by
    filter_upwards [E.dominates, F.dominates] with ω hY hZ
    refine (mul_le_mul' hY hZ).trans_eq ?_
    rw [← tsum_prod_mul]
    congr 1
    funext p
    rw [PureIndex.eval_append]
    ac_rfl

theorem admissible_mul (E : Expansion ι μ outside countExp error Y)
    (F : Expansion κ μ outside' countExp error Z) {combined : MeasurableSpace Ω}
    (hE : outside ≤ combined) (hF : outside' ≤ combined) {D aStar : ℕ}
    {i : ι} {j : κ}
    (hdeg : (E.index i).factors.length + (F.index j).factors.length ≤ D)
    (hrate : (E.index i).rate + (F.index j).rate ≤ aStar)
    (hrE : ∀ k ∈ (E.index i).factors, k.2 = 0)
    (hrF : ∀ k ∈ (F.index j).factors, k.2 = 0) :
    ((E.mul F hE hF).index (i, j)).Admissible D aStar :=
  PureIndex.admissible_append hdeg hrate hrE hrF

theorem norm_mul_le_of_holder (E : Expansion ι μ outside countExp error Y)
    (F : Expansion κ μ outside' countExp error Z) {combined : MeasurableSpace Ω}
    (hE : outside ≤ combined) (hF : outside' ≤ combined) (hc : combined ≤ m)
    (CX : ℝ) (radiusProfile : ℕ → ℝ≥0∞) {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hr : 0 < r) (hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    (E.mul F hE hF).norm CX radiusProfile r ≤
      E.norm CX radiusProfile p * F.norm CX radiusProfile q := by
  unfold norm
  rw [← tsum_prod_mul]
  refine ENNReal.tsum_le_tsum fun i => ?_
  change (E.index i.1 |>.append (F.index i.2)).profile CX radiusProfile *
    eLpNorm (fun ω => E.coeff i.1 ω * F.coeff i.2 ω) r μ ≤ _
  rw [mul_mul_mul_comm]
  exact mul_le_mul' (PureIndex.profile_append_le ..)
    (eLpNorm_mul_le (m := m) hr hp hq ((E.measurable_coeff i.1).mono (hE.trans hc) le_rfl).aestronglyMeasurable
      ((F.measurable_coeff i.2).mono (hF.trans hc) le_rfl).aestronglyMeasurable)

private theorem holder_mul (u v q : ℝ≥0∞) [ENNReal.HolderConjugate u v]
    (hq0 : q ≠ 0) (hqt : q ≠ ⊤) :
    ENNReal.HolderTriple (u * q) (v * q) q where
  inv_add_inv_eq_inv := by
    rw [ENNReal.mul_inv (.inr hqt) (.inr hq0), ENNReal.mul_inv (.inr hqt) (.inr hq0),
      ← add_mul, ENNReal.HolderTriple.inv_add_inv_eq_inv u v 1, inv_one, one_mul]

theorem norm_mul_le (E : Expansion ι μ outside countExp error Y)
    (F : Expansion κ μ outside' countExp error Z) {combined : MeasurableSpace Ω}
    (hE : outside ≤ combined) (hF : outside' ≤ combined) (hc : combined ≤ m)
    (CX : ℝ) (radiusProfile : ℕ → ℝ≥0∞) {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤) :
    (E.mul F hE hF).norm CX radiusProfile q ≤
      E.norm CX radiusProfile (2 * q) * F.norm CX radiusProfile (2 * q) := by
  let := holder_mul 2 2 q (ne_of_gt (zero_lt_one.trans_le hq)) hqt
  exact E.norm_mul_le_of_holder F hE hF hc CX radiusProfile
    (zero_lt_one.trans_le hq) (ENNReal.mul_ne_top (by norm_num) hqt)
    (ENNReal.mul_ne_top (by norm_num) hqt)

/-- Multiplication by a nonnegative outside-measurable factor leaves the pure indices unchanged. -/
@[expose] def mulOutside (E : Expansion ι μ outside countExp error Y)
    (hZ : Measurable[outside] Z) :
    Expansion ι μ outside countExp error (fun ω => Z ω * Y ω) where
  coeff i ω := Z ω * E.coeff i ω
  measurable_coeff i := hZ.mul (E.measurable_coeff i)
  index := E.index
  dominates := by
    filter_upwards [E.dominates] with ω hω
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hω

theorem norm_mulOutside_le (E : Expansion ι μ outside countExp error Y)
    (hZ : Measurable[outside] Z) (hout : outside ≤ m) (CX : ℝ)
    (radiusProfile : ℕ → ℝ≥0∞) {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hr : 0 < r) (hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    (E.mulOutside hZ).norm CX radiusProfile r ≤
      eLpNorm Z p μ * E.norm CX radiusProfile q := by
  unfold norm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  change _ * eLpNorm (fun ω => Z ω * E.coeff i ω) r μ ≤ _
  rw [← mul_left_comm]
  exact mul_le_mul' le_rfl <| eLpNorm_mul_le (m := m) hr hp hq (hZ.mono hout le_rfl).aestronglyMeasurable
    ((E.measurable_coeff i).mono hout le_rfl).aestronglyMeasurable

/-- A deterministic multiplier scales the expansion bound at the same order. -/
theorem norm_mulOutside_const_le (E : Expansion ι μ outside countExp error Y)
    (hout : outside ≤ m) (c : ℝ≥0∞) (CX : ℝ)
    (radiusProfile : ℕ → ℝ≥0∞) (q : ℝ≥0∞) :
    (E.mulOutside (Z := fun _ => c) measurable_const).norm CX radiusProfile q ≤
      c * E.norm CX radiusProfile q := by
  unfold norm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  change _ * eLpNorm (fun ω => c * E.coeff i ω) q μ ≤ _
  rw [← mul_left_comm]
  apply mul_le_mul' le_rfl
  have hm : @Measurable Ω ℝ≥0∞ m _ (fun ω => c * E.coeff i ω) :=
    ((E.measurable_coeff i).mono hout le_rfl).const_mul c
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q hm.aestronglyMeasurable
    (ae_of_all μ fun ω => by simp only [enorm_eq_self, le_refl])

/-- Tuples of summation indices for the product of `n + 1` copies. -/
@[expose] def PowerIndex (ι : Type*) : ℕ → Type _
  | 0 => ι
  | n + 1 => PowerIndex ι n × ι

instance {ι : Type*} [Countable ι] (n : ℕ) : Countable (PowerIndex ι n) := by
  induction n with
  | zero => exact ‹Countable ι›
  | succ n ih =>
    change Countable (PowerIndex ι n × ι)
    infer_instance

/-- Pair successive copies to expand the positive integer power `Y ^ (n + 1)`. -/
@[expose] def power (E : Expansion ι μ outside countExp error Y) (n : ℕ) :
    Expansion (PowerIndex ι n) μ outside countExp error (fun ω => Y ω ^ (n + 1)) := by
  induction n with
  | zero =>
    refine ⟨E.coeff, E.measurable_coeff, E.index, ?_⟩
    filter_upwards [E.dominates] with ω hω
    rw [show 0 + 1 = 1 from rfl, pow_one]
    exact hω
  | succ n prev =>
    let step := prev.mul E le_rfl le_rfl
    refine ⟨step.coeff, step.measurable_coeff, step.index, ?_⟩
    filter_upwards [step.dominates] with ω hω
    rw [pow_succ _ (n + 1)]
    exact hω

theorem admissible_power (E : Expansion ι μ outside countExp error Y) {D aStar : ℕ}
    (hE : ∀ i, (E.index i).Admissible D aStar) (n : ℕ) :
    ∀ i, ((E.power n).index i).Admissible ((n + 1) * D) ((n + 1) * aStar) := by
  induction n with
  | zero =>
    intro i
    change (E.index i).Admissible ((0 + 1) * D) ((0 + 1) * aStar)
    simpa only [Nat.zero_add, one_mul] using hE i
  | succ n ih =>
    intro i
    let j : PowerIndex ι n × ι := i
    obtain ⟨hd₁, ha₁, hr₁⟩ := ih j.1
    obtain ⟨hd₂, ha₂, hr₂⟩ := hE j.2
    exact (E.power n).admissible_mul E le_rfl le_rfl
      (by rw [Nat.succ_mul]; exact add_le_add hd₁ hd₂)
      (by rw [Nat.succ_mul]; exact add_le_add ha₁ ha₂) hr₁ hr₂

private theorem norm_power_le_at (E : Expansion ι μ outside countExp error Y)
    (hout : outside ≤ m) (CX : ℝ) (radiusProfile : ℕ → ℝ≥0∞)
    {s : ℝ≥0∞} (hs : 0 < s) (hst : s ≠ ⊤) (n : ℕ) :
    (E.power n).norm CX radiusProfile (s / (↑n + 1)) ≤ E.norm CX radiusProfile s ^ (n + 1) := by
  induction n with
  | zero =>
    change E.norm CX radiusProfile (s / ((↑(0 : ℕ) : ℝ≥0∞) + 1)) ≤
      E.norm CX radiusProfile s ^ (0 + 1)
    simp
  | succ n ih =>
    have hfin : (↑n + 1 : ℝ≥0∞) ≠ ⊤ := by finiteness
    have hfin' : (↑(n + 1) + 1 : ℝ≥0∞) ≠ ⊤ := by finiteness
    have hpos : (0 : ℝ≥0∞) < ↑n + 1 := by positivity
    have hpos' : (0 : ℝ≥0∞) < ↑(n + 1) + 1 := by positivity
    let h : ENNReal.HolderTriple (s / (↑n + 1)) s (s / (↑(n + 1) + 1)) :=
      ⟨by
        rw [ENNReal.inv_div (.inl hfin) (.inl hpos.ne'),
          ENNReal.inv_div (.inl hfin') (.inl hpos'.ne')]
        simp only [ENNReal.div_eq_inv_mul, Nat.cast_add, Nat.cast_one]
        conv_lhs => rhs; rw [← mul_one s⁻¹]
        rw [← mul_add]⟩
    change (((E.power n).mul E le_rfl le_rfl).norm CX radiusProfile _) ≤ _
    rw [pow_succ _ (n + 1)]
    exact ((E.power n).norm_mul_le_of_holder E le_rfl le_rfl hout CX radiusProfile
      (ENNReal.div_pos hs.ne' hfin') (ENNReal.div_ne_top hst hpos.ne') hst).trans
      (mul_le_mul' ih le_rfl)

theorem norm_power_le (E : Expansion ι μ outside countExp error Y)
    (hout : outside ≤ m) (CX : ℝ) (radiusProfile : ℕ → ℝ≥0∞)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤) (n : ℕ) :
    (E.power n).norm CX radiusProfile q ≤ E.norm CX radiusProfile ((↑n + 1) * q) ^ (n + 1) := by
  have hn : (↑n + 1 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hn0 : (↑n + 1 : ℝ≥0∞) ≠ 0 := by positivity
  have h := E.norm_power_le_at hout CX radiusProfile
    (ENNReal.mul_pos hn0 (zero_lt_one.trans_le hq).ne') (ENNReal.mul_ne_top hn hqt) n
  have he : (↑n + 1 : ℝ≥0∞) * q / (↑n + 1) = q := by
    rw [mul_comm, ENNReal.mul_div_cancel_right hn0 hn]
  rwa [he] at h

end
end AnomalousScaling.Root.Algebra.Expansion
