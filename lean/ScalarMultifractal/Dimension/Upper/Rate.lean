module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Exponential rates: from blocks to all depths, and from means to almost every realization

Source: *The multifractal structure*, `sections/05-dimension.tex:288-298`. A nonincreasing sequence with an
exponential bound at the multiples of a block length has the same rate at every index; a sequence of nonnegative
random variables whose means have an exponential rate has almost surely the same upper rate (Markov's inequality and
the Borel–Cantelli lemma). -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ScalarMultifractal.Dimension.Upper

/-- **From blocks to all depths**: a nonincreasing sequence with the bound of (e.dm.frac.nu) at the indices `K T`,
`K ≥ 10`, decays at the rate `β` at every index, if `β T log 3` is at most both rates per block. -/
theorem le_rpow_of_blocks {a : ℕ → ℝ≥0∞} (ha : Antitone a) {T : ℕ} (hT : 0 < T) {A B β r s : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hβ : 0 ≤ β) (hr : β * T * Real.log 3 ≤ r) (hs : β * T * Real.log 3 ≤ s)
    (h0 : a 0 ≤ ENNReal.ofReal B)
    (h : ∀ K : ℕ, 10 ≤ K → a (K * T) ≤
      ENNReal.ofReal (A * (2 * Real.exp (-(r * ((K : ℝ) - 2))) + 16 * Real.exp (-(s * K))))) (k : ℕ) :
    a k ≤ ENNReal.ofReal ((18 * A + B) * Real.exp (10 * (β * T * Real.log 3)) * (3 : ℝ) ^ (-(β * k))) := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set R : ℝ := β * T * Real.log 3
  have hR : 0 ≤ R := by positivity
  -- the index `k` lies in the block `K`
  set K := k / T
  have hk1 : K * T ≤ k := Nat.div_mul_le_self k T
  have hk2 : k ≤ (K + 1) * T := by
    have := Nat.lt_div_mul_add (a := k) hT
    rw [add_mul, one_mul]
    exact this.le
  have hdec : Real.exp (-(R * (K + 1))) ≤ (3 : ℝ) ^ (-(β * k)) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
    have hk2' : (k : ℝ) ≤ (K + 1) * T := by exact_mod_cast hk2
    have := mul_le_mul_of_nonneg_left hk2' (mul_nonneg hβ hl.le)
    calc -(R * (K + 1)) = -(β * Real.log 3 * ((K + 1) * T)) := by ring
      _ ≤ -(β * Real.log 3 * k) := neg_le_neg this
      _ = _ := by ring
  have h3 : 0 < (3 : ℝ) ^ (-(β * k)) := by positivity
  rcases lt_or_ge K 10 with hK | hK
  · refine (ha (Nat.zero_le k)).trans (h0.trans (ENNReal.ofReal_le_ofReal ?_))
    have h1 : Real.exp (-(10 * R)) ≤ (3 : ℝ) ^ (-(β * k)) := by
      refine le_trans (Real.exp_le_exp.2 ?_) hdec
      have : (K : ℝ) + 1 ≤ 10 := by exact_mod_cast hK
      nlinarith
    calc B = B * (Real.exp (10 * R) * Real.exp (-(10 * R))) := by rw [← Real.exp_add]; simp
      _ ≤ B * (Real.exp (10 * R) * (3 : ℝ) ^ (-(β * k))) := by gcongr
      _ ≤ (18 * A + B) * (Real.exp (10 * R) * (3 : ℝ) ^ (-(β * k))) := by gcongr; linarith
      _ = _ := by ring
  · refine (ha hk1).trans ((h K hK).trans (ENNReal.ofReal_le_ofReal ?_))
    have hK' : (10 : ℝ) ≤ K := by exact_mod_cast hK
    have hsplit : Real.exp (-(R * (K - 2))) ≤ Real.exp (10 * R) * (3 : ℝ) ^ (-(β * k)) := by
      calc _ ≤ Real.exp (10 * R) * Real.exp (-(R * (K + 1))) := by
            rw [← Real.exp_add, Real.exp_le_exp]
            nlinarith
        _ ≤ _ := by gcongr
    have h1 : Real.exp (-(r * ((K : ℝ) - 2))) ≤ Real.exp (-(R * (K - 2))) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hr (by linarith)))
    have h2 : Real.exp (-(s * K)) ≤ Real.exp (-(R * (K - 2))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      nlinarith [mul_le_mul_of_nonneg_right hs (show (0 : ℝ) ≤ K by linarith)]
    calc _ ≤ A * (2 * (Real.exp (10 * R) * (3 : ℝ) ^ (-(β * k))) + 16 * (Real.exp (10 * R) * (3 : ℝ) ^ (-(β * k)))) := by
          gcongr
          · exact h1.trans hsplit
          · exact h2.trans hsplit
      _ = 18 * A * (Real.exp (10 * R) * (3 : ℝ) ^ (-(β * k))) := by ring
      _ ≤ (18 * A + B) * (Real.exp (10 * R) * (3 : ℝ) ^ (-(β * k))) := by gcongr; linarith
      _ = _ := by ring

/-- **From means to almost every realization**: an exponential rate of the means is almost surely an upper bound for
the rate of the variables. -/
theorem ae_eventually_le_rpow_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : ℕ → Ω → ℝ≥0∞}
    (hF : ∀ k, AEMeasurable (F k) P) {C s n : ℝ}
    (h : ∀ k : ℕ, ∫⁻ ω, F k ω ∂P ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (s * (n + k)))) :
    ∀ᵐ ω ∂P, ∀ u : ℝ, 0 < u → ∀ᶠ k : ℕ in atTop, F k ω ≤ ENNReal.ofReal ((3 : ℝ) ^ ((s + u) * (n + k))) := by
  have h30 : (0 : ℝ) < 3 := by norm_num
  have H (j : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, F k ω ≤ ENNReal.ofReal ((3 : ℝ) ^ ((s + 1 / ((j : ℝ) + 1)) * (n + k))) := by
    set u : ℝ := 1 / ((j : ℝ) + 1)
    have hu : 0 < u := by positivity
    let w (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-((s + u) * (n + k))))
    have hw (k : ℕ) : w k ≠ ⊤ := ENNReal.ofReal_ne_top
    have hsum : ∫⁻ ω, ∑' k, F k ω * w k ∂P ≠ ⊤ := by
      rw [lintegral_tsum fun k ↦ (hF k).mul_const _]
      have hs : Summable fun k : ℕ ↦ C * (3 : ℝ) ^ (-(u * n)) * ((3 : ℝ) ^ (-u)) ^ k :=
        (summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).mul_left _
      refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun k ↦ ?_)
      rw [lintegral_mul_const' _ _ (hw k)]
      refine (mul_le_mul_left (h k) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul' (by positivity), mul_assoc, mul_assoc, ← Real.rpow_add h30, ← Real.rpow_natCast,
        ← Real.rpow_mul h30.le, ← Real.rpow_add h30]
      congr 3
      ring
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k ↦ (hF k).mul_const _) hsum] with ω hω
    filter_upwards [(ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne).eventually (ge_mem_nhds one_pos)] with k hk
    have hp : (0 : ℝ) < 3 ^ ((s + u) * (n + k)) := by positivity
    have hw' : w k = (ENNReal.ofReal ((3 : ℝ) ^ ((s + u) * (n + k))))⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos hp, ← Real.rpow_neg h30.le]
    rw [hw', ← div_eq_mul_inv] at hk
    simpa using (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top).1 hk
  filter_upwards [ae_all_iff.2 H] with ω hω u hu
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hu
  filter_upwards [hω j, eventually_ge_atTop ⌈-n⌉₊] with k hk hkn
  have hkn' : 0 ≤ n + k := by linarith [(Nat.le_ceil (-n)).trans (Nat.cast_le.2 hkn)]
  refine hk.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_))
  gcongr

/-- An eventual bound with every rate larger than `s` bounds the upper limit of the logarithmic rate by `s`. -/
theorem limsup_log_mul_inv_le {f : ℕ → ℝ≥0∞} {s n : ℝ}
    (h : ∀ u : ℝ, 0 < u → ∀ᶠ k : ℕ in atTop, f k ≤ ENNReal.ofReal ((3 : ℝ) ^ ((s + u) * (n + k)))) :
    limsup (fun k : ℕ ↦ ENNReal.log (f k) * ((((n + k) * Real.log 3)⁻¹ : ℝ) : EReal)) atTop ≤ (s : EReal) := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨t, ht, htc⟩ := EReal.exists_between_coe_real hc
  refine le_trans (limsup_le_of_le (h := ?_)) htc.le
  have hu : 0 < t - s := sub_pos.2 (EReal.coe_lt_coe_iff.1 ht)
  filter_upwards [h _ hu, eventually_gt_atTop ⌈-n⌉₊] with k hk hkn
  have hkn' : 0 < n + k := by linarith [(Nat.le_ceil (-n)).trans_lt (Nat.cast_lt.2 hkn)]
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : ENNReal.log (f k) ≤ ((t * (n + k) * Real.log 3 : ℝ) : EReal) := by
    refine (ENNReal.log_le_log hk).trans_eq ?_
    rw [ENNReal.log_ofReal_of_pos (by positivity), Real.log_rpow (by norm_num), add_sub_cancel]
  refine (mul_le_mul_of_nonneg_right h1 (EReal.coe_nonneg.2 (by positivity))).trans_eq ?_
  rw [← EReal.coe_mul]
  congr 1
  field_simp

/-- A bound `C 3^{s(n + k)}` bounds the upper limit of the logarithmic rate by `s`. -/
theorem limsup_log_mul_inv_le_of_forall_le {f : ℕ → ℝ≥0∞} {C s n : ℝ}
    (h : ∀ k : ℕ, f k ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (s * (n + k)))) :
    limsup (fun k : ℕ ↦ ENNReal.log (f k) * ((((n + k) * Real.log 3)⁻¹ : ℝ) : EReal)) atTop ≤ (s : EReal) := by
  refine limsup_log_mul_inv_le fun u hu ↦ ?_
  have hT : Tendsto (fun k : ℕ ↦ (3 : ℝ) ^ (u * (n + k))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
      ((tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).const_mul_atTop hu)
  filter_upwards [hT.eventually_ge_atTop C] with k hk
  refine (h k).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [add_mul, Real.rpow_add (by norm_num), mul_comm]
  gcongr

end ScalarMultifractal.Dimension.Upper
