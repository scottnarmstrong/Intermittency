module

public import QuenchedIntermittency.Frozen.Defs.upperLogRate
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
import QuenchedIntermittency.Ext.Upd.Mixing.Lower
import QuenchedIntermittency.Ext.Upd.Mixing.Moments
import QuenchedIntermittency.Ext.Upd.Mixing.LogRates
import QuenchedIntermittency.Ext.Upd.Mixing.Order
import QuenchedIntermittency.Ext.Upd.Mixing.Range
import IntermittentField.Exponents.Conventions.Frob.Pos
import IntermittentField.Exponents.Existence.UnitVec
import Mathlib.Analysis.Convex.Continuous

/-! Theorem 3.14, on the positive-viscosity upper rates. -/

public section

open MeasureTheory Filter Topology Set Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

private theorem upper_rate_ae (M : ABKModel d) (hrot : IsRotationInvariant M)
    (n : ℤ) (e : Vec d) (he : vecNorm e = 1) {p a : ℝ} (hp : 2 ≤ p)
    (ha : upperLogRate (fun k ↦ structureFn M e p (n + 2 + k) n (by omega)) ≤ (a : EReal)) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, vecNorm ξ = 1 →
      upperLogRate (fun k ↦ ENNReal.ofReal (spatialAvg M p (n + 2 + k) n (by omega) ξ ω)) ≤
        (a : EReal) := by
  let : NeZero d := neZero_of_model M
  let Z (k : ℕ) (ω : ℤ → ShellField d) := ENNReal.ofReal (cellAvg (cellIndex d n (n + 2 + k - 2))
    fun y ↦ MatrixChaos.frobNorm (cellMatrix M.nu_pos (l := n + 2 + k) (n := n)
      (by omega) (z := 0) (z' := y) (by simp) ω) ^ p)
  have hZ (k : ℕ) := qmix_frobenius_envelope M hrot hp (m := n + 2 + k) (n := n) (by omega) he
  have hmeas (k : ℕ) : AEMeasurable (fun ω ↦ (Z k ω).toReal) M.P.toMeasure :=
    (ENNReal.measurable_toReal.comp (hZ k).1).aemeasurable
  have hEq (k : ℕ) (ω : ℤ → ShellField d) : ENNReal.ofReal (Z k ω).toReal = Z k ω :=
    ENNReal.ofReal_toReal ENNReal.ofReal_ne_top
  have hae := qmix_ae_upperLogRate_le M.P.toMeasure hmeas (C := (d : ℝ) ^ (p / 2))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) ha (fun k ↦ by
      simp only [hEq]
      exact (hZ k).2.2)
  filter_upwards [hae] with ω hω ξ hξ
  exact hω _ (Eventually.of_forall fun k ↦ (hEq k ω).symm ▸
    ENNReal.ofReal_le_ofReal ((hZ k).2.1 ω ξ hξ))

private theorem annealed_direction_independent (M : ABKModel d) (hrot : IsRotationInvariant M)
    (n : ℤ) {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p a a' : ℝ} (hp : 2 ≤ p)
    (ha : upperLogRate (fun k ↦ structureFn M e p (n + 2 + k) n (by omega)) = (a : EReal))
    (ha' : upperLogRate (fun k ↦ structureFn M e' p (n + 2 + k) n (by omega)) = (a' : EReal)) :
    a = a' := by
  let : NeZero d := neZero_of_model M
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hC : 0 < (d : ℝ) ^ (p / 2) := Real.rpow_pos_of_pos hdpos _
  have aux (v w : Vec d) (hv : vecNorm v = 1) (hw : vecNorm w = 1) {b : ℝ}
      (hb : upperLogRate (fun k ↦ structureFn M v p (n + 2 + k) n (by omega)) ≤ (b : EReal)) :
      upperLogRate (fun k ↦ structureFn M w p (n + 2 + k) n (by omega)) ≤ (b : EReal) :=
    qmix_upperLogRate_le_of_const_mul hC hb (Eventually.of_forall fun k ↦
      let h := exconv_frob M hrot hv hw hp (m := n + 2 + k) (n := n) (by omega)
      h.1.trans h.2)
  exact le_antisymm (EReal.coe_le_coe_iff.1 (ha ▸ aux e' e he' he ha'.le))
    (EReal.coe_le_coe_iff.1 (ha' ▸ aux e e' he he' ha.le))

private theorem rate_finite {a : EReal} {p : ℝ} (h : 0 ≤ a ∧ a ≤ (p : EReal)) :
    a ≠ ⊤ ∧ a ≠ ⊥ :=
  ⟨(h.2.trans_lt (EReal.coe_lt_top p)).ne, ((EReal.bot_lt_coe 0).trans_le h.1).ne'⟩

private theorem all_orders_equal {L : ℝ}
    {S T : ℝ → ℕ → ℝ≥0∞}
    (hfin : ∀ p ∈ Icc 2 L, 0 ≤ upperLogRate (S p) ∧ upperLogRate (S p) ≤ (p : EReal))
    (hhold : ∀ p ∈ Icc 2 L, ∀ q ∈ Icc 2 L, ∀ t : ℝ, 0 < t → t < 1 → ∀ k,
      S (t * p + (1 - t) * q) k ≤ S p k ^ t * S q k ^ (1 - t))
    (hpow : ∀ p ∈ Icc 2 L, ∀ q ∈ Icc 2 L, p ≤ q → ∀ k, T p k ≤ T q k ^ (p / q))
    (h2 : upperLogRate (T 2) = upperLogRate (S 2))
    (hL' : upperLogRate (T L) = upperLogRate (S L))
    (hrat : ∀ r : ℚ, (r : ℝ) ∈ Icc 2 L → upperLogRate (T r) = upperLogRate (S r)) :
    ∀ p ∈ Icc 2 L, upperLogRate (T p) = upperLogRate (S p) := by
  intro p hp
  rcases hp.1.eq_or_lt with rfl | hp2
  · exact h2
  rcases hp.2.eq_or_lt with rfl | hpL
  · exact hL'
  let A (q : ℝ) := (upperLogRate (S q)).toReal
  let B (q : ℝ) := ((q⁻¹ : ℝ) : EReal) * upperLogRate (T q)
  have hA (q : ℝ) (hq : q ∈ Icc 2 L) : ((A q : ℝ) : EReal) = upperLogRate (S q) :=
    EReal.coe_toReal (rate_finite (hfin q hq)).1 (rate_finite (hfin q hq)).2
  have hcont := (qmix_convex_upperLogRate (fun q hq ↦ rate_finite (hfin q hq)) hhold).continuousOn_interior
  rw [interior_Icc] at hcont
  have hcont' : ContinuousOn (fun q ↦ q⁻¹ * A q) (Ioo 2 L) :=
    (continuousOn_id.inv₀ (fun q hq ↦ (zero_lt_two.trans hq.1).ne')).mul hcont
  have hB : MonotoneOn B (Icc 2 L) :=
    qmix_normalizedRate_mono (fun q hq ↦ zero_lt_two.trans_le hq.1) hpow
  have hr := qmix_rate_eq_of_rat hcont' hB
    (by intro r hq; dsimp only [B]; rw [hrat r hq, ← hA _ hq, EReal.coe_mul])
    ⟨hp2, hpL⟩
  have hp0 : 0 < p := zero_lt_two.trans hp2
  rw [show B p = ((p⁻¹ : ℝ) : EReal) * upperLogRate (T p) from rfl, EReal.coe_mul, hA _ hp] at hr
  have hcancel := congrArg (fun q : EReal ↦ (p : EReal) * q) hr
  simpa only [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hp0.ne', EReal.coe_one, one_mul] using hcancel

private theorem ae_all_orders_equal (M : ABKModel d) (hrot : IsRotationInvariant M)
    (n : ℤ) (e : Vec d) (he : vecNorm e = 1) {L : ℝ} (hL : 2 ≤ L)
    (hfin : ∀ p : ℝ, 2 ≤ p → p ≤ L →
      let a := upperLogRate (fun k ↦ structureFn M e p (n + 2 + k) n (by omega))
      0 ≤ a ∧ a ≤ (p : EReal))
    (hlower : ∀ p : ℝ, 2 ≤ p → p ≤ L →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, vecNorm ξ = 1 →
        upperLogRate (fun k ↦ structureFn M e p (n + 2 + k) n (by omega)) ≤
          upperLogRate (fun k ↦ ENNReal.ofReal (spatialAvg M p (n + 2 + k) n (by omega) ξ ω))) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, vecNorm ξ = 1 →
      ∀ p : ℝ, 2 ≤ p → p ≤ L →
        upperLogRate (fun k ↦ ENNReal.ofReal (spatialAvg M p (n + 2 + k) n (by omega) ξ ω)) =
          upperLogRate (fun k ↦ structureFn M e p (n + 2 + k) n (by omega)) := by
  let S (p : ℝ) (k : ℕ) := structureFn M e p (n + 2 + k) n (by omega)
  let T (ω : ℤ → ShellField d) (ξ : Vec d) (p : ℝ) (k : ℕ) :=
    ENNReal.ofReal (spatialAvg M p (n + 2 + k) n (by omega) ξ ω)
  have hfix (p : ℝ) (hp : p ∈ Icc 2 L) :
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, vecNorm ξ = 1 →
        upperLogRate (T ω ξ p) = upperLogRate (S p) := by
    have h := rate_finite (hfin p hp.1 hp.2)
    have hA : ((upperLogRate (S p)).toReal : EReal) = upperLogRate (S p) :=
      EReal.coe_toReal h.1 h.2
    have hu := upper_rate_ae M hrot n e he hp.1 hA.symm.le
    filter_upwards [hu, hlower p hp.1 hp.2] with ω hω hl ξ hξ
    exact (hω ξ hξ |>.trans hA.le).antisymm (hl ξ hξ)
  have hR : ∀ᵐ ω ∂M.P.toMeasure, ∀ r : ℚ, (r : ℝ) ∈ Icc 2 L →
      ∀ ξ : Vec d, vecNorm ξ = 1 → upperLogRate (T ω ξ r) = upperLogRate (S r) := by
    rw [ae_all_iff]
    intro r
    by_cases hr : (r : ℝ) ∈ Icc 2 L
    · exact (hfix r hr).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ False.elim (hr h)
  filter_upwards [hfix 2 ⟨le_rfl, hL⟩, hfix L ⟨hL, le_rfl⟩, hR] with ω h2 hL' hr ξ hξ p hp hpL
  refine all_orders_equal (S := S) (T := T ω ξ) (fun q hq ↦ hfin q hq.1 hq.2) ?_ ?_
    (h2 ξ hξ) (hL' ξ hξ) (fun r hq ↦ hr r hq ξ hξ) p ⟨hp, hpL⟩
  · intro r hr s hs t h0 h1 k
    exact (qmix_structureFn_order M e (m := n + 2 + k) (n := n) (by omega)
      (zero_lt_two.trans_le hr.1) (zero_lt_two.trans_le hs.1)).1 t h0 h1
  · intro r hr s _ hrs k
    exact qmix_spatialAvg_order M ξ ω (m := n + 2 + k) (n := n) (by omega)
      (zero_lt_two.trans_le hr.1) hrs

/-- Theorem 3.14, the positive-viscosity clause of the joint statement of Theorems 3.13–3.15. The
order coefficient may be chosen below the supplied upper bound, and the threshold is at most the
joint threshold chosen for the other clauses. -/
theorem quenched_upper_rates_positive_viscosity (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γA : ℝ) (hγA : 0 < γA)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ cflat : ℝ, 0 < cflat → cflat ≤ c →
      ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ₂ : ℝ, 0 < γ₂ ∧ γ₂ ≤ γA ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₂ →
        let h : ℝ := blockLength κ γ
        let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        2 ≤ pflat ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
        ∀ e' ξ : Vec d, Book.Ch02.vecNorm e' = 1 → Book.Ch02.vecNorm ξ = 1 →
        ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
          let a := upperLogRate (fun k ↦ structureFn M e' p (n + 2 + k) n (by omega))
          0 ≤ a ∧ a ≤ (p : EReal) ∧
          upperLogRate (fun k ↦ ENNReal.ofReal (spatialAvg M p (n + 2 + k) n (by omega) ξ ω)) = a := by
  obtain ⟨cL, hcL, hcLmax, HL⟩ := qmix_lower_rates d hd cstar hcstar κ hκ
  obtain ⟨cU, hcU, _, HU⟩ := qmix_annealed_rate_range d hd cstar hcstar κ hκ
  refine ⟨min cL cU, lt_min hcL hcU, (min_le_left _ _).trans hcLmax, ?_⟩
  intro cflat hcf hc Cmol hmol
  obtain ⟨γL, hγL, HL⟩ := HL Cmol hmol
  obtain ⟨γU, hγU, HU⟩ := HU cflat hcf (hc.trans (min_le_right _ _)) Cmol hmol
  refine ⟨min γA (min γL γU), lt_min hγA (lt_min hγL hγU), min_le_left _ _, ?_⟩
  intro γ hγ hsmall h pflat
  simp only [le_min_iff] at hsmall
  obtain ⟨hpflat, HU⟩ := HU γ hγ hsmall.2.2
  refine ⟨hpflat, fun M hM hrot ↦ ?_⟩
  obtain ⟨e, he⟩ := exexist_unit_vec d hd
  have hh : 0 ≤ blockLength κ γ :=
    Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))
  have hhR : 0 ≤ (blockLength κ γ : ℝ) := by exact_mod_cast hh
  have hpL {p : ℝ} (hp : p ≤ pflat) : p ≤ cL * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    hp.trans (mul_le_mul_of_nonneg_right (hc.trans (min_le_left _ _))
      (Real.rpow_nonneg (mul_nonneg hγ.le hhR) _))
  have hAE (n : ℤ) (hn : molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h) :=
    ae_all_orders_equal M hrot n e he hpflat (HU M hM hrot n hn e he)
      (fun p hp hpf ↦ HL γ hγ hsmall.2.1 M hM hrot n hn e he p hp (hpL hpf))
  have hAll : ∀ᵐ ω ∂M.P.toMeasure, ∀ n : {n : ℤ // molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h},
      ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
        upperLogRate (fun k ↦ ENNReal.ofReal (spatialAvg M p (n.1 + 2 + k) n.1 (by omega) ξ ω)) =
          upperLogRate (fun k ↦ structureFn M e p (n.1 + 2 + k) n.1 (by omega)) :=
    ae_all_iff.2 fun n ↦ hAE n.1 n.2
  filter_upwards [hAll] with ω hω n hn e' ξ he' hξ p hp hpf
  have h := HU M hM hrot n hn e he p hp hpf
  have h' := HU M hM hrot n hn e' he' p hp hpf
  have heq := annealed_direction_independent M hrot n he he' hp
    (EReal.coe_toReal (rate_finite h).1 (rate_finite h).2).symm
    (EReal.coe_toReal (rate_finite h').1 (rate_finite h').2).symm
  refine ⟨h'.1, h'.2, (hω ⟨n, hn⟩ ξ hξ p hp hpf).trans ?_⟩
  rw [← EReal.coe_toReal (rate_finite h).1 (rate_finite h).2, heq,
    EReal.coe_toReal (rate_finite h').1 (rate_finite h').2]

end QuenchedIntermittency
