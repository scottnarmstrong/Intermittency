module

public import AnomalousScaling.Exports.LagrangianP2
public import LagrangianIntermittency.Frozen.Defs.exitThreshold
public import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Proposition 4.5(a): the random threshold `Ξ_i(z)`

`01:522–527`, `07:112`. The threshold `exitThreshold` is at least `1`, measurable, has a law which does not
depend on `z`, and, given the tail (5.18) of `Y_i(±τ_z ω)` (the clause of `liabk5_P45_ingredients`), has the
tail and the moments of `e.exit.threshold`.

The constant is any `C` with `3 ≤ C c ε²`, where `c` is the rate of the tail of `Y_i`; one can take
`C = max 1 (3 / (c ε²))`. `ljxi_exitThreshold_clauses` states the five clauses together.
-/

public section

open MeasureTheory ProbabilityTheory Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section5.Support Homogenization AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency.Exit

variable {d : ℕ}

/-- `Ξ_i(z) ≥ 1`. -/
theorem ljxi_one_le_exitThreshold (M : ABKModel d) (Creg CA ε : ℝ) (i : ℤ) (z : Vec d)
    (ω : ℤ → ShellField d) : 1 ≤ exitThreshold M Creg CA ε i z ω := by
  unfold exitThreshold
  split_ifs
  · exact one_le_pow₀ (by norm_num)
  · exact le_rfl

/-- The threshold at `z = 0` as a function on the cutoff sample, before translation. -/
private noncomputable def ljxiBase (M : ABKModel d) (Creg CA ε : ℝ) (i : ℤ) (ω : CutoffSample d) : ℝ :=
  (3 : ℝ) ^ max (percolationScaleTotal M Creg CA i ε ω)
    (percolationScaleTotal M Creg CA i ε (negateCutoffSample ω))

private theorem ljxiBase_measurable (M : ABKModel d) (Creg CA ε : ℝ) (i : ℤ) :
    Measurable (ljxiBase M Creg CA ε i) := by
  have hY := measurable_percolationScaleTotal_of_model M Creg CA i ε
  exact (measurable_from_nat (f := fun n : ℕ ↦ (3 : ℝ) ^ n)).comp
    (hY.max (hY.comp measurable_negateCutoffSample))

private theorem ljxi_exitThreshold_val (M : ABKModel d) (Creg CA ε : ℝ) (i : ℤ) (z : Vec d)
    (ω : CutoffSample d) :
    exitThreshold M Creg CA ε i z ω.1 = ljxiBase M Creg CA ε i (translateCutoffSample z ω) := by
  unfold exitThreshold
  rw [dite_eq_left ω.2]
  rfl

/-- `Ξ_i(z)` is measurable. -/
theorem ljxi_measurable_exitThreshold (M : ABKModel d) (Creg CA ε : ℝ) (i : ℤ) (z : Vec d) :
    Measurable (exitThreshold M Creg CA ε i z) := by
  classical
  have hf : Measurable fun ω : lowerTailGoodSet d ↦
      ljxiBase M Creg CA ε i (translateCutoffSample z ω) :=
    (ljxiBase_measurable M Creg CA ε i).comp (measurable_translateCutoffSample z)
  have h := Measurable.dite (s := lowerTailGoodSet d) hf
    (measurable_const (a := (1 : ℝ))) (measurableSet_lowerTailGoodSet d)
  refine (congrArg Measurable (funext fun ω ↦ ?_)).mp h
  by_cases hω : LowerTailGood ω
  · rw [dite_eq_left (show ω ∈ lowerTailGoodSet d from hω)]
    exact (ljxi_exitThreshold_val M Creg CA ε i z ⟨ω, hω⟩).symm
  · rw [dite_eq_right (show ω ∉ lowerTailGoodSet d from hω)]
    unfold exitThreshold
    rw [dite_eq_right hω]

private theorem ljxi_measure_eq (M : ABKModel d) {S : Set (ℤ → ShellField d)}
    (hS : MeasurableSet S) :
    M.P.toMeasure S = (cutoffSampleLaw M).toMeasure (Subtype.val ⁻¹' S) := by
  rw [← Measure.map_apply measurable_subtype_coe hS, map_cutoffSampleLaw_val]

private theorem ljxi_map_exitThreshold (M : ABKModel d) (Creg CA ε : ℝ) (i : ℤ) (z : Vec d) :
    M.P.toMeasure.map (exitThreshold M Creg CA ε i z) =
      (cutoffSampleLaw M).toMeasure.map (ljxiBase M Creg CA ε i) := by
  have h1 : exitThreshold M Creg CA ε i z ∘ Subtype.val =
      ljxiBase M Creg CA ε i ∘ translateCutoffSample z :=
    funext fun ω ↦ ljxi_exitThreshold_val M Creg CA ε i z ω
  rw [← map_cutoffSampleLaw_val M, Measure.map_map (ljxi_measurable_exitThreshold ..)
    measurable_subtype_coe, h1, ← Measure.map_map (ljxiBase_measurable ..)
    (measurable_translateCutoffSample z), map_translateCutoffSample_cutoffSampleLaw]

/-- The law of `Ξ_i(z)` does not depend on `z`. -/
theorem ljxi_identDistrib_exitThreshold (M : ABKModel d) (Creg CA ε : ℝ) (i : ℤ) (z z' : Vec d) :
    IdentDistrib (exitThreshold M Creg CA ε i z) (exitThreshold M Creg CA ε i z')
      M.P.toMeasure M.P.toMeasure where
  aemeasurable_fst := (ljxi_measurable_exitThreshold ..).aemeasurable
  aemeasurable_snd := (ljxi_measurable_exitThreshold ..).aemeasurable
  map_eq := by rw [ljxi_map_exitThreshold, ljxi_map_exitThreshold]

/-- **The tail of `Ξ_i(z)`** (first half of `e.exit.threshold`), from the tail of `Y_i(±τ_z ω)` with rate
`c`, for any `C` with `3 ≤ C c ε²`. -/
theorem ljxi_measure_lt_exitThreshold_le (M : ABKModel d) (hγ : M.gamma ≤ 1 / 32)
    (Creg CA ε c C : ℝ) (i : ℤ) (z : Vec d) (hc : 0 < c) (hC : 3 ≤ C * (c * ε ^ 2))
    (htail : ∀ N : ℕ, 1 ≤ N → (cutoffSampleLaw M).toMeasure
      {ω | N ≤ max (percolationScaleTotal M Creg CA i ε (translateCutoffSample z ω))
        (percolationScaleTotal M Creg CA i ε (negateCutoffSample (translateCutoffSample z ω)))} ≤
      2 * ENNReal.ofReal (Real.exp (-(c * ε ^ (2 : ℕ) * M.gamma⁻¹ *
        |Real.log M.gamma| ^ (-6 : ℤ) * (3 : ℝ) ^ N))))
    (s : ℝ) (hs : 3 ≤ s) :
    M.P.toMeasure {ω | s < exitThreshold M Creg CA ε i z ω} ≤
      ENNReal.ofReal (2 * Real.exp (-(s / (C * M.gamma * |Real.log M.gamma| ^ 6)))) := by
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hL : 0 < |Real.log M.gamma| :=
    abs_pos.2 (Real.log_neg hγ0 (lt_of_le_of_lt hγ (by norm_num))).ne
  have hC0 : 0 < C :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hC)
      (mul_nonneg hc.le (sq_nonneg ε))
  obtain ⟨N, hN, hN'⟩ := exists_nat_pow_near (x := s) (y := (3 : ℝ)) (by linarith) (by norm_num)
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, zero_add, pow_one] at hN'
      linarith
    · exact h
  have hsub : (Subtype.val ⁻¹' {ω | s < exitThreshold M Creg CA ε i z ω} : Set (CutoffSample d)) ⊆
      {ω | N ≤ max (percolationScaleTotal M Creg CA i ε (translateCutoffSample z ω))
        (percolationScaleTotal M Creg CA i ε
          (negateCutoffSample (translateCutoffSample z ω)))} := by
    intro ω hω
    simp only [mem_preimage, mem_ofPred_eq, ljxi_exitThreshold_val, ljxiBase] at hω ⊢
    exact ((pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 (hN.trans_lt hω)).le
  rw [ljxi_measure_eq M (measurableSet_lt measurable_const (ljxi_measurable_exitThreshold ..))]
  refine (measure_mono hsub).trans ((htail N hN1).trans ?_)
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  gcongr
  have hrate : c * ε ^ (2 : ℕ) * M.gamma⁻¹ * |Real.log M.gamma| ^ (-6 : ℤ) * (3 : ℝ) ^ N =
      (c * ε ^ 2 * (3 : ℝ) ^ N) / (M.gamma * |Real.log M.gamma| ^ 6) := by
    rw [zpow_neg, zpow_ofNat]
    field_simp
  rw [hrate, div_le_div_iff₀ (mul_pos (mul_pos hC0 hγ0) (pow_pos hL 6))
    (mul_pos hγ0 (pow_pos hL 6))]
  have h3 : s ≤ C * (c * ε ^ 2) * (3 : ℝ) ^ N := by
    rw [pow_succ'] at hN'
    exact hN'.le.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  refine (mul_le_mul_of_nonneg_right h3
    (mul_pos hγ0 (pow_pos hL 6)).le).trans_eq ?_
  ring

/-- `Γ(p) ≤ p ^ (p - 1)` for `p ≥ 1`. -/
private theorem ljxi_Gamma_le {p : ℝ} (hp : 1 ≤ p) : Real.Gamma p ≤ p ^ (p - 1) := by
  suffices h : ∀ n : ℕ, ∀ p : ℝ, 1 ≤ p → p ≤ n + 2 → Real.Gamma p ≤ p ^ (p - 1) by
    obtain ⟨n, hn⟩ := exists_nat_ge p
    exact h n p hp (by linarith)
  intro n
  induction n with
  | zero =>
    intro p h1 h2
    rw [Nat.cast_zero, zero_add] at h2
    have h := Real.convexOn_Gamma.2 (mem_Ioi.2 one_pos) (mem_Ioi.2 two_pos)
      (sub_nonneg.2 h2) (sub_nonneg.2 h1) (by ring)
    simp only [Real.Gamma_one, Real.Gamma_two, smul_eq_mul] at h
    rw [show (2 - p) * 1 + (p - 1) * 2 = p by ring] at h
    exact (h.trans_eq (by ring)).trans (Real.one_le_rpow h1 (sub_nonneg.2 h1))
  | succ n ih =>
    intro p h1 h2
    rcases le_or_gt p ((n : ℝ) + 2) with h | h
    · exact ih p h1 h
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hp1 : 0 < p - 1 := by linarith
    have hrec : Real.Gamma p = (p - 1) * Real.Gamma (p - 1) := by
      conv_lhs => rw [show p = p - 1 + 1 by ring]
      exact Real.Gamma_add_one hp1.ne'
    have hih := ih (p - 1) (by linarith) (by push_cast at h2; linarith)
    calc Real.Gamma p ≤ (p - 1) * (p - 1) ^ (p - 1 - 1) := by
          rw [hrec]
          exact mul_le_mul_of_nonneg_left hih hp1.le
      _ = (p - 1) ^ (p - 1) := by
          conv_rhs => rw [show p - 1 = p - 1 - 1 + 1 by ring]
          rw [Real.rpow_add_one (by linarith : p - 1 - 1 + 1 ≠ 0), mul_comm]
          ring_nf
      _ ≤ p ^ (p - 1) := Real.rpow_le_rpow hp1.le (by linarith) hp1.le

/-- **Moments from an exponential tail.** If `X ≥ 0` has `P[X > s] ≤ 2 e^{-s/a}` for `s ≥ 3`, then
`E[X^q] ≤ 5^q` for `1 ≤ q ≤ a⁻¹`. -/
private theorem ljxi_lintegral_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) {a q : ℝ}
    (ha : 0 < a) (hq : 1 ≤ q) (haq : q ≤ a⁻¹)
    (htail : ∀ s : ℝ, 3 ≤ s → μ {ω | s < X ω} ≤ ENNReal.ofReal (2 * Real.exp (-(s / a)))) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ q) ∂μ ≤ ENNReal.ofReal ((5 : ℝ) ^ q) := by
  have hq0 : 0 < q := one_pos.trans_le hq
  have hlow : ∫⁻ t in Ioc (0 : ℝ) 3, μ {ω | t < X ω} * ENNReal.ofReal (t ^ (q - 1)) ≤
      ENNReal.ofReal ((3 : ℝ) ^ q / q) := by
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ (q - 1)) (Ioc 0 3) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have hval : ∫ t in Ioc (0 : ℝ) 3, t ^ (q - 1) = (3 : ℝ) ^ q / q := by
      rw [← intervalIntegral.integral_of_le (by norm_num), integral_rpow (Or.inl (by linarith)),
        sub_add_cancel, Real.zero_rpow hq0.ne', sub_zero]
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint]
    · exact lintegral_mono fun t ↦ mul_le_of_le_one_left' prob_le_one
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ Real.rpow_nonneg ht.1.le _
  have hhigh : ∫⁻ t in Ioi (3 : ℝ), μ {ω | t < X ω} * ENNReal.ofReal (t ^ (q - 1)) ≤
      ENNReal.ofReal (2 * (a ^ q * Real.Gamma q)) := by
    have hval : ∫ t in Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-(a⁻¹ * t)) =
        a ^ q * Real.Gamma q := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hq0 (inv_pos.2 ha), one_div, inv_inv]
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ (q - 1) * Real.exp (-(a⁻¹ * t))) (Ioi 0) :=
      Integrable.of_integral_ne_zero (by
        rw [hval]
        exact (mul_pos (Real.rpow_pos_of_pos ha _) (Real.Gamma_pos_of_pos hq0)).ne')
    rw [← hval, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul 2)]
    · refine (setLIntegral_mono' measurableSet_Ioi fun t (ht : 3 < t) ↦ ?_).trans
        (lintegral_mono_set (Ioi_subset_Ioi (by norm_num)))
      have ht0 : 0 ≤ t ^ (q - 1) := Real.rpow_nonneg (by linarith) _
      refine (mul_le_mul_left (htail t ht.le) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
      ring_nf
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
        mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hX0) hX.aemeasurable hq0,
    ← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 3),
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  refine (mul_le_mul_right (add_le_add hlow hhigh) _).trans ?_
  have hΓ : 0 ≤ Real.Gamma q := (Real.Gamma_pos_of_pos hq0).le
  have haq0 : 0 ≤ a ^ q := Real.rpow_nonneg ha.le _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hq0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : q * ((3 : ℝ) ^ q / q + 2 * (a ^ q * Real.Gamma q)) =
      (3 : ℝ) ^ q + 2 * (a ^ q * (q * Real.Gamma q)) := by
    field_simp
  have hG : a ^ q * (q * Real.Gamma q) ≤ 1 := by
    have h1 : q * Real.Gamma q ≤ q ^ q := by
      refine (mul_le_mul_of_nonneg_left (ljxi_Gamma_le hq) hq0.le).trans_eq ?_
      rw [mul_comm, ← Real.rpow_add_one hq0.ne', sub_add_cancel]
    have h2 : a * q ≤ 1 := by
      calc a * q ≤ a * a⁻¹ := mul_le_mul_of_nonneg_left haq ha.le
        _ = 1 := mul_inv_cancel₀ ha.ne'
    calc a ^ q * (q * Real.Gamma q) ≤ a ^ q * q ^ q := mul_le_mul_of_nonneg_left h1 haq0
      _ = (a * q) ^ q := (Real.mul_rpow ha.le hq0.le).symm
      _ ≤ 1 := Real.rpow_le_one (mul_nonneg ha.le hq0.le) h2 hq0.le
  have h35 : (3 : ℝ) ^ q + 2 ≤ (5 : ℝ) ^ q := by
    have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ q := Real.self_le_rpow_of_one_le (by norm_num) hq
    have h53 : (5 / 3 : ℝ) ≤ (5 / 3 : ℝ) ^ q := Real.self_le_rpow_of_one_le (by norm_num) hq
    have h5 : (5 : ℝ) ^ q = (3 : ℝ) ^ q * (5 / 3 : ℝ) ^ q := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    nlinarith [mul_le_mul_of_nonneg_left h53 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) q)]
  rw [hsum]
  linarith

/-- **Proposition 4.5(a)** (`01:522–527`): the five clauses of `exit_estimate` on `Ξ_i(z)`, with the constants
of `liabk5_P45_ingredients` (`Creg`, `CA`, the tail rate `c` of `Y_i(ε)`) and any `C` with `3 ≤ C c ε²`. The
hypothesis `htail` is the tail clause of `liabk5_P45_ingredients` at the scale `i`. -/
theorem ljxi_exitThreshold_clauses (M : ABKModel d) {γ : ℝ} (hMγ : M.gamma = γ) (hγ : γ ≤ 1 / 32)
    (Creg CA ε c C : ℝ) (i : ℤ) (hc : 0 < c) (hC : 3 ≤ C * (c * ε ^ 2))
    (htail : ∀ N : ℕ, 1 ≤ N → ∀ z : Vec d, (cutoffSampleLaw M).toMeasure
      {ω | N ≤ max (percolationScaleTotal M Creg CA i ε (translateCutoffSample z ω))
        (percolationScaleTotal M Creg CA i ε (negateCutoffSample (translateCutoffSample z ω)))} ≤
      2 * ENNReal.ofReal (Real.exp (-(c * ε ^ (2 : ℕ) * M.gamma⁻¹ *
        |Real.log M.gamma| ^ (-6 : ℤ) * (3 : ℝ) ^ N))))
    (z : Vec d) :
    let Ξ : ℤ → Vec d → (ℤ → ShellField d) → ℝ := fun i z ↦ exitThreshold M Creg CA ε i z
    (∀ ω, 1 ≤ Ξ i z ω) ∧ AEMeasurable (Ξ i z) M.P.toMeasure ∧
    (∀ z' : Vec d, IdentDistrib (Ξ i z) (Ξ i z') M.P.toMeasure M.P.toMeasure) ∧
    (∀ s : ℝ, 3 ≤ s → M.P.toMeasure {ω | s < Ξ i z ω} ≤
      ENNReal.ofReal (2 * Real.exp (-(s / (C * γ * |Real.log γ| ^ 6))))) ∧
    ∀ q : ℝ, 1 ≤ q → q ≤ (C * γ * |Real.log γ| ^ 6)⁻¹ →
      ∫⁻ ω, ENNReal.ofReal (Ξ i z ω ^ q) ∂M.P.toMeasure ≤ ENNReal.ofReal ((5 : ℝ) ^ q) := by
  intro Ξ
  subst hMγ
  have htl := ljxi_measure_lt_exitThreshold_le M hγ Creg CA ε c C i z hc hC
    fun N hN ↦ htail N hN z
  refine ⟨ljxi_one_le_exitThreshold M Creg CA ε i z,
    (ljxi_measurable_exitThreshold M Creg CA ε i z).aemeasurable,
    ljxi_identDistrib_exitThreshold M Creg CA ε i z, htl, fun q hq hqa ↦ ?_⟩
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hL : 0 < |Real.log M.gamma| :=
    abs_pos.2 (Real.log_neg hγ0 (lt_of_le_of_lt hγ (by norm_num))).ne
  have hC0 : 0 < C :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hC)
      (mul_nonneg hc.le (sq_nonneg ε))
  exact ljxi_lintegral_rpow_le (ljxi_measurable_exitThreshold M Creg CA ε i z)
    (fun ω ↦ zero_le_one.trans (ljxi_one_le_exitThreshold M Creg CA ε i z ω))
    (mul_pos (mul_pos hC0 hγ0) (pow_pos hL 6)) hq hqa htl

end LagrangianIntermittency.Exit
