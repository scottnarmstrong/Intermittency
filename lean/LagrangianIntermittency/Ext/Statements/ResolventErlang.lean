module

public import LagrangianIntermittency.Process.Markov.KilledReal
public import SpontaneousStochasticity.Brown.Contraction
public import AnomalousScaling.Frozen.Defs.coeffField
import LagrangianIntermittency.Ext.Statements.ResolventStep
import LagrangianIntermittency.Frozen.coeffField_eq_anchoredStream_truncateShells
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Stopped.Observation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Lemma 13.1(a) (`l.clt.resolvent`, `e.clt.erlang`): bounded Borel functions, `λ ≥ 0`

For `ω ∈ Ω_♮`, `λ ≥ 0`, `k ≥ 1` and a bounded Borel function `f` on the axis cube `U`, the power
`R_λ^k f` of the killed resolvent of the cutoff diffusion has a continuous representative on `Ū`,
and at every `x ∈ U` it equals `1/(k-1)! ∫_0^∞ t^{k-1} e^{-λt} 𝔼^x_ω[f(X_t) 1_{t<T(U)}] dt`. The
proof is that of the paper: the case `k = 1` (`killed_resolvent_nonneg`), then induction with the
Markov property and the substitution `t = r + s`, for `f ≥ 0`, and linearity.

`Invariance.llerl_iterate` is the same formula for continuous `f` and `λ > 0`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open AnomalousScaling SpontaneousStochasticity
open SpontaneousStochasticity.Resolvent SpontaneousStochasticity.Brown
open ZeroTraceSobolev
open LagrangianIntermittency.Process
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Statements

/-- The weight `t^k/k! e^{-λt}` of the Erlang formula. -/
private noncomputable def erlangWeight (lam : ℝ) (k : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (t ^ k / k.factorial * Real.exp (-lam * t))

private theorem erlangWeight_measurable (lam : ℝ) (k : ℕ) : Measurable (erlangWeight lam k) := by
  unfold erlangWeight; fun_prop

private theorem erlangWeight_step (lam : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal (Real.exp (-lam * (t - s))) * erlangWeight lam k s =
      erlangWeight lam (k + 1) t := by
  have hE (s : ℝ) (hs : s ∈ Set.Ioo 0 t) :
      ENNReal.ofReal (Real.exp (-lam * (t - s))) * erlangWeight lam k s =
        ENNReal.ofReal (Real.exp (-lam * t) / k.factorial * s ^ k) := by
    rw [erlangWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine congrArg _ ?_
    rw [show -lam * t = -lam * (t - s) + -lam * s by ring, Real.exp_add]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hE, restrict_Ioo_eq_restrict_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_const_mul, integral_pow, erlangWeight]
  · refine congrArg _ ?_
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    have := hs.1.le
    positivity

/-- Substitution `t = r + s` in the double time integral of the powers of the resolvent. -/
private theorem lintegral_erlang_convolution (lam : ℝ) (k : ℕ) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * r)) *
        ∫⁻ s in Set.Ioi (0 : ℝ), erlangWeight lam k s * H (r + s) =
      ∫⁻ t in Set.Ioi (0 : ℝ), erlangWeight lam (k + 1) t * H t := by
  have hw := erlangWeight_measurable lam k
  let e : ℝ → ℝ≥0∞ := (Set.Ioi (0 : ℝ)).indicator fun r ↦ ENNReal.ofReal (Real.exp (-lam * r))
  let w : ℝ → ℝ≥0∞ := (Set.Ioi (0 : ℝ)).indicator (erlangWeight lam k)
  have he : Measurable e := Measurable.indicator (by fun_prop) measurableSet_Ioi
  have hwm : Measurable w := hw.indicator measurableSet_Ioi
  calc _ = ∫⁻ r, ∫⁻ s, e r * (w s * H (r + s)) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun r ↦ ?_
        rw [lintegral_const_mul _ (by fun_prop)]
        by_cases hr : r ∈ Set.Ioi (0 : ℝ)
        · simp only [e, Set.indicator_of_mem hr]
          rw [← lintegral_indicator measurableSet_Ioi]
          refine congrArg (_ * ·) (lintegral_congr fun s ↦ ?_)
          by_cases hs : s ∈ Set.Ioi (0 : ℝ) <;> simp only [w, hs, Set.indicator_of_mem,
            Set.indicator_of_notMem, not_false_eq_true, zero_mul]
        · simp only [e, Set.indicator_of_notMem hr, zero_mul]
    _ = ∫⁻ s, ∫⁻ r, e r * (w s * H (r + s)) := lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ s, ∫⁻ t, e (t - s) * (w s * H t) := by
        refine lintegral_congr fun s ↦ ?_
        rw [← lintegral_add_right_eq_self (fun t ↦ e (t - s) * (w s * H t)) s]
        simp only [add_sub_cancel_right]
    _ = ∫⁻ t, ∫⁻ s, e (t - s) * (w s * H t) := lintegral_lintegral_swap (by fun_prop)
    _ = _ := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun t ↦ ?_
        have h1 (s : ℝ) : e (t - s) * (w s * H t) = (Set.Ioo 0 t).indicator (fun s ↦
            ENNReal.ofReal (Real.exp (-lam * (t - s))) * erlangWeight lam k s) s * H t := by
          by_cases h2 : 0 < s <;> by_cases h3 : s < t <;>
            simp [e, w, Set.indicator, h2, h3, mul_assoc]
        simp only [h1]
        rw [lintegral_mul_const _ (Measurable.indicator (by fun_prop) measurableSet_Ioo),
          lintegral_indicator measurableSet_Ioo]
        by_cases ht : 0 < t
        · rw [erlangWeight_step lam k ht, Set.indicator_of_mem (Set.mem_Ioi.2 ht)]
        · rw [Set.Ioo_eq_empty ht, Set.indicator_of_notMem (by simpa using ht)]
          simp

variable {d : ℕ}

/-- **The resolvent of the cutoff field.** For `ω ∈ Ω_♮` and `λ ≥ 0`, SS's operator
`brownianViscousResolvent` of the truncated sample `ω^{(m)}` is the resolvent `R_λ` of
`-∇·a_m∇` on `U` with zero boundary values, for the cutoff field `a_m = coeffField ν m ω`:
`R_λ f` is the `L²` class of a weak solution `u ∈ H¹_0(U)` of `λu - ∇·a_m∇u = f`, and only one weak
solution has this class. For `-ω` the field is `a_m^t` (`Process.ljnegs_coeffField`), so this is `R^-_λ`. -/
theorem viscous_resolvent_eq_coeffField_resolvent [NeZero d] {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) (z : Vec d)
    (r : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (f : ScalarL2 (openCube z r)) :
    ∃! u : ZeroTraceSobolev (openCube z r),
      IsAlphaShiftedWeakSolution (coeffField ν.1 m ω).toFun (openCube z r) lam f u ∧
        brownianViscousResolvent hγ ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩ z r ν
          hlam f = toL2 u := by
  obtain ⟨K, hK, hKeq⟩ := coeffField_eq_anchoredStream_truncateShells hγ ν.1 m hω
  have hiff := killedResolvent_gauge hγ ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩ z r
    ν.2 hlam f hK
  rw [← funext hKeq] at hiff
  exact ⟨_, ⟨(hiff _).2 rfl, brownianViscousResolvent_apply hγ _ z r ν hlam f⟩,
    fun u hu ↦ (hiff u).1 hu.1⟩

variable (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (ν : {v : ℝ // 0 < v}) (m : ℤ)

/-- The Erlang formula for nonnegative Borel functions, with `[0,∞]`-valued integrals. -/
private theorem resolvent_pow_nonneg [NeZero d] {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ)
    (z : Vec d) {r : ℝ} (hr : 0 < r) {lam : ℝ} (hlam : 0 ≤ lam) {F : Vec d → ℝ}
    (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y) {D : ℝ} (hFD : ∀ y, |F y| ≤ D)
    (hoff : ∀ y ∉ openCube z r, F y = 0) (f : ScalarL2 (openCube z r))
    (hf : f =ᵐ[volume.restrict (openCube z r)] F) (k : ℕ) :
    ∃ v : C(Vec d, ℝ), (∀ x ∉ openCube z r, v x = 0) ∧ (∀ x, 0 ≤ v x) ∧
      (brownianViscousResolvent hγ ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩ z r ν
          hlam ^ (k + 1)) f =ᵐ[volume.restrict (openCube z r)] v ∧
      ∀ x ∈ openCube z r, ENNReal.ofReal (v x) =
        ∫⁻ t in Set.Ioi (0 : ℝ), erlangWeight lam k t *
          killedLintegral hd hγ ν m ω (openCube z r) t.toNNReal
            (fun y ↦ ENNReal.ofReal (F y)) x := by
  have hU : IsOpen (openCube z r) := (killed_openCube_domain z r).isOpen
  have hφ : Measurable fun y ↦ ENNReal.ofReal (F y) := ENNReal.measurable_ofReal.comp hF
  induction k with
  | zero =>
    obtain ⟨v, h1, h2, h3, h4⟩ :=
      killed_resolvent_nonneg hd hγ ν m hω z hr hlam hF hF0 hFD hoff f hf
    refine ⟨v, h1, h2, by simpa only [zero_add, pow_one] using h3, fun x hx ↦ ?_⟩
    rw [h4 x hx]
    simp only [erlangWeight, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  | succ k ih =>
    obtain ⟨v, h1, h2, h3, h4⟩ := ih
    obtain ⟨B, hB⟩ := (killed_openCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
      |>.exists_bound_of_continuousOn v.continuous.continuousOn
    have hvB (y : Vec d) : |v y| ≤ max B 0 := by
      by_cases hy : y ∈ openCube z r
      · exact (hB y (subset_closure hy)).trans (le_max_left _ _)
      · rw [h1 y hy, abs_zero]
        exact le_max_right _ _
    obtain ⟨u, g1, g2, g3, g4⟩ := killed_resolvent_nonneg hd hγ ν m hω z hr hlam
      v.continuous.measurable h2 hvB h1 _ h3
    refine ⟨u, g1, g2, ?_, fun x hx ↦ ?_⟩
    · rw [pow_succ']
      exact g3
    · rw [g4 x hx]
      have hH : Measurable fun t : ℝ ↦ killedLintegral hd hγ ν m ω (openCube z r) t.toNNReal
          (fun y ↦ ENNReal.ofReal (F y)) x :=
        killedLintegral_measurable_time hd hγ ν m ω hU hφ x
      rw [← lintegral_erlang_convolution lam k hH]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congrArg (_ * ·) ?_
      refine (killedLintegral_congr_on hd hγ ν m ω t.toNNReal h4 x).trans
        ((killedLintegral_timeIntegral hd hγ ν m ω hU t.toNNReal hφ
          (erlangWeight_measurable lam k) x).trans ?_)
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [Real.toNNReal_add (le_of_lt ht) (le_of_lt hs)]

/-- The real form of an `[0,∞]`-valued weighted time integral with a finite value. -/
private theorem toReal_erlang_integral (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : IsOpen U)
    {F : Vec d → ℝ} (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y) {D : ℝ} (hFD : ∀ y, |F y| ≤ D)
    (lam : ℝ) (k : ℕ) (x : Vec d) {a : ℝ} (ha : 0 ≤ a)
    (h : ENNReal.ofReal a = ∫⁻ t in Set.Ioi (0 : ℝ), erlangWeight lam k t *
      killedLintegral hd hγ ν m ω U t.toNNReal (fun y ↦ ENNReal.ofReal (F y)) x) :
    IntegrableOn (fun t : ℝ ↦ t ^ k / k.factorial * Real.exp (-lam * t) *
        killedIntegral hd hγ ν m ω U t.toNNReal F x) (Set.Ioi 0) ∧
      a = ∫ t in Set.Ioi (0 : ℝ), t ^ k / k.factorial * Real.exp (-lam * t) *
        killedIntegral hd hγ ν m ω U t.toNNReal F x := by
  have hφ : Measurable fun y ↦ ENNReal.ofReal (F y) := ENNReal.measurable_ofReal.comp hF
  have hK (t : ℝ≥0) : killedIntegral hd hγ ν m ω U t F x =
      (killedLintegral hd hγ ν m ω U t (fun y ↦ ENNReal.ofReal (F y)) x).toReal := by
    unfold killedIntegral killedLintegral
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun w ↦ Set.indicator_nonneg (fun w _ ↦ hF0 _) w)
      (llmarkov_measurable_killedObs hU t hF).aestronglyMeasurable]
    refine congrArg _ (lintegral_congr fun w ↦ ?_)
    by_cases hw : (t : ℝ≥0∞) < ContinuousPath.exitTime U w <;> simp [Set.indicator, hw]
  have hfin (t : ℝ≥0) :
      killedLintegral hd hγ ν m ω U t (fun y ↦ ENNReal.ofReal (F y)) x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (llmarkov_killedLintegral_le hd hγ ν m ω
      (fun y ↦ ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hFD y))) t x)
  have hmH : Measurable fun t : ℝ ↦ killedLintegral hd hγ ν m ω U t.toNNReal
      (fun y ↦ ENNReal.ofReal (F y)) x :=
    killedLintegral_measurable_time hd hγ ν m ω hU hφ x
  have hw0 (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
      0 ≤ t ^ k / k.factorial * Real.exp (-lam * t) := by
    have := (Set.mem_Ioi.1 ht).le
    positivity
  have hEq : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ k / k.factorial * Real.exp (-lam * t) *
      killedIntegral hd hγ ν m ω U t.toNNReal F x) = ENNReal.ofReal a := by
    rw [h]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [erlangWeight, ENNReal.ofReal_mul (hw0 t ht), hK, ENNReal.ofReal_toReal (hfin _)]
  have hm : Measurable fun t : ℝ ↦ t ^ k / k.factorial * Real.exp (-lam * t) *
      killedIntegral hd hγ ν m ω U t.toNNReal F x := by
    simp only [hK]
    exact (by fun_prop : Measurable fun t : ℝ ↦ t ^ k / k.factorial * Real.exp (-lam * t)).mul
      hmH.ennreal_toReal
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun t : ℝ ↦
      t ^ k / k.factorial * Real.exp (-lam * t) * killedIntegral hd hγ ν m ω U t.toNNReal F x :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (hw0 t ht) (hK t.toNNReal ▸ ENNReal.toReal_nonneg)
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, hEq]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable, hEq,
      ENNReal.toReal_ofReal ha]

/-- **Lemma 13.1(a) (`l.clt.resolvent`, `e.clt.erlang`)**, for every bounded Borel function and every `λ ≥ 0`.
Let `ω ∈ Ω_♮`, let `U = z + (-r/2, r/2)^d` (in the paper `z = y`, `r = 3^M`), let `k ≥ 1`, and let `F` be
Borel and bounded on `U`, with `L²(U)` class `f`. Then `R_λ^k f` has a representative `v` which is continuous
on `ℝ^d` (so on `Ū`) and zero off `U`, and for every `x ∈ U`
`v(x) = 1/(k-1)! ∫_0^∞ t^{k-1} e^{-λt} 𝔼^x_ω[F(X_t) 1_{t<T(U)}] dt`, an absolutely convergent integral.

Here `R_λ` is the resolvent of the cutoff field of `ω`
(`viscous_resolvent_eq_coeffField_resolvent`) and `killedIntegral … t F x` is
`𝔼^x_ω[F(X_t) 1_{t<T(U)}]`. The sign `-` is the statement at `ShellField.negateSequence ω`, which is
in `Ω_♮` by `Process.ljnegs_mem_omegaReg`. -/
theorem resolvent_power_erlang_borel [NeZero d] {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ)
    (z : Vec d) {r : ℝ} (hr : 0 < r) {lam : ℝ} (hlam : 0 ≤ lam) {k : ℕ} (hk : 1 ≤ k)
    {F : Vec d → ℝ} (hF : Measurable F) {D : ℝ} (hFD : ∀ y ∈ openCube z r, |F y| ≤ D)
    (f : ScalarL2 (openCube z r)) (hf : f =ᵐ[volume.restrict (openCube z r)] F) :
    ∃ v : C(Vec d, ℝ), (∀ x ∉ openCube z r, v x = 0) ∧
      (brownianViscousResolvent hγ ⟨truncateShells m ω, truncateShells_mem_omegaReg m hω⟩ z r ν
          hlam ^ k) f =ᵐ[volume.restrict (openCube z r)] v ∧
      ∀ x ∈ openCube z r,
        IntegrableOn (fun t : ℝ ↦ t ^ (k - 1) * Real.exp (-lam * t) *
          killedIntegral hd hγ ν m ω (openCube z r) t.toNNReal F x) (Set.Ioi 0) ∧
        v x = 1 / ((k - 1).factorial : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
          t ^ (k - 1) * Real.exp (-lam * t) *
            killedIntegral hd hγ ν m ω (openCube z r) t.toNNReal F x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [add_tsub_cancel_right]
  have hU : IsOpen (openCube z r) := (killed_openCube_domain z r).isOpen
  have hD : ∀ y, |(openCube z r).indicator F y| ≤ max D 0 := fun y ↦ by
    by_cases hy : y ∈ openCube z r
    · rw [Set.indicator_of_mem hy]
      exact (hFD y hy).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hy, abs_zero]
      exact le_max_right _ _
  have hGm : Measurable ((openCube z r).indicator F) := hF.indicator hU.measurableSet
  -- positive and negative parts, cut off outside the cube
  let P : Vec d → ℝ := fun y ↦ max ((openCube z r).indicator F y) 0
  let N : Vec d → ℝ := fun y ↦ max (-(openCube z r).indicator F y) 0
  have hP : Measurable P := hGm.max measurable_const
  have hN : Measurable N := hGm.neg.max measurable_const
  have hP0 (y : Vec d) : 0 ≤ P y := le_max_right _ _
  have hN0 (y : Vec d) : 0 ≤ N y := le_max_right _ _
  have hPD (y : Vec d) : |P y| ≤ max D 0 := by
    rw [abs_of_nonneg (hP0 y)]
    exact max_le ((le_abs_self _).trans (hD y)) (le_max_right _ _)
  have hND (y : Vec d) : |N y| ≤ max D 0 := by
    rw [abs_of_nonneg (hN0 y)]
    exact max_le ((neg_le_abs _).trans (hD y)) (le_max_right _ _)
  have hPoff (y : Vec d) (hy : y ∉ openCube z r) : P y = 0 := by
    simp only [P, Set.indicator_of_notMem hy, max_self]
  have hNoff (y : Vec d) (hy : y ∉ openCube z r) : N y = 0 := by
    simp only [N, Set.indicator_of_notMem hy, neg_zero, max_self]
  have hPN (y : Vec d) (hy : y ∈ openCube z r) : F y = P y - N y := by
    simp only [P, N, Set.indicator_of_mem hy, max_zero_sub_max_neg_zero_eq_self]
  have hvol : volume (openCube z r) < ⊤ :=
    (killed_openCube_domain z r).isBoundedDomain.isBounded.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (openCube z r)) := ⟨by simpa using hvol⟩
  have hPL : MemLp P 2 (volume.restrict (openCube z r)) :=
    MemLp.of_bound hP.aestronglyMeasurable _ (ae_of_all _ hPD)
  have hNL : MemLp N 2 (volume.restrict (openCube z r)) :=
    MemLp.of_bound hN.aestronglyMeasurable _ (ae_of_all _ hND)
  let p : ScalarL2 (openCube z r) := hPL.toLp P
  let n : ScalarL2 (openCube z r) := hNL.toLp N
  have hfpn : f = p - n := by
    apply Lp.ext
    filter_upwards [hf, Lp.coeFn_sub p n, hPL.coeFn_toLp, hNL.coeFn_toLp,
      ae_restrict_mem hU.measurableSet] with y h1 h2 h3 h4 hy
    rw [h1, h2, Pi.sub_apply, h3, h4]
    exact hPN y hy
  obtain ⟨v, a1, a2, a3, a4⟩ := resolvent_pow_nonneg hd hγ ν m hω z hr hlam hP hP0 hPD hPoff p
    hPL.coeFn_toLp k
  obtain ⟨u, b1, b2, b3, b4⟩ := resolvent_pow_nonneg hd hγ ν m hω z hr hlam hN hN0 hND hNoff n
    hNL.coeFn_toLp k
  refine ⟨v - u, fun x hx ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · rw [ContinuousMap.sub_apply, a1 x hx, b1 x hx, sub_zero]
  · rw [hfpn, map_sub]
    filter_upwards [Lp.coeFn_sub ((brownianViscousResolvent hγ _ z r ν hlam ^ (k + 1)) p)
      ((brownianViscousResolvent hγ _ z r ν hlam ^ (k + 1)) n), a3, b3] with y h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, ContinuousMap.sub_apply]
  · obtain ⟨i1, e1⟩ :=
      toReal_erlang_integral hd hγ ν m ω hU hP hP0 hPD lam k x (a2 x) (a4 x hx)
    obtain ⟨i2, e2⟩ :=
      toReal_erlang_integral hd hγ ν m ω hU hN hN0 hND lam k x (b2 x) (b4 x hx)
    have hK (t : ℝ≥0) : killedIntegral hd hγ ν m ω (openCube z r) t F x =
        killedIntegral hd hγ ν m ω (openCube z r) t P x -
          killedIntegral hd hγ ν m ω (openCube z r) t N x := by
      have := (cutoffDiffusion hd hγ ν m ω x).2
      have hi {G : Vec d → ℝ} (hG : Measurable G) (hb : ∀ y, |G y| ≤ max D 0) :
          Integrable (fun w ↦ {w : ContinuousPath (Vec d) |
            (t : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r) w}.indicator (fun w ↦ G (w t)) w)
            (cutoffDiffusion hd hγ ν m ω x).toMeasure :=
        Integrable.of_bound (llmarkov_measurable_killedObs hU t hG).aestronglyMeasurable (max D 0)
          (ae_of_all _ fun w ↦ (norm_indicator_le_norm_self (E := ℝ)
            (fun w : ContinuousPath (Vec d) ↦ G (w t)) w).trans (hb _))
      unfold killedIntegral
      rw [← integral_sub (hi hP hPD) (hi hN hND)]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      by_cases hw : (t : ℝ≥0∞) < ContinuousPath.exitTime (openCube z r) w
      · have hmem : w t ∈ openCube z r := by
          by_contra hn
          exact absurd (ContinuousPath.exitTime_le_of_notMem _ w t hn) (not_le.2 hw)
        simp only [Set.indicator, Set.mem_ofPred_eq, hw, ite_true]
        exact hPN _ hmem
      · simp only [Set.indicator, Set.mem_ofPred_eq, hw, ite_false, sub_zero]
    have hpt (t : ℝ) : t ^ k * Real.exp (-lam * t) *
          killedIntegral hd hγ ν m ω (openCube z r) t.toNNReal F x =
        k.factorial * (t ^ k / k.factorial * Real.exp (-lam * t) *
            killedIntegral hd hγ ν m ω (openCube z r) t.toNNReal P x -
          t ^ k / k.factorial * Real.exp (-lam * t) *
            killedIntegral hd hγ ν m ω (openCube z r) t.toNNReal N x) := by
      rw [hK]
      have : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
      field_simp
    simp only [hpt]
    refine ⟨(i1.sub i2).const_mul _, ?_⟩
    rw [integral_const_mul, integral_sub i1 i2, ← e1, ← e2, ← mul_assoc,
      one_div_mul_cancel (Nat.cast_ne_zero.2 k.factorial_ne_zero), one_mul]
    rfl

end LagrangianIntermittency.Statements
