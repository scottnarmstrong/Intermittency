module

public import ScalarMultifractal.One.Diff.Core.TraceSum
public import ScalarMultifractal.One.Diff.Limit.RampLadder
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import Mathlib.Analysis.Complex.ExponentialBounds
import ScalarMultifractal.One.Blocks.Sums
import ScalarMultifractal.One.Diff.Core.LadderStep
import ScalarMultifractal.One.Diff.Core.RungSum
import ScalarMultifractal.One.Diff.Limit.Mask
import ScalarMultifractal.One.Diff.Moments.Annulus

/-! # The truncated bound at a viscosity `ν > 0` (Section 14.2, Step 8)

Source: `sections/14b-one.tex:563-573`. The mean of the trace of the cells of `A_*` for which the number of zero masks,
or of masked core events, is larger than `α T / 14`, or a rare event `S` occurs. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open ScalarMultifractal.Levels.Parent ScalarMultifractal.One.Diff.Moments ScalarMultifractal.One.Diff.Core
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Limit

variable {d : ℕ}

open Classical in
/-- `α T / 14 < #{t < T : the mask of t is zero}`. -/
@[expose] def ManyShallow (G : BlockGrid) (d₁ T : ℕ) (α : ℝ) (x : Vec d) : Prop :=
  α * T / 14 < ((Finset.range T).filter fun t ↦ ¬ deepMask G d₁ t x).card

open Classical in
/-- `α T / 14 < #{t < T : the masked event F occurs}`. -/
@[expose] def manyFail (G : BlockGrid) (d₁ T : ℕ) (α : ℝ) (F : ℕ → Vec d → Set (ℤ → ShellField d)) (x : Vec d) :
    Set (ℤ → ShellField d) :=
  {ω | α * T / 14 < ((Finset.range T).filter fun t ↦ ω ∈ maskedFail G d₁ F t x).card}

/-- The sum of the three indicators at the cell of centre `x`. -/
@[expose] noncomputable def truncMark (G : BlockGrid) (d₁ T : ℕ) (α : ℝ) (F : ℕ → Vec d → Set (ℤ → ShellField d))
    (S : Set (ℤ → ShellField d)) (x : Vec d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  {_ω | ManyShallow G d₁ T α x}.indicator 1 ω + ((manyFail G d₁ T α F x).indicator 1 ω + S.indicator 1 ω)

theorem one_le_truncMark {G : BlockGrid} {d₁ T : ℕ} {α : ℝ} {F : ℕ → Vec d → Set (ℤ → ShellField d)}
    {S : Set (ℤ → ShellField d)} {x : Vec d} {ω : ℤ → ShellField d}
    (h : ManyShallow G d₁ T α x ∨ ω ∈ manyFail G d₁ T α F x ∨ ω ∈ S) : 1 ≤ truncMark G d₁ T α F S x ω := by
  unfold truncMark
  rcases h with h | h | h
  · rw [Set.indicator_of_mem (show ω ∈ {_ω | ManyShallow G d₁ T α x} from h)]; exact le_self_add
  · rw [Set.indicator_of_mem h]; exact le_add_left le_self_add
  · rw [Set.indicator_of_mem h]; exact le_add_left le_add_self

/-- A count of measurable events. -/
theorem measurableSet_manyFail {G : BlockGrid} {d₁ T : ℕ} {α : ℝ} {F : ℕ → Vec d → Set (ℤ → ShellField d)}
    {m : MeasurableSpace (ℤ → ShellField d)} {x : Vec d} (hF : ∀ t, MeasurableSet (F t x)) :
    MeasurableSet (manyFail G d₁ T α F x) := by
  classical
  have h1 (t : ℕ) : MeasurableSet (maskedFail G d₁ F t x) := (MeasurableSet.const _).inter (hF t)
  have h2 : Measurable fun ω : ℤ → ShellField d ↦
      ((∑ t ∈ Finset.range T, (maskedFail G d₁ F t x).indicator (fun _ ↦ 1) ω : ℕ) : ℝ) :=
    measurable_from_top.comp (Finset.measurable_fun_sum _ fun t _ ↦ measurable_const.indicator (h1 t))
  convert measurableSet_lt (measurable_const (a := α * T / 14)) h2 using 1
  ext ω
  simp only [manyFail, Set.mem_ofPred_eq, Finset.card_filter, Set.indicator_apply]

/-- The marked masses of the cells of `A_*` on the event of the first scales. -/
theorem measurable_topEvent_mul_sum [NeZero d] (M : ABKModel d) (γ c₂ : ℝ) (d₁ C₀ r m : ℕ) {L : ℤ} (hL : L ≤ -2)
    {w : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞} (hw : ∀ p, Measurable[completedSigma M] (w p)) :
    Measurable[completedSigma M] fun ω ↦ (topEvent (d := d) γ c₂ d₁ C₀ r m).indicator 1 ω *
      ∑ p ∈ (finite_cellIndex d L (-2)).toFinset, viscousMeasure M ω none (cube (latticePt L p) L) * w p ω := by
  have h1 : MeasurableSet[completedSigma M] (topEvent (d := d) γ c₂ d₁ C₀ r m) :=
    ladderSigma_le M d₁ 0 _ _ (measurableSet_topEvent M γ c₂ C₀ r m 0 le_rfl)
  have h2 (p) (hp : p ∈ (finite_cellIndex d L (-2)).toFinset) :
      Measurable[completedSigma M] fun ω ↦ viscousMeasure M ω none (cube (latticePt L p) L) := by
    have h3 := (cube_cellPartition hL (0 : Vec d)).2.1 p ((Set.Finite.mem_toFinset _).1 hp)
    rw [zero_add] at h3
    exact measurable_viscousMeasure M (measurableSet_cube _ _)
      (h3.trans (TwoLevel.chainA_cube_subset 0 (by norm_num)))
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  exact (measurable_one.indicator h1).mul (Finset.measurable_fun_sum _ fun p hp ↦ (h2 p hp).mul (hw p))

theorem measurable_truncMark {m : MeasurableSpace (ℤ → ShellField d)} {G : BlockGrid} {d₁ T : ℕ} {α : ℝ}
    {F : ℕ → Vec d → Set (ℤ → ShellField d)} {S : Set (ℤ → ShellField d)} {x : Vec d}
    (hF : ∀ t, MeasurableSet (F t x)) (hS : MeasurableSet S) : Measurable (truncMark G d₁ T α F S x) :=
  (measurable_one.indicator (MeasurableSet.const _)).add
    ((measurable_one.indicator (measurableSet_manyFail hF)).add (measurable_one.indicator hS))

/-- `(3/2)^T e^{-100 T/14} ≤ e^{-2T}`, with the factor of the count. -/
private theorem rate_count {lam α : ℝ} (hlα : 100 ≤ lam * α) {T n : ℕ} (hlam : 0 ≤ lam) (hn : α * T / 14 < n) :
    Real.exp (5 * T) ≤ Real.exp lam ^ n := by
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_right hn.le hlam
  have h2 := mul_le_mul_of_nonneg_right hlα (Nat.cast_nonneg (α := ℝ) T)
  linarith

private theorem rate_three_halves (T : ℕ) : (3 / 2 : ℝ) ^ T ≤ Real.exp T := by
  rw [show (T : ℝ) = T * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) T

/-- The number of cells times the square root of the probability. -/
private theorem rate_cells (d K N T : ℕ) (hd : 1 ≤ d) (hK : K ≤ 2 * (T * N)) (hN : 1 ≤ N) :
    (3 : ℝ) ^ (d * K) * (3 * (3 : ℝ) ^ (-(100 * d * T * N : ℝ))) ^ (1 / 2 : ℝ) ≤ 2 * Real.exp (-(2 * T)) := by
  have h3 : (3 * (3 : ℝ) ^ (-(100 * d * T * N : ℝ))) ^ (1 / 2 : ℝ) ≤ 2 * (3 : ℝ) ^ (-(50 * d * T * N : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num)]
    refine mul_le_mul ?_ (le_of_eq (by congr 1; ring)) (by positivity) (by norm_num)
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
    norm_num
  have h4 : (3 : ℝ) ^ (d * K) ≤ (3 : ℝ) ^ (2 * d * T * N : ℝ) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : d * K ≤ 2 * d * T * N := (Nat.mul_le_mul_left d hK).trans_eq (by ring)
    exact_mod_cast this
  have h5 : (3 : ℝ) ^ (2 * d * T * N : ℝ) * (3 : ℝ) ^ (-(50 * d * T * N : ℝ)) ≤ Real.exp (-(2 * T)) := by
    rw [← Real.rpow_add three_pos, Real.rpow_def_of_pos three_pos, Real.exp_le_exp]
    have hlog : 1 ≤ Real.log 3 :=
      (Real.le_log_iff_exp_le three_pos).2 (Real.exp_one_lt_d9.le.trans (by norm_num))
    have h6 : (T : ℝ) ≤ d * T * N := by
      have : T * 1 ≤ T * (d * N) := Nat.mul_le_mul_left _ (Nat.mul_pos hd hN)
      have h7 : (T : ℝ) ≤ T * (d * N) := by exact_mod_cast (mul_one T).symm.le.trans this
      linarith
    have h7 := mul_le_mul_of_nonneg_right hlog ((Nat.cast_nonneg (α := ℝ) T).trans h6)
    linarith
  calc _ ≤ (3 : ℝ) ^ (2 * d * T * N : ℝ) * (2 * (3 : ℝ) ^ (-(50 * d * T * N : ℝ))) := by gcongr
    _ = 2 * ((3 : ℝ) ^ (2 * d * T * N : ℝ) * (3 : ℝ) ^ (-(50 * d * T * N : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by norm_num)

/-- An exponential moment bounds the terms with a large count. -/
private theorem moment_count_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X W : Ω → ℝ≥0∞} {T : ℕ} {B : ℝ}
    {s : ℕ} (hs : s ≤ T) (hB : 0 ≤ B) (h : ∀ ω, ENNReal.ofReal (Real.exp (5 * T)) * X ω ≤ W ω)
    (hW : ∫⁻ ω, W ω ∂P ≤ ENNReal.ofReal ((3 / 2) ^ s * B)) :
    ∫⁻ ω, X ω ∂P ≤ ENNReal.ofReal (B * Real.exp (-(2 * T))) := by
  have h1 : ENNReal.ofReal (Real.exp (5 * T)) * ∫⁻ ω, X ω ∂P ≤ ENNReal.ofReal ((3 / 2) ^ s * B) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (lintegral_mono h).trans hW
  have h2 := mul_le_mul_right h1 (ENNReal.ofReal (Real.exp (-(5 * T))))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h2
  refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
  have h3 : (3 / 2 : ℝ) ^ s ≤ Real.exp T :=
    (pow_le_pow_right₀ (by norm_num) hs).trans (rate_three_halves T)
  calc _ ≤ Real.exp (-(5 * T)) * (Real.exp T * B) := by gcongr
    _ = B * Real.exp (-(4 * T)) := by rw [← mul_assoc, ← Real.exp_add, mul_comm]; congr 2; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
      have := Nat.cast_nonneg (α := ℝ) T
      linarith

/-- **The truncated bound at a viscosity.** -/
theorem lintegral_truncated_le [NeZero d] (M : ABKModel d) {C₂ γ c₂ lam α : ℝ} (hC₂ : 0 ≤ C₂)
    (h2m : ∫⁻ ω, viscousMeasure M ω none (cube 0 0) ^ 2 ∂completedLaw M ≤ ENNReal.ofReal C₂) (hlam : 0 ≤ lam)
    (hlα : 100 ≤ lam * α) {G : BlockGrid} {d₁ T : ℕ} (hs1 : 1 ≤ G.s₁) (hs : G.s₁ ≤ G.M) (hT : 1 ≤ T)
    (hr : G.r ≤ G.M * G.H) {F : ℕ → Vec d → Set (ℤ → ShellField d)}
    (hF : ∀ t x y, cellOf (G.buf t) x = cellOf (G.buf t) y → F t x = F t y)
    (hFm : ∀ t x, MeasurableSet[completedSigma M] (F t x))
    (hcore : ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
        coreTrace M (ENNReal.ofReal (Real.exp lam - 1)) G d₁ F T ω ∂completedLaw M ≤
      ENNReal.ofReal ((3 / 2) ^ (T - 1) * (Real.sqrt C₂ * Real.exp lam)))
    (hramp : rampMoment M γ c₂ lam G d₁ T ≤
      ENNReal.ofReal ((3 / 2) ^ T) * ENNReal.ofReal (Real.sqrt C₂ * Real.exp lam))
    {S : (Fin d → ℤ) → Set (ℤ → ShellField d)} (hSm : ∀ p, MeasurableSet[completedSigma M] (S p))
    (hS : ∀ p, completedLaw M (S p) ≤ ENNReal.ofReal (3 * (3 : ℝ) ^ (-(100 * d * T * G.M * G.H : ℝ)))) :
    ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
        ∑ p ∈ (finite_cellIndex d (G.top T - 2) (-2)).toFinset,
          viscousMeasure M ω none (cube (latticePt (G.top T - 2) p) (G.top T - 2)) *
            truncMark G d₁ T α F (S p) (latticePt (G.top T - 2) p) ω ∂completedLaw M ≤
      ENNReal.ofReal (2 * Real.sqrt C₂ * (Real.exp lam + 1) * Real.exp (-(2 * T))) := by
  classical
  set E := topEvent (d := d) γ c₂ d₁ (d₁ + 4) G.r G.M
  set L : ℤ := G.top T - 2 with hL
  set Z := (finite_cellIndex d L (-2)).toFinset
  set a := ENNReal.ofReal (Real.exp lam - 1) with ha
  set B := Real.sqrt C₂ * Real.exp lam with hB
  let V (p : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ := viscousMeasure M ω none (cube (latticePt L p) L)
  have ha1 : 1 + a = ENNReal.ofReal (Real.exp lam) := one_add_exp_sub hlam
  have hL2 : L ≤ -2 := by have := G.top_le T; lia
  have hLb (t : ℕ) (ht : t < T) : L ≤ G.buf t := by
    have h8 := (G.top_strictAnti (by lia)).antitone (show t + 1 ≤ T from ht)
    have h9 := G.top_succ_add_le hs1 t
    lia
  have hA : cube (0 : Vec d) (-2) ⊆ cube 0 0 := TwoLevel.chainA_cube_subset 0 (by norm_num)
  have hsub (p) (hp : p ∈ Z) : cube (latticePt L p) L ⊆ cube (0 : Vec d) (-2) := by
    have h1 := (cube_cellPartition hL2 (0 : Vec d)).2.1 p ((Set.Finite.mem_toFinset _).1 hp)
    rwa [zero_add] at h1
  have hVm (p) (hp : p ∈ Z) : Measurable[completedSigma M] (V p) :=
    measurable_viscousMeasure M (measurableSet_cube _ _) ((hsub p hp).trans hA)
  have hterm {A : (Fin d → ℤ) → Set (ℤ → ShellField d)} (hAm : ∀ p, MeasurableSet[completedSigma M] (A p)) :
      Measurable[completedSigma M] fun ω ↦ E.indicator 1 ω * ∑ p ∈ Z, V p ω * (A p).indicator 1 ω := by
    refine measurable_topEvent_mul_sum M γ c₂ d₁ (d₁ + 4) G.r G.M hL2 fun p ↦ ?_
    have h1 := hAm p
    let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    exact measurable_one.indicator h1
  -- the three terms
  have h1 : ∫⁻ ω, E.indicator 1 ω * ∑ p ∈ Z, V p ω *
      {_ω | ManyShallow G d₁ T α (latticePt L p)}.indicator 1 ω ∂completedLaw M ≤
        ENNReal.ofReal (B * Real.exp (-(2 * T))) := by
    refine moment_count_le (T := T) (s := T) le_rfl (by positivity) (W := fun ω ↦ E.indicator 1 ω *
      ∫⁻ x, rampWeight a G.buf G.top d₁ T x ∂viscousMeasure M ω none) (fun ω ↦ ?_)
      (hramp.trans_eq (ENNReal.ofReal_mul (by positivity)).symm)
    rw [mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_right (le_trans ?_ (setLIntegral_le_lintegral (cube 0 (-2)) _)) _
    rw [setLIntegral_eq_sum_cells (viscousMeasure_absolutelyContinuous M ω) hL2]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    by_cases h : ManyShallow G d₁ T α (latticePt (d := d) L p)
    · rw [Set.indicator_of_mem (show ω ∈ {_ω | ManyShallow G d₁ T α (latticePt (d := d) L p)} from h), Pi.one_apply,
        mul_one, zero_add, ← setLIntegral_const]
      refine setLIntegral_mono' (measurableSet_cube _ _) fun x hx ↦
        le_trans ?_ (pow_card_le_rampWeight hs1 (by lia) hT hx (hsub p hp hx))
      rw [ha1, ← ENNReal.ofReal_pow (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (rate_count hlα hlam h)
    · rw [Set.indicator_of_notMem (show ω ∉ {_ω | ManyShallow G d₁ T α (latticePt (d := d) L p)} from h), mul_zero,
        mul_zero]
      exact zero_le
  have h2 : ∫⁻ ω, E.indicator 1 ω * ∑ p ∈ Z, V p ω *
      (manyFail G d₁ T α F (latticePt L p)).indicator 1 ω ∂completedLaw M ≤
        ENNReal.ofReal (B * Real.exp (-(2 * T))) := by
    refine moment_count_le (T := T) (s := T - 1) (Nat.sub_le _ _) (by positivity) (fun ω ↦ ?_) hcore
    rw [mul_left_comm, Finset.mul_sum, coreTrace_eq_sum M hs hs1 hF hL2 hLb]
    refine mul_le_mul_right (Finset.sum_le_sum fun p _ ↦ ?_) _
    by_cases h : ω ∈ manyFail G d₁ T α F (latticePt L p)
    · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
      refine mul_le_mul_left (le_trans ?_ (pow_card_le_coreWeight T _ ω)) _
      rw [ha1, ← ENNReal.ofReal_pow (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (rate_count hlα hlam h)
    · rw [Set.indicator_of_notMem h, mul_zero, mul_zero]; exact zero_le
  have h3 : ∫⁻ ω, E.indicator 1 ω * ∑ p ∈ Z, V p ω * (S p).indicator 1 ω ∂completedLaw M ≤
      ENNReal.ofReal (2 * Real.sqrt C₂ * Real.exp (-(2 * T))) := by
    have hq : (0 : ℝ) ≤ 3 * (3 : ℝ) ^ (-(100 * d * T * G.M * G.H : ℝ)) := by positivity
    have hone (p) (hp : p ∈ Z) : ∫⁻ ω, V p ω * (S p).indicator 1 ω ∂completedLaw M ≤
        ENNReal.ofReal ((3 * (3 : ℝ) ^ (-(100 * d * T * G.M * G.H : ℝ))) ^ (1 / 2 : ℝ) * Real.sqrt C₂) := by
      have hm := measurable_viscousMeasure M (measurableSet_cube (0 : Vec d) 0) subset_rfl
      refine (lintegral_mono fun ω ↦ ?_).trans ((lintegral_indicator_mul_le (hSm p) hm.aemeasurable).trans ?_)
      · rw [mul_comm]
        exact mul_le_mul_right (measure_mono ((hsub p hp).trans hA)) _
      · rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hq (by norm_num), Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg hC₂ (by norm_num)]
        exact mul_le_mul' (ENNReal.rpow_le_rpow (hS p) (by norm_num)) (ENNReal.rpow_le_rpow h2m (by norm_num))
    refine (lintegral_mono fun ω ↦ mul_le_of_le_one_left zero_le
      (Set.indicator_le (fun _ _ ↦ le_rfl) ω)).trans ?_
    rw [lintegral_finsetSum (f := fun p ω ↦ V p ω * (S p).indicator 1 ω) _ fun p hp ↦ (hVm p hp).mul (by
      have h1 := hSm p
      let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
      exact measurable_one.indicator h1)]
    refine (Finset.sum_le_card_nsmul _ _ _ hone).trans ?_
    have hK : (-2 - L).toNat = G.r + T * (G.M * G.H) := by
      rw [hL, BlockGrid.top]
      have : (-2 - (-(G.r : ℤ) - T * G.M * G.H - 2)) = ((G.r + T * (G.M * G.H) : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ (finite_cellIndex d L (-2)),
      TwoLevel.ncard_cellIndex_eq_pow hL2, hK, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hMH : 1 ≤ G.M * G.H := Nat.mul_pos (by lia) (by simp [BlockGrid.H])
    have h5 := rate_cells d (G.r + T * (G.M * G.H)) (G.M * G.H) T (NeZero.one_le) (by
      have : G.M * G.H ≤ T * (G.M * G.H) := Nat.le_mul_of_pos_left _ hT
      lia) hMH
    push_cast at h5 ⊢
    rw [show (100 * d * T * (G.M * G.H) : ℝ) = 100 * d * T * G.M * G.H by ring] at h5
    calc _ = (3 : ℝ) ^ (d * (G.r + T * (G.M * G.H))) *
          (3 * (3 : ℝ) ^ (-(100 * d * T * G.M * G.H : ℝ))) ^ (1 / 2 : ℝ) * Real.sqrt C₂ := by ring
      _ ≤ 2 * Real.exp (-(2 * T)) * Real.sqrt C₂ := mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)
      _ = _ := by ring
  -- the sum
  have hsplit (ω : ℤ → ShellField d) : E.indicator 1 ω * ∑ p ∈ Z, V p ω *
      truncMark G d₁ T α F (S p) (latticePt L p) ω =
      E.indicator 1 ω * ∑ p ∈ Z, V p ω * {_ω | ManyShallow G d₁ T α (latticePt L p)}.indicator 1 ω +
      (E.indicator 1 ω * ∑ p ∈ Z, V p ω * (manyFail G d₁ T α F (latticePt L p)).indicator 1 ω +
        E.indicator 1 ω * ∑ p ∈ Z, V p ω * (S p).indicator 1 ω) := by
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [truncMark, mul_add]
  refine (lintegral_congr hsplit).trans_le ?_
  rw [lintegral_add_left (hterm fun p ↦ @MeasurableSet.const _ (completedSigma M) _),
    lintegral_add_left (hterm fun p ↦ measurableSet_manyFail fun t ↦ hFm t _)]
  refine (add_le_add h1 (add_le_add h2 h3)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hB]; ring

end ScalarMultifractal.One.Diff.Limit
