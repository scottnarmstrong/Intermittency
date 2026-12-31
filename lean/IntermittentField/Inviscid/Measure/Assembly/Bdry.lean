module

public import IntermittentField.Inviscid.Measure.Slab
public import IntermittentField.Inviscid.Measure.Test
public import IntermittentField.Inviscid.Measure.Trace
public import IntermittentField.Inviscid.Uniqueness.Variation
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Measurability in `ω`, Fatou events, and no mass lost at `∂D`

* `ivmeasB_select`: measurable subsequence indices `i_k(ω) ≥ k` with `a_{i_k(ω)}(ω) ≤ b(ω)` (07:270).
* `ivmeasA_measurable_apply`: a family of signed measures whose integrals of continuous `[0,1]`-valued functions are
  measurable in `ω` is measurable on Borel sets (closed sets by approximation, then `π`-`λ`).
* `ivmeasB_frequently_bdd`, `ivmeasB_liminf_ae` (Fatou; 07:268): a.s. `R_{ν_n}² + X_{ν_n} ≤ j` frequently for some `j`.
* `ivmeasB_bdry` (Step 5): a geometric rate for `τ^ν(N_δ(∂D))` gives test functions `φ` with `τ^ν(D̄) - ∫ φ dτ^ν ≤ ε`.
-/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling Metric Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

section

/-- **Measurable subsequence indices.** -/
theorem ivmeasB_select {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → Ω → ℝ) (ha : ∀ n, Measurable (a n))
    {G : Set Ω} (hG : MeasurableSet G) (hfr : ∀ ω ∈ G, ∃ j : ℕ, ∃ᶠ n in atTop, a n ω ≤ j) :
    ∃ (i : ℕ → Ω → ℕ) (b : Ω → ℕ), (∀ k, Measurable (i k)) ∧
      ∀ ω ∈ G, ∀ k, k ≤ i k ω ∧ a (i k ω) ω ≤ b ω := by
  classical
  have hP (j : ℕ) : MeasurableSet {ω | ω ∉ G ∨ ∃ᶠ n in atTop, a n ω ≤ j} := by
    simp only [Filter.frequently_atTop, Set.ofPred_or]
    refine hG.compl.union ?_
    simp only [Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦
      (MeasurableSet.const (N ≤ n)).inter (measurableSet_le (ha n) measurable_const)
  have hb (ω : Ω) : ∃ j : ℕ, ω ∉ G ∨ ∃ᶠ n in atTop, a n ω ≤ j := by
    by_cases h : ω ∈ G
    · obtain ⟨j, hj⟩ := hfr ω h; exact ⟨j, Or.inr hj⟩
    · exact ⟨0, Or.inl h⟩
  let b : Ω → ℕ := fun ω ↦ Nat.find (hb ω)
  have hbm : Measurable b := measurable_find hb hP
  have hbs (ω) (h : ω ∈ G) : ∃ᶠ n in atTop, a n ω ≤ b ω :=
    (Nat.find_spec (hb ω)).resolve_left (not_not.2 h)
  have hi (k : ℕ) (ω : Ω) : ∃ n : ℕ, ω ∉ G ∨ (k ≤ n ∧ a n ω ≤ b ω) := by
    by_cases h : ω ∈ G
    · obtain ⟨n, hn, hn'⟩ := (Filter.frequently_atTop.1 (hbs ω h)) k
      exact ⟨n, Or.inr ⟨hn, hn'⟩⟩
    · exact ⟨0, Or.inl h⟩
  refine ⟨fun k ω ↦ Nat.find (hi k ω), b, fun k ↦ measurable_find (hi k) fun n ↦ ?_, fun ω hω k ↦ ?_⟩
  · have : MeasurableSet {ω | k ≤ n ∧ a n ω ≤ b ω} := by
      simp only [Set.ofPred_and]
      exact (MeasurableSet.const _).inter
        (measurableSet_le (ha n) ((measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ))).comp hbm))
    exact hG.compl.union this
  · exact ((Nat.find_spec (hi k ω)).resolve_left (not_not.2 hω))

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
  {Ω : Type*} [MeasurableSpace Ω]

private theorem ivmeasA_measurable_closed (s : Ω → SignedMeasure X)
    (h : ∀ g : X → ℝ, Continuous g → (∀ x, 0 ≤ g x ∧ g x ≤ 1) → Measurable fun ω ↦ ∫ᵛ x, g x ∂•s ω)
    {C : Set X} (hC : IsClosed C) : Measurable fun ω ↦ s ω C := by
  let g : ℕ → X → ℝ := fun n x ↦ (hC.apprSeq n x : ℝ)
  have hg (n) : Continuous (g n) := NNReal.continuous_coe.comp (hC.apprSeq n).continuous
  have hg01 (n x) : 0 ≤ g n x ∧ g n x ≤ 1 :=
    ⟨NNReal.coe_nonneg _, by exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hC n x⟩
  refine measurable_of_tendsto_metrizable (fun n ↦ h (g n) (hg n) (hg01 n)) (tendsto_pi_nhds.2 fun ω ↦ ?_)
  have := ivuniq_isFiniteMeasure_variation (s ω)
  have e : ∫ᵛ x, C.indicator (fun _ ↦ (1 : ℝ)) x ∂•s ω = s ω C := by
    rw [VectorMeasure.integral_indicator_const _ hC.measurableSet]; simp
  rw [← e]
  refine VectorMeasure.tendsto_integral_of_dominated_convergence (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (fun _ ↦ (1 : ℝ)) (fun n ↦ (hg n).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hg01 n x).1]; exact (hg01 n x).2)
    (Eventually.of_forall fun x ↦ ?_)
  have := (NNReal.continuous_coe.tendsto _).comp ((tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hC)) x)
  by_cases hx : x ∈ C <;> simpa [g, hx, Function.comp_def] using this

/-- **Measurability of `ω ↦ s_ω(E)`** from that of the integrals of continuous functions with values in `[0,1]`. -/
theorem ivmeasA_measurable_apply (s : Ω → SignedMeasure X)
    (h : ∀ g : X → ℝ, Continuous g → (∀ x, 0 ≤ g x ∧ g x ≤ 1) → Measurable fun ω ↦ ∫ᵛ x, g x ∂•s ω)
    {E : Set X} (hE : MeasurableSet E) : Measurable fun ω ↦ s ω E := by
  have hu := ivmeasA_measurable_closed s h isClosed_univ
  have hgen : (inferInstance : MeasurableSpace X) = MeasurableSpace.generateFrom {s : Set X | IsClosed s} :=
    BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed
  refine MeasurableSpace.induction_on_inter (C := fun E _ ↦ Measurable fun ω ↦ s ω E)
    hgen isPiSystem_isClosed
    (by simp) (fun C hC ↦ ivmeasA_measurable_closed s h hC) (fun E hE ih ↦ ?_) (fun f hd hf ih ↦ ?_) E hE
  · simp only [VectorMeasure.of_compl hE]
    exact hu.sub ih
  · have hs (ω) : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, s ω (f i)) atTop (𝓝 (s ω (⋃ i, f i))) :=
      (VectorMeasure.hasSum_of_disjoint_iUnion hf hd).tendsto_sum_nat
    exact measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum _ fun i _ ↦ ih i)
      (tendsto_pi_nhds.2 hs)

end

/-- **Fatou**: bounded first moments give a finite lower limit almost surely. -/
theorem ivmeasB_frequently_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℝ}
    (ha : ∀ n, Measurable (a n)) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h : ∀ n, ∫⁻ ω, ENNReal.ofReal (a n ω) ∂P ≤ B) :
    ∀ᵐ ω ∂P, ∃ j : ℕ, ∃ᶠ n in atTop, a n ω ≤ j := by
  have hm (n) : Measurable fun ω ↦ ENNReal.ofReal (a n ω) := ENNReal.measurable_ofReal.comp (ha n)
  have hle : ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (a n ω)) atTop ∂P ≤ B :=
    (lintegral_liminf_le hm).trans (liminf_le_of_frequently_le' (Frequently.of_forall h))
  filter_upwards [ae_lt_top' (Measurable.liminf hm).aemeasurable (ne_top_of_le_ne_top hB hle)] with ω hω
  obtain ⟨j, hj⟩ := ENNReal.exists_nat_gt hω.ne
  refine ⟨j, (frequently_lt_of_liminf_lt (by isBoundedDefault) hj).mono fun n hn ↦ ?_⟩
  rw [← ENNReal.ofReal_natCast] at hn
  exact ((ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).1 hn.le)

/-- `R² + X` is frequently bounded by an integer, from `L²` of `R` and the exponential moment of `X`. -/
theorem ivmeasB_liminf_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (R X : ℕ → Ω → ℝ)
    (hR : ∀ n, Measurable (R n)) (hX : ∀ n, Measurable (X n)) (hR0 : ∀ n ω, 0 ≤ R n ω) {c : ℝ}
    (hc : 0 < c) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h1 : ∀ n, ∫⁻ ω, ENNReal.ofReal (R n ω) ^ (2 : ℝ) ∂P ≤ B)
    (h2 : ∀ n, ∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (c * X n ω)) ∂P ≤ B) :
    ∀ᵐ ω ∂P, ∃ j : ℕ, ∃ᶠ n in atTop, R n ω ^ 2 + X n ω ≤ j := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set K : ℝ := 1 / (c * Real.log 3) with hK
  have hK0 : 0 < K := by positivity
  have hpt (n ω) : ENNReal.ofReal (R n ω ^ 2 + X n ω) ≤ ENNReal.ofReal (R n ω) ^ (2 : ℝ) +
      ENNReal.ofReal K * ENNReal.ofReal ((3 : ℝ) ^ (c * X n ω)) := by
    have hX1 : X n ω ≤ K * (3 : ℝ) ^ (c * X n ω) := by
      have := Real.add_one_le_exp (Real.log 3 * (c * X n ω))
      rw [← Real.rpow_def_of_pos (by norm_num)] at this
      have h3 : c * Real.log 3 * X n ω ≤ (3 : ℝ) ^ (c * X n ω) := by nlinarith
      rw [hK, one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      nlinarith
    rw [← ENNReal.ofReal_mul hK0.le, ENNReal.ofReal_rpow_of_nonneg (hR0 n ω) (by norm_num),
      ← ENNReal.ofReal_add (Real.rpow_nonneg (hR0 n ω) _) (mul_nonneg hK0.le (Real.rpow_nonneg (by norm_num) _))]
    exact ENNReal.ofReal_le_ofReal (by rw [Real.rpow_two]; linarith)
  refine ivmeasB_frequently_bdd (a := fun n ω ↦ R n ω ^ 2 + X n ω)
    (fun n ↦ ((hR n).pow_const 2).add (hX n)) (B := B + ENNReal.ofReal K * B)
    (ENNReal.add_ne_top.2 ⟨hB, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB⟩) fun n ↦ ?_
  calc ∫⁻ ω, ENNReal.ofReal (R n ω ^ 2 + X n ω) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (R n ω) ^ (2 : ℝ) +
          ENNReal.ofReal K * ENNReal.ofReal ((3 : ℝ) ^ (c * X n ω))) ∂P := lintegral_mono (hpt n)
    _ = ∫⁻ ω, ENNReal.ofReal (R n ω) ^ (2 : ℝ) ∂P +
          ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (c * X n ω)) ∂P := by
        have hm : Measurable fun ω ↦ ENNReal.ofReal (R n ω) ^ (2 : ℝ) :=
          (ENNReal.measurable_ofReal.comp (hR n)).pow_const _
        have hm2 : Measurable fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^ (c * X n ω)) :=
          ENNReal.measurable_ofReal.comp (measurable_const.pow ((hX n).const_mul c))
        rw [lintegral_add_left hm, lintegral_const_mul _ hm2]
    _ ≤ _ := add_le_add (h1 n) (by gcongr; exact h2 n)

section

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- A point of `D̄` at sup-distance `< δ` from the boundary of `D` lies in `N_δ(∂D)`. -/
private theorem ivmeasB_mem_nbhd {x : Vec d} {δ : ℝ} (hx : x ∈ closedBall (0 : Vec d) (1 / 2))
    (h : 1 / 2 - δ < ‖x‖) (hx0 : 0 < ‖x‖) : x ∈ ivmeasA_nbhd 0 (1 / 2) δ := by
  have hx1 : ‖x‖ ≤ 1 / 2 := by simpa using hx
  refine Metric.mem_thickening_iff.2 ⟨(1 / (2 * ‖x‖)) • x, ?_, ?_⟩
  · rw [frontier_ball _ (by norm_num), mem_sphere_zero_iff_norm, norm_smul, norm_div, norm_one,
      Real.norm_of_nonneg (by positivity)]
    field_simp
  · have ht : 1 ≤ 1 / (2 * ‖x‖) := by rw [le_div_iff₀ (by positivity)]; linarith
    have e : x - (1 / (2 * ‖x‖)) • x = (1 - 1 / (2 * ‖x‖)) • x := by rw [sub_smul, one_smul]
    have : ‖x - (1 / (2 * ‖x‖)) • x‖ = 1 / 2 - ‖x‖ := by
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      field_simp
      ring
    rw [dist_eq_norm, this]; linarith

/-- **No mass at `∂D`**: a geometric bound `τ^{ν_k}(N_δ(∂D)) ≤ A 3^{-κ j}` for `δ ≤ 3^{-j}`, `j ≥ J`
(from (e.inv.faces.pathwise)) gives test functions `φ` with `τ^{ν_k}(D̄) - ∫ φ dτ^{ν_k} ≤ ε`. -/
theorem ivmeasB_bdry (M : ABKModel d) (ν : ℕ → {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) {A κ : ℝ}
    {J : ℕ} (hκ : 0 < κ)
    (hpath : ∀ j : ℕ, J ≤ j → ∀ k, ∀ δ : ℝ, δ ≤ (3 : ℝ) ^ (-(j : ℤ)) →
      ivmeasA_tau M (ν k) ω (ivmeasA_nbhd 0 (1 / 2) δ) ≤ ENNReal.ofReal (A * (3 : ℝ) ^ (-κ * (j : ℝ)))) :
    ∀ ε > 0, ∃ φ, ivmeasA_IsTest φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      ∀ᶠ k in atTop, (ivmeasA_trace M (ν k) ω).real Set.univ - ∫ x, φ x ∂ivmeasA_trace M (ν k) ω ≤ ε := by
  intro ε hε
  have htend : Tendsto (fun j : ℕ ↦ A * (3 : ℝ) ^ (-κ * (j : ℝ))) atTop (𝓝 0) := by
    have h3 : ((3 : ℝ) ^ (-κ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _) h3).const_mul A
    rw [mul_zero] at this
    refine this.congr fun j ↦ ?_
    rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  obtain ⟨j, hj, hjJ⟩ := ((htend.eventually (gt_mem_nhds hε)).and
    (eventually_ge_atTop (max J 1))).exists
  have hδ : (0 : ℝ) < (3 : ℝ) ^ (-(j : ℤ)) := by positivity
  have hδ1 : (3 : ℝ) ^ (-(j : ℤ)) ≤ 1 / 3 := by
    rw [zpow_neg, zpow_natCast, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by
      calc (3 : ℝ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ j := pow_le_pow_right₀ (by norm_num) (le_trans (le_max_right _ _) hjJ))
  obtain ⟨φ, hφ, h01, h1⟩ := ivmeasA_cutoff (d := d) (δ := (3 : ℝ) ^ (-(j : ℤ)) / 2) (by positivity)
    (by linarith)
  refine ⟨φ, hφ, h01, Filter.Eventually.of_forall fun k ↦ ?_⟩
  set τ := ivmeasA_trace M (ν k) ω
  set N := ivmeasA_nbhd (0 : Vec d) (1 / 2) ((3 : ℝ) ^ (-(j : ℤ)))
  have hφi : Integrable φ τ := Integrable.of_bound hφ.1.continuous.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (h01 x).1]; exact (h01 x).2)
  have hN : MeasurableSet N := Metric.isOpen_thickening.measurableSet
  have e : τ.real Set.univ - ∫ x, φ x ∂τ = ∫ x, (1 - φ x) ∂τ := by
    rw [integral_sub (integrable_const _) hφi, integral_const]; simp
  have hle : ∫ x, (1 - φ x) ∂τ ≤ ∫ x, N.indicator (fun _ ↦ (1 : ℝ)) x ∂τ := by
    refine integral_mono_ae ((integrable_const _).sub hφi) ((integrable_const (1 : ℝ)).indicator hN) ?_
    filter_upwards [(ae_iff.2 (ivmeasA_trace_compl M (ν k) ω) : ∀ᵐ x ∂τ, x ∈ closedBall (0 : Vec d) (1 / 2))]
      with x hx
    by_cases hφx : φ x = 1
    · simp [hφx]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    · have : 1 / 2 - (3 : ℝ) ^ (-(j : ℤ)) / 2 < ‖x‖ := by
        by_contra hcon
        exact hφx (h1 x (by rw [mem_closedBall, dist_zero_right]; linarith))
      have hxN := ivmeasB_mem_nbhd (δ := (3 : ℝ) ^ (-(j : ℤ))) hx (by linarith) (by linarith)
      rw [Set.indicator_of_mem hxN]
      linarith [(h01 x).1]
  rw [e]
  refine hle.trans ?_
  rw [integral_indicator_const _ hN, smul_eq_mul, mul_one, Measure.real, ivmeasA_trace_apply M (ν k) ω hN]
  have := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hpath j (le_trans (le_max_left _ _) hjJ) k _ le_rfl))
  refine this.trans ?_
  rw [ENNReal.toReal_ofReal']
  exact max_le hj.le hε.le

end

end IntermittentField
