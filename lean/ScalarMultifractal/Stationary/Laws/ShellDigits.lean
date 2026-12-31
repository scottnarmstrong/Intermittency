module

public import ScalarMultifractal.Stationary.Laws.WindowEntropy
public import ScalarMultifractal.Stationary.State.Shells
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import ScalarMultifractal.Stationary.Laws.Variational

/-! # The shells and the digits of the stationary chain (Section 10b.1, Step 7)

Source: `sections/10b-heights.tex:44`. If the digits are uniform and independent of the shells, the pairs of
the shell `s = 0` of the visited cube and of the next digit are independent with the law `ρ ⊗ u`. So almost
surely the exponential moments of the window sums are bounded for a sequence of test functions, and for every
attainable law with the mean entropy `t` the law of `k` consecutive pairs has with respect to `(ρ ⊗ u)^k` the
relative entropy at most `k (d - t) log 3`, where `3^d` is the number of the digits. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Set Filter Topology InformationTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling AnomalousScaling.Exports
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ScalarMultifractal.Stationary

variable {d : ℕ} {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A]

/-- The law of `k` consecutive pairs (the shell `s = 0` of the state, the selected digit) of the chain with
the initial law `Q`. -/
@[expose] noncomputable def shellDigitLaw (val : A → Vec d) (Q : Measure (State A (ℤ → ShellField d))) (k : ℕ) :
    Measure (Fin k → ShellField d × A) :=
  (windowLaw (fun i ↦ childShells (val i)) Q k).map fun p l ↦ ((p l).1.2 0, (p l).2)

/-- The shell `s = 0` of the `j`th visited cube and the next digit. -/
private noncomputable def shellDigit (γ : ℝ) (val : A → Vec d) (k₀ : ℤ) (z : Vec d)
    (p : (ℤ → ShellField d) × (ℕ → A)) (j : ℕ) : ShellField d × A :=
  (cubeShells γ p.1 (k₀ - j) (cubeCentre val k₀ z p.2 j) 0, p.2 j)

/-- A function of `ω` and of finitely many digits is jointly measurable. -/
private theorem measurable_of_digits {Ω X V : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {Φ : Ω → V → X}
    (hΦ : ∀ v, Measurable fun ω ↦ Φ ω v) {c : (ℕ → A) → V} {j : ℕ} (hc : DependsOn c (Iio j)) :
    Measurable fun p : Ω × (ℕ → A) ↦ Φ p.1 (c p.2) := by
  have h1 : Measurable fun q : Ω × (Fin j → A) ↦ Φ q.1 (c (extendWord q.2)) :=
    measurable_from_prod_countable_left fun v ↦ hΦ (c (extendWord v))
  have h2 : Measurable fun p : Ω × (ℕ → A) ↦ (p.1, fun i : Fin j ↦ p.2 i) :=
    measurable_fst.prodMk ((measurable_word j).comp measurable_snd)
  have h3 : (fun p : Ω × (ℕ → A) ↦ Φ p.1 (c p.2)) = fun p ↦ Φ p.1 (c (extendWord fun i : Fin j ↦ p.2 i)) :=
    funext fun p ↦ congrArg (Φ p.1) (hc fun i hi ↦ by simp [extendWord, mem_Iio.1 hi])
  rw [h3]
  exact h1.comp h2

private theorem measurable_shellDigit (γ : ℝ) (val : A → Vec d) (k₀ : ℤ) (z : Vec d) :
    Measurable (shellDigit γ val k₀ z) := by
  refine measurable_pi_iff.2 fun j ↦ ?_
  have hc : DependsOn (fun α ↦ cubeCentre val k₀ z α j) (Iio j) := fun _ _ h ↦
    congrArg (z + ·) (Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.1 hi)])
  have h1 := measurable_of_digits (Φ := fun ω w ↦ cubeShells γ ω (k₀ - j) w 0)
    (fun w ↦ measurable_cubeShells γ (k₀ - j) w 0) hc
  exact h1.prodMk ((measurable_pi_apply j).comp measurable_snd)

/-- **The pairs are independent with the law `ρ ⊗ u`.** -/
private theorem map_shellDigit (M : ABKModel d) (val : A → Vec d) (k₀ : ℤ) (z : Vec d) :
    (M.P.toMeasure.prod (uniformAddress A : Measure (ℕ → A))).map (shellDigit M.gamma val k₀ z) =
      Measure.infinitePi fun _ : ℕ ↦ (ShellField.zeroShellLaw M.P).toMeasure.prod (uniformDigit A) := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hE : MeasurableSet (Set.pi (s : Set ℕ) t) := .pi s.countable_toSet fun j _ ↦ ht j
  have hm := measurable_shellDigit M.gamma val k₀ z
  let g (j : ℕ) (a : A) : ℝ≥0∞ := (ShellField.zeroShellLaw M.P).toMeasure ((·, a) ⁻¹' t j)
  have hin (α : ℕ → A) : M.P.toMeasure ((·, α) ⁻¹' (shellDigit M.gamma val k₀ z ⁻¹' Set.pi (s : Set ℕ) t)) =
      ∏ j ∈ s, g j (α j) := by
    have h1 : (·, α) ⁻¹' (shellDigit M.gamma val k₀ z ⁻¹' Set.pi (s : Set ℕ) t) =
        ⋂ j ∈ s, (fun ω ↦ cubeShells M.gamma ω (k₀ - (j : ℕ)) (cubeCentre val k₀ z α j) 0) ⁻¹'
          ((·, α j) ⁻¹' t j) := by
      ext ω
      simp [shellDigit, Set.mem_pi]
    have hsec (j : ℕ) : MeasurableSet ((·, α j) ⁻¹' t j : Set (ShellField d)) := measurable_prodMk_right (ht j)
    rw [h1, (iIndepFun_cubeShells M M.gamma k₀ 0 fun j ↦ cubeCentre val k₀ z α j).measure_inter_preimage_eq_mul s
      fun j _ ↦ hsec j]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Measure.map_apply (measurable_cubeShells _ _ _ _) (hsec j), map_cubeShells]
  rw [Measure.map_apply hm hE, Measure.prod_apply_symm (hm hE), lintegral_congr hin]
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformDigit A) (X := g) fun j ↦ measurable_of_countable _
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun s (fun j (α : ℕ → A) ↦ g j (α j)) hind fun j ↦
    (measurable_of_countable (g j)).comp (measurable_pi_apply j)).trans (Finset.prod_congr rfl fun j _ ↦ ?_)
  rw [Measure.prod_apply_symm (ht j), ← lintegral_map (measurable_of_countable (g j)) (measurable_pi_apply j),
    Measure.infinitePi_map_eval]

/-- Almost surely the exponential moments of the window sums of `f` grow at most as in the mean. -/
private theorem ae_log_integral_exp_le (M : ABKModel d) (val : A → Vec d) (k₀ : ℤ) (z : Vec d) {k : ℕ}
    (hk : k ≠ 0) (f : (Fin k → ShellField d × A) →ᵇ ℝ) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ n : ℕ in atTop,
      Real.log (∫ α, Real.exp ((k : ℝ)⁻¹ * ∑ j ∈ Finset.range (blockCount k n * k),
        f fun l ↦ shellDigit M.gamma val k₀ z (ω, α) (j + l)) ∂(uniformAddress A : Measure (ℕ → A))) ≤
      blockCount k n * Real.log (∫ p, Real.exp (f p)
        ∂(Measure.pi fun _ : Fin k ↦ (ShellField.zeroShellLaw M.P).toMeasure.prod (uniformDigit A))) +
          2 * Real.log ((n : ℝ) + 1) := by
  set π := (ShellField.zeroShellLaw M.P).toMeasure.prod (uniformDigit A)
  set c := ∫ p, Real.exp (f p) ∂(Measure.pi fun _ : Fin k ↦ π)
  have hexp {E : Type _} [MeasurableSpace E] (κ : Measure E) [IsProbabilityMeasure κ] {g : E → ℝ} {B : ℝ}
      (hg : Measurable g) (hB : ∀ e, |g e| ≤ B) : Integrable (fun e ↦ Real.exp (g e)) κ :=
    .of_bound hg.exp.aestronglyMeasurable (Real.exp B) (.of_forall fun e ↦ by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hB e)))
  have hfm : Measurable f := f.continuous.measurable
  have hc : 0 < c := integral_exp_pos (hexp _ hfm f.norm_coe_le_norm)
  let S (n : ℕ) (y : ℕ → ShellField d × A) : ℝ :=
    (k : ℝ)⁻¹ * ∑ j ∈ Finset.range (blockCount k n * k), f fun l ↦ y (j + l)
  have hSm (n : ℕ) : Measurable (S n) :=
    (Finset.measurable_fun_sum _ fun j _ ↦ hfm.comp (by fun_prop)).const_mul _
  have hSB (n : ℕ) (y : ℕ → ShellField d × A) : |S n y| ≤ (k : ℝ)⁻¹ * ((blockCount k n * k : ℕ) * ‖f‖) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ ‖f‖ fun j _ ↦ f.norm_coe_le_norm _).trans_eq ?_)) (by positivity)
    rw [Finset.card_range, nsmul_eq_mul]
  have hZ := measurable_shellDigit M.gamma val k₀ z
  let Y (n : ℕ) (p : (ℤ → ShellField d) × (ℕ → A)) : ℝ := Real.exp (S n (shellDigit M.gamma val k₀ z p))
  have hY (n : ℕ) : Integrable (Y n) (M.P.toMeasure.prod (uniformAddress A : Measure (ℕ → A))) :=
    hexp _ ((hSm n).comp hZ) fun p ↦ hSB n _
  have hYi (n : ℕ) : ∫ ω, ∫ α, Y n (ω, α) ∂(uniformAddress A : Measure (ℕ → A)) ∂M.P.toMeasure ≤
      c ^ blockCount k n := by
    rw [← integral_prod _ (hY n)]
    have h1 := integral_map (μ := M.P.toMeasure.prod (uniformAddress A : Measure (ℕ → A))) hZ.aemeasurable
      (hSm n).exp.aestronglyMeasurable
    rw [map_shellDigit] at h1
    exact h1.symm.trans_le (integral_exp_windows_le hk hfm f.norm_coe_le_norm _)
  have hae := ae_eventually_le_sq (μ := M.P.toMeasure)
    (X := fun n ω ↦ (c ^ blockCount k n)⁻¹ * ∫ α, Y n (ω, α) ∂(uniformAddress A : Measure (ℕ → A)))
    (fun n ω ↦ mul_nonneg (by positivity) (integral_nonneg fun α ↦ (Real.exp_pos _).le))
    (fun n ↦ (hY n).integral_prod_left.const_mul _) fun n ↦ by
      rw [integral_const_mul, inv_mul_le_iff₀ (pow_pos hc _), mul_one]
      exact hYi n
  filter_upwards [hae] with ω hω
  filter_upwards [hω] with n hn
  have hpos : 0 < ∫ α, Y n (ω, α) ∂(uniformAddress A : Measure (ℕ → A)) :=
    integral_exp_pos (hexp _ (((hSm n).comp hZ).comp measurable_prodMk_left) fun α ↦ hSB n _)
  rw [inv_mul_le_iff₀ (pow_pos hc _)] at hn
  refine (Real.log_le_log hpos hn).trans_eq ?_
  have hn1 : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  rw [Real.log_mul (pow_pos hc _).ne' hn1, Real.log_pow, Real.log_pow]
  norm_num

/-- **The relative entropy of the shells and the digits.** Almost surely, for every law `P` of the address and
every attainable law `Q`, on one event of probability one for all `k`. -/
theorem ae_klDiv_shellDigitLaw_le (M : ABKModel d) (val : A → Vec d) (k₀ : ℤ) (z : Vec d) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ (P : AddressLaw A) (Q : ProbabilityMeasure (State A (ℤ → ShellField d))),
      IsAttainable (fun i ↦ childShells (val i)) (P, cubeShells M.gamma ω k₀ z) Q → ∀ k : ℕ,
        klDiv (shellDigitLaw val (Q : Measure (State A (ℤ → ShellField d))) k)
          (Measure.pi fun _ ↦ (ShellField.zeroShellLaw M.P).toMeasure.prod (uniformDigit A)) ≤
          ENNReal.ofReal (k * (Real.log 3 * (Real.logb 3 (Fintype.card A) -
            ∫ y, digitEntropy y.1 ∂(Q : Measure (State A (ℤ → ShellField d)))))) := by
  choose f hf using fun k : ℕ ↦ exists_seq_klDiv_le (Fin k → ShellField d × A)
  have h : ∀ᵐ ω ∂M.P.toMeasure, ∀ k : ℕ, k ≠ 0 → ∀ i : ℕ, _ := ae_all_iff.2 fun k ↦ by
    by_cases hk : k = 0
    · exact .of_forall fun ω h ↦ absurd hk h
    · exact (ae_all_iff.2 fun i ↦ ae_log_integral_exp_le M val k₀ z hk (f k i)).mono fun ω h _ ↦ h
  filter_upwards [h] with ω hω P Q hQ k
  have hθ (i : A) : Continuous (childShells (val i)) := continuous_childShells _
  have hw := isProbabilityMeasure_windowLaw hθ (Q : Measure (State A (ℤ → ShellField d))) k
  have hcp : Continuous fun (p : Fin k → State A (ℤ → ShellField d) × A) (l : Fin k) ↦ ((p l).1.2 0, (p l).2) := by
    fun_prop
  have hmp : Measurable fun (p : Fin k → State A (ℤ → ShellField d) × A) (l : Fin k) ↦ ((p l).1.2 0, (p l).2) := by
    fun_prop
  have hV : IsProbabilityMeasure (shellDigitLaw val (Q : Measure (State A (ℤ → ShellField d))) k) := by
    unfold shellDigitLaw
    infer_instance
  refine hf k _ _ _ fun i ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · have h0 (κ : Measure (Fin 0 → ShellField d × A)) [IsProbabilityMeasure κ] (g : (Fin 0 → ShellField d × A) → ℝ) :
        ∫ p, g p ∂κ = g default := by
      rw [integral_congr_ae (.of_forall fun p ↦ congrArg g (Subsingleton.elim p default)), integral_const,
        probReal_univ, one_smul]
    rw [h0, h0, Real.log_exp]
    simp
  · let F : (Fin k → State A (ℤ → ShellField d) × A) →ᵇ ℝ := (f k i).compContinuous ⟨_, hcp⟩
    have h1 : ∫ p, f k i p ∂shellDigitLaw val (Q : Measure (State A (ℤ → ShellField d))) k =
        ∫ p, F p ∂windowLaw (fun i ↦ childShells (val i)) (Q : Measure (State A (ℤ → ShellField d))) k :=
      integral_map hmp.aemeasurable (f k i).continuous.measurable.aestronglyMeasurable
    rw [h1]
    refine integral_windowLaw_le hθ hQ hk F ((hω k hk i).mono fun n hn ↦ ?_)
    have h2 (α : ℕ → A) : windowSum (fun i ↦ childShells (val i)) (P, cubeShells M.gamma ω k₀ z) F n α =
        (k : ℝ)⁻¹ * ∑ j ∈ Finset.range (blockCount k n * k),
          f k i fun l ↦ shellDigit M.gamma val k₀ z (ω, α) (j + l) := by
      refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ congrArg (f k i) (funext fun l ↦ ?_))
      exact Prod.ext (congrFun (states_snd_cubeShells val M.gamma ω k₀ z P α (j + l)) 0) rfl
    simp only [h2]
    exact hn

end ScalarMultifractal.Stationary
