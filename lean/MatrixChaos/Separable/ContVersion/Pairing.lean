module

public import MatrixChaos.Frozen.Defs.IsContJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.energyM
public import MatrixChaos.Frozen.Defs.sepM
import MatrixChaos.Common.ContMart.L2.Doob
import MatrixChaos.Separable.Mart.Moments
import MatrixChaos.Separable.Version.Martingale
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! # Continuity in `t` of the pairings of the separable chaos

`sections/08-pf-separable.tex:12`: for a version of `E` which is continuous in `t`, `M_t(f)` and
`∫ f d𝓜_t` are continuous in `t`, by Doob's inequality and dominated convergence. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set TopologicalSpace
open scoped NNReal ENNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀} {β : ℝ}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- For a continuous version and an integrable `f`, almost surely on each time interval `[0, T]`
the squared entries of `E'_t(x)` are bounded by a function of `x` which is integrable
against `|f|`. -/
theorem ae_exists_integrable_dominating_contVersion (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsContJointVersion hX β E') (hf : Integrable f) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, (∀ x, 0 ≤ g x) ∧
      Integrable (fun x => |f x| * g x) ∧ ∀ t ≤ T, ∀ x, ∑ i, ∑ j, E' t ω x i j ^ 2 ≤ g x := by
  -- the supremum over `[0, N]`, computed on a countable dense set of times
  have (N : ℕ) : Nonempty (Iic (N : ℝ≥0)) := ⟨⟨0, bot_le (a := (N : ℝ≥0))⟩⟩
  let S (N : ℕ) (i j : Fin d) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
    ⨆ n, ‖E' (denseSeq (Iic (N : ℝ≥0)) n) ω x i j‖ₑ ^ 2
  have hentry (i j : Fin d) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
      Continuous fun t => E' t ω x i j := (hE'.2.1 ω x).matrix_elem i j
  have hsq (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hSm (N : ℕ) (i j : Fin d) : Measurable (Function.uncurry (S N i j)) := by
    refine Measurable.iSup fun n => (Measurable.enorm ?_).pow_const 2
    let τ : ℝ≥0 := denseSeq (Iic (N : ℝ≥0)) n
    have h : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) => E' τ p.1 p.2 :=
      hE'.1.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact (h.eval (a := i)).eval
  have hle (N : ℕ) (i j : Fin d) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0)
      (ht : t ≤ N) : ‖E' t ω x i j‖ₑ ^ 2 ≤ S N i j ω x := by
    exact (denseRange_denseSeq (Iic (N : ℝ≥0))).induction_on
      (p := fun s : Iic (N : ℝ≥0) => ‖E' s ω x i j‖ₑ ^ 2 ≤ S N i j ω x) ⟨t, ht⟩
      (isClosed_le ((ENNReal.continuous_pow 2).comp (continuous_enorm.comp
        ((hentry i j ω x).comp continuous_subtype_val))) continuous_const)
      fun n => le_iSup (fun n => ‖E' (denseSeq (Iic (N : ℝ≥0)) n) ω x i j‖ₑ ^ 2) n
  have hfin (N : ℕ) (i j : Fin d) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) : S N i j ω x ≠ ⊤ := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := N)).exists_bound_of_continuousOn
      (hentry i j ω x).continuousOn
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (C ^ 2)) ENNReal.ofReal_ne_top <|
      iSup_le fun n => ?_
    rw [hsq, ← sq_abs]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _)
      (hC _ ⟨zero_le, (denseSeq (Iic (N : ℝ≥0)) n).2⟩) 2)
  -- Doob's inequality bounds its expectation uniformly in `x`
  have hdoob (N : ℕ) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
      ∫⁻ ω, S N i j ω x ∂P ≤
        ENNReal.ofReal (4 * (d * Real.exp (β ^ 2 * tensorC σS2 σΩ2 * (N : ℝ≥0)))) := by
    have hM := sepChaos_entry_martingale hX hk₀1 β x (Y := fun t ω => E' t ω x)
      (fun t => (hE'.2.2.1 t).comp measurable_prodMk_right) (fun t => hE'.2.2.2 t x) i j
    have hmem := sepMart_memLp_entry hE'.2.2 N x i j
    refine (lintegral_mono fun ω => iSup_le fun n =>
      le_iSup₂ (f := fun t (_ : t ≤ (N : ℝ≥0)) => ‖E' t ω x i j‖ₑ ^ 2) _
        (denseSeq (Iic (N : ℝ≥0)) n).2).trans <|
      (ContMart.lintegral_iSup_sq_le_of_martingale hM
        (.of_forall fun ω => hentry i j ω x) N hmem).trans ?_
    simp only [hsq]
    rw [← ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq (.of_forall fun _ => sq_nonneg _),
      ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_ofNat]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (sepMart_integral_sq_le hd hS hΩ hne hk₀ hk₀1 hE'.2.2 N x i j)) _
  have hae (N : ℕ) (i j : Fin d) : ∀ᵐ ω ∂P, ∫⁻ x, ‖f x‖ₑ * S N i j ω x ≠ ⊤ := by
    have hm : AEMeasurable (Function.uncurry fun ω x => ‖f x‖ₑ * S N i j ω x) (P.prod volume) :=
      hf.aestronglyMeasurable.enorm.comp_snd.mul (hSm N i j).aemeasurable
    have h : ∫⁻ ω, ∫⁻ x, ‖f x‖ₑ * S N i j ω x ∂volume ∂P ≠ ⊤ := by
      rw [lintegral_lintegral_swap hm]
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hf.hasFiniteIntegral.ne
        (ENNReal.ofReal_ne_top (r := 4 * (d * Real.exp (β ^ 2 * tensorC σS2 σΩ2 * (N : ℝ≥0))))))
        ?_
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      dsimp only
      rw [lintegral_const_mul' _ _ enorm_ne_top]
      exact mul_le_mul_right (hdoob N i j x) _
    exact (ae_lt_top' hm.lintegral_prod_right' h).mono fun ω hω => hω.ne
  filter_upwards [ae_all_iff.2 fun N => ae_all_iff.2 fun i => ae_all_iff.2 (hae N i)] with ω hω
  intro T
  obtain ⟨N, hN⟩ := exists_nat_ge T
  refine ⟨fun x => ∑ i, ∑ j, (S N i j ω x).toReal,
    fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
    ?_, fun t ht x => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_⟩
  · simp only [Finset.mul_sum]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    have hm : AEMeasurable (fun x => ‖f x‖ₑ * S N i j ω x) volume :=
      hf.aestronglyMeasurable.enorm.mul
        ((hSm N i j).comp measurable_prodMk_left).aemeasurable
    refine (integrable_toReal_of_lintegral_ne_top hm (hω N i j)).congr (.of_forall fun x => ?_)
    simp only [ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs]
  · have h := ENNReal.toReal_mono (hfin N i j ω x) (hle N i j ω x t (ht.trans hN))
    rwa [hsq, ENNReal.toReal_ofReal (sq_nonneg _)] at h

/-- Dominated convergence in `t` for an integral against `f` of a continuous function of the
entries of `E'` of at most quadratic growth. -/
private theorem contVersion_continuous_integral (hE' : IsContJointVersion hX β E')
    (hf : Integrable f) (ω : Ω)
    (hg : ∀ T : ℝ≥0, ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, (∀ x, 0 ≤ g x) ∧
      Integrable (fun x => |f x| * g x) ∧ ∀ t ≤ T, ∀ x, ∑ i, ∑ j, E' t ω x i j ^ 2 ≤ g x)
    (φ : Matrix (Fin d) (Fin d) ℝ → ℝ) (hφ : Continuous φ)
    (hb : ∀ A : Matrix (Fin d) (Fin d) ℝ, |φ A| ≤ 1 + ∑ i, ∑ j, A i j ^ 2) :
    Continuous fun t => ∫ x, f x * φ (E' t ω x) := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  obtain ⟨g, _, hgi, hgle⟩ := hg (t₀ + 1)
  have hm (t : ℝ≥0) : Measurable fun x => E' t ω x := (hE'.2.2.1 t).comp measurable_prodMk_left
  have hφm : Measurable fun x : Fin d → Fin d → ℝ => φ (Matrix.of x) :=
    (hφ.comp (continuous_id : Continuous fun x : Fin d → Fin d → ℝ => Matrix.of x)).measurable
  refine continuousAt_of_dominated (bound := fun x => |f x| + |f x| * g x)
    (.of_forall fun t => hf.aestronglyMeasurable.mul
      (hφm.comp (show Measurable fun x => Matrix.of.symm (E' t ω x) from
        hm t)).aestronglyMeasurable) ?_ (hf.abs.add hgi) (.of_forall fun x => ?_)
  · filter_upwards [Iic_mem_nhds (lt_add_one t₀)] with t ht
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, ← mul_one_add]
    exact mul_le_mul_of_nonneg_left ((hb _).trans (add_le_add le_rfl (hgle t ht x)))
      (abs_nonneg _)
  · exact (continuous_const.mul (hφ.comp (hE'.2.1 ω x))).continuousAt

/-- For a continuous version of the chaos, `t ↦ M_t(f)` is almost surely continuous. -/
theorem ae_continuous_sepM (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsContJointVersion hX β E') (hf : Integrable f) :
    ∀ᵐ ω ∂P, Continuous fun t => sepM E' t f ω := by
  filter_upwards [ae_exists_integrable_dominating_contVersion hd hS hΩ hne hk₀ hk₀1 hE' hf]
    with ω hω
  refine continuous_matrix fun i j => ?_
  refine contVersion_continuous_integral hE' hf ω hω (fun A => A i j)
    (continuous_id.matrix_elem i j) fun A => ?_
  have h : A i j ^ 2 ≤ ∑ a, ∑ b, A a b ^ 2 :=
    (Finset.single_le_sum (fun b _ => sq_nonneg (A i b)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, A a b ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  nlinarith [sq_abs (A i j), sq_nonneg (|A i j| - 1), abs_nonneg (A i j)]

/-- For a continuous version of the chaos, `t ↦ ∫ f d𝓜_t` is almost surely continuous. -/
theorem ae_continuous_energyM (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsContJointVersion hX β E') (hf : Integrable f) :
    ∀ᵐ ω ∂P, Continuous fun t => energyM σS2 σΩ2 β E' t f ω := by
  filter_upwards [ae_exists_integrable_dominating_contVersion hd hS hΩ hne hk₀ hk₀1 hE' hf]
    with ω hω
  refine continuous_matrix fun i j => ?_
  have he (t : ℝ≥0) : energyM σS2 σΩ2 β E' t f ω i j =
      Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) *
        ∫ x, f x * ((E' t ω x)ᵀ * E' t ω x) i j := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [energyDensity, Matrix.smul_apply, smul_eq_mul]
    ring
  simp only [he]
  refine (by fun_prop : Continuous fun t : ℝ≥0 =>
    Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t))).mul ?_
  refine contVersion_continuous_integral hE' hf ω hω (fun A => (Aᵀ * A) i j)
    ((continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_elem i j) fun A => ?_
  have hcol (c : Fin d) : ∑ a, A a c ^ 2 ≤ ∑ a, ∑ b, A a b ^ 2 :=
    Finset.sum_le_sum fun a _ =>
      Finset.single_le_sum (fun b _ => sq_nonneg (A a b)) (Finset.mem_univ c)
  have h : |(Aᵀ * A) i j| ≤ ∑ a, (A a i ^ 2 + A a j ^ 2) / 2 := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [transpose_apply, abs_mul]
    nlinarith [sq_abs (A a i), sq_abs (A a j), sq_nonneg (|A a i| - |A a j|)]
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h
  linarith [hcol i, hcol j]

end MatrixChaos.Separable
