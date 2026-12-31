module

public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.energyDensity
public import MatrixChaos.Frozen.Defs.noiseRho
public import MatrixChaos.Frozen.Defs.noiseConst
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsRadial
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.frob
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.FieldLaw.Field
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Frozen.exists_isJointVersion_sepChaos
import MatrixChaos.Noise.Kernel.Density
import MatrixChaos.Noise.Var.FunPairing
import MatrixChaos.Noise.Var.Pairing
import MatrixChaos.Separable.Mart.Moments
import MatrixChaos.Separable.Restart.Chaos
import MatrixChaos.Separable.Restart.Process

/-! Proof of `MatrixChaos.tendsto_condExp_funPairing_sq`: Lemma 10.1, conditional limit:
`ρ_t^{-2} E[⟨Φ, M_t - M_s⟩² | 𝓕_s]` converges almost surely, by restarting at time `s` and freezing `Ψ = Φ E_sᵗ`. -/

/-! Lemma 10.1, the conditional limit (e.pf.noise.var, `sections/10-pf-noise.tex:27-31`): restart at
time `s`, freeze `Ψ = Φ E_sᵗ`, and pass to the limit in the second moment of
`∫ Ψ(x) : (E_{s,t}(x) - Id) dx`. Only `Ψ ∈ L²` is used, so no continuity of `E_s` in `x`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MatrixChaos.Provider

variable {d : ℕ}

private theorem noiseVar_tendsto_rho {γ : ℝ} (hγ : (d : ℝ) ≤ γ) {τ : ℕ → ℝ≥0}
    (hτ : Tendsto τ atTop atTop) (s : ℝ≥0) :
    Tendsto (fun n => (noiseRho d γ (τ n))⁻¹ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n => noiseRho d γ (τ n - s) ^ 2 * (noiseRho d γ (τ n))⁻¹ ^ 2) atTop
        (𝓝 (Real.exp (-((γ - d) * s)))) := by
  have hτ' : Tendsto (fun n => (τ n : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 hτ
  have hρ : Tendsto (fun n => noiseRho d γ (τ n)) atTop atTop := by
    unfold noiseRho
    split_ifs with h
    · exact Real.tendsto_sqrt_atTop.comp hτ'
    · exact Real.tendsto_exp_atTop.comp ((hτ'.const_mul_atTop
        (sub_pos.2 (lt_of_le_of_ne hγ (Ne.symm h)))).atTop_div_const two_pos)
  have h0 : Tendsto (fun n => (noiseRho d γ (τ n))⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using hρ.inv_tendsto_atTop.pow 2
  refine ⟨h0, ?_⟩
  have hs : ∀ᶠ n in atTop, s ≤ τ n := hτ.eventually_ge_atTop s
  rcases eq_or_ne γ d with h | h
  · have hlim : Tendsto (fun n => 1 - (s : ℝ) * (τ n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (hτ'.inv_tendsto_atTop.const_mul (s : ℝ)).const_sub 1
    rw [h, sub_self, zero_mul, neg_zero, Real.exp_zero]
    refine hlim.congr' ?_
    filter_upwards [hs, hτ'.eventually_gt_atTop 0] with n hn hn0
    rw [noiseRho, noiseRho, ite_eq_left rfl, ite_eq_left rfl, inv_pow,
      Real.sq_sqrt (NNReal.coe_nonneg _), Real.sq_sqrt (NNReal.coe_nonneg _), NNReal.coe_sub hn]
    field_simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs] with n hn
    rw [noiseRho, noiseRho, ite_eq_right h, ite_eq_right h, inv_pow, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, NNReal.coe_sub hn]
    congr 1
    push_cast
    ring

/-- A random field whose values are a.s. equal to variables of a σ-algebra independent of `𝓖`
is independent of `𝓖`. -/
private theorem noiseVar_indep_of_ae_eq {Ω S E : Type*} [MeasurableSpace E]
    {𝓗 𝓖 mΩ : MeasurableSpace Ω} {P : Measure Ω} (h𝓗 : 𝓗 ≤ mΩ) (hind : Indep 𝓗 𝓖 P)
    {W : Ω → S → E} (hW : ∀ x, Measurable fun ω => W ω x) {Z : S → Ω → E}
    (hZ : ∀ x, Measurable[𝓗] (Z x)) (h : ∀ x, (fun ω => W ω x) =ᵐ[P] Z x) :
    Indep (MeasurableSpace.comap W inferInstance) 𝓖 P := by
  refine indep_of_indep_of_le_left (Indep.sup_nullSets hind.symm).symm (Measurable.comap_le ?_)
  exact @Measurable.of_eval _ _ _ (_) _ _ fun x =>
    measurable_sup_nullSets_of_ae_eq h𝓗 (hW x) (hZ x) (h x)

/-- `Φ : (W Z - Z) = (Φ Zᵗ) : (W - Id)`. -/
private theorem noiseVar_frob_restart (A W Z : Matrix (Fin d) (Fin d) ℝ) :
    frob A (W * Z) - frob A Z = frob (A * Zᵀ) (W - 1) := by
  have h : ∀ M : Matrix (Fin d) (Fin d) ℝ, frob A (M * Z) = frob (A * Zᵀ) M := fun M => by
    rw [frob, frob, transpose_mul, transpose_transpose, ← Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc]
  have h1 := h 1
  rw [Matrix.one_mul] at h1
  rw [h, h1]
  simp only [frob_eq_sum_entries, ← Finset.sum_sub_distrib, ← mul_sub, Matrix.sub_apply]

private theorem noiseVar_frob_energy (A E : Matrix (Fin d) (Fin d) ℝ) :
    frob (Aᵀ * A) (Eᵀ * E) = frob (A * Eᵀ) (A * Eᵀ) := by
  simp only [frob, transpose_mul, transpose_transpose]
  rw [Matrix.mul_assoc E, trace_mul_comm E]
  simp only [Matrix.mul_assoc]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Lemma 10.1, third sentence (e.pf.noise.var): if moreover `Φ` is bounded, then for every
`s ≥ 0`, almost surely
`ρ_t^{-2} E[⟨Φ, M_t - M_s⟩² | 𝓕_s] → (c_{γ,k₀}/d) ∫ tr(Φᵗ Φ d𝓜_s)` as `t → ∞`, where
`∫ tr(Φᵗ Φ d𝓜_s) = ∫ (Φ(x)ᵗ Φ(x)) : 𝓟_s(x) dx`. Conditional expectations are classes modulo null
sets, so the limit `t → ∞` is taken along every sequence `t_n → ∞`. -/
theorem tendsto_condExp_funPairing_sq (hd : 2 ≤ d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (_hrad : IsRadial φ) {β : ℝ} (hγ : (d : ℝ) ≤ β ^ 2)
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hΦm : Measurable Φ) (hΦb : ∃ C, ∀ x, frobNorm (Φ x) ≤ C) {c : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hΦs : ∀ x, x ∉ Metric.ball c r → Φ x = 0) (s : ℝ≥0) {τ : ℕ → ℝ≥0}
    (hτ : Tendsto τ atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (noiseRho d (β ^ 2) (τ n))⁻¹ ^ 2 *
        P[fun ω' => (funPairing Φ (E' (τ n) ω') - funPairing Φ (E' s ω')) ^ 2 |
          augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) s] ω)
      atTop (𝓝 (noiseConst d (β ^ 2) k₀ / d *
        ∫ x, frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' s ω x))) := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  set 𝓕 := augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) with h𝓕
  have hk1 := hk₀.satisfiesK1 hd
  have hk01 := hk₀.apply_zero hd
  have hne : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ≠ (0, 0) := by norm_num
  set D := Metric.ball c r with hD
  have : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨C, hC⟩ := hΦb
  have hΦm' : ∀ i j, Measurable fun x => Φ x i j := fun i j => (hΦm.eval (a := i)).eval
  have hΦC : ∀ i j x, ‖Φ x i j‖ ≤ C := fun i j x =>
    (abs_apply_le_frobNorm _ i j).trans (hC x)
  have hΦ2 : ∀ i j, MemLp (fun x => Φ x i j) 2 := fun i j => by
    refine (memLp_indicator_const 2 (measurableSet_ball (x := c) (ε := r)) C
      (Or.inr measure_ball_lt_top.ne)).mono (hΦm' i j).aestronglyMeasurable
      (.of_forall fun x => ?_)
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
      exact (hΦC i j x).trans (le_abs_self C)
    · simp [hΦs x hx]
  -- a version of `E_s` jointly measurable for `𝓕_s ⊗ Borel`
  obtain ⟨V₀, hV₀m, hV₀⟩ := exists_measurable_prod_ae_eq (E := Fin d → Fin d → ℝ)
    (mE := MeasurableSpace.pi) (P := P) (𝓦 := 𝓕 s) (𝓕.le s) volume (W := E' s) (hE'.1 s)
    fun x => (Separable.stronglyMeasurable_sepChaos_filtration hX hk01 β hE' s x).measurable
  have hV₀e : ∀ i j, Measurable[(𝓕 s).prod inferInstance]
      fun p : Ω × EuclideanSpace ℝ (Fin d) => V₀ p.1 p.2 i j := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hV₀m)
  -- the restarted chaos
  set hR := Separable.isSepNoise_restart hX s hk1.1 with hRdef
  obtain ⟨V, -, hV⟩ := exists_isJointVersion_sepChaos hd (by norm_num) (by norm_num) hne hk1 hk01
    hR β
  set lam := Real.exp (s : ℝ) with hlam
  have hlam0 : 0 < lam := Real.exp_pos _
  set W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun u ω x => V u ω (lam • x) with hW
  have hWm : ∀ u, Measurable (Function.uncurry (W u)) := fun u =>
    (hV.1 u).comp (f := fun p : Ω × EuclideanSpace ℝ (Fin d) => (p.1, lam • p.2)) (by fun_prop)
  have hWind : ∀ u, Indep (MeasurableSpace.comap (W u) inferInstance) (𝓕 s) P := fun u =>
    noiseVar_indep_of_ae_eq
      (Measurable.of_eval fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
        (sepChaos hR β p.1 (lam • p.2)).measurable).comap_le
      (Separable.indep_sepChaos_restart_past hX hk1 hk01 β s)
      (fun x => (hWm u).comp measurable_prodMk_right)
      (Z := fun x ω => sepChaos hR β u (lam • x) ω)
      (fun x => (measurable_pi_apply (X := fun _ : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
        Matrix (Fin d) (Fin d) ℝ) (u, x)).comp (comap_measurable _))
      fun x => hV.2 u (lam • x)
  -- the frozen field `Ψ = Φ E_sᵗ`
  set Ψ : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun ω x => Φ x * (Matrix.of (V₀ ω x))ᵀ with hΨ
  have hΨe : ∀ ω x i j, Ψ ω x i j = ∑ k, Φ x i k * V₀ ω x j k := fun ω x i j => by
    simp only [hΨ, Matrix.mul_apply, transpose_apply, of_apply]
  have hΨm : ∀ ω i j, Measurable fun x => Ψ ω x i j := fun ω i j => by
    simp only [hΨe]
    exact Finset.measurable_fun_sum _ fun k _ => (hΦm' i k).mul
      ((hV₀e j k).comp (@measurable_prodMk_left _ _ (𝓕 s) _ ω))
  have hΨs : ∀ ω x, x ∉ D → Ψ ω x = 0 := fun ω x hx => by
    simp only [hΨ, hΦs x hx, Matrix.zero_mul]
  have hEs2 : ∀ᵐ ω ∂P, ∀ j k, Integrable (fun x => E' s ω x j k ^ 2) (volume.restrict D) := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro k
    have hm : Measurable fun p : EuclideanSpace ℝ (Fin d) × Ω => E' s p.2 p.1 j k ^ 2 :=
      (Separable.sepMart_measurable_entry hE' s j k).pow_const 2
    have h : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω => E' s p.2 p.1 j k ^ 2)
        ((volume.restrict D).prod P) := by
      refine (integrable_prod_iff hm.aestronglyMeasurable).2
        ⟨.of_forall fun x => (Separable.sepMart_memLp_entry hE' s x j k).integrable_sq, ?_⟩
      refine (integrable_const (d * Real.exp (β ^ 2 * tensorC (1 / 2) (1 / 2) * s))).mono'
        hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
        (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [Real.norm_of_nonneg (sq_nonneg _)]
      exact Separable.sepMart_integral_sq_le hd (by norm_num) (by norm_num) hne hk1 hk01 hE' s x
        j k
    exact h.prod_left_ae
  have hΨ2 : ∀ᵐ ω ∂P, ∀ i j, MemLp (fun x => Ψ ω x i j) 2 := by
    filter_upwards [hEs2, hV₀] with ω h2 h0 i j
    simp only [hΨe]
    refine memLp_finsetSum _ fun k _ => ?_
    have hVk : Measurable fun x => V₀ ω x j k :=
      (hV₀e j k).comp (@measurable_prodMk_left _ _ (𝓕 s) _ ω)
    have h1 : MemLp (fun x => V₀ ω x j k) 2 (volume.restrict D) := by
      refine (memLp_two_iff_integrable_sq hVk.aestronglyMeasurable).2 ((h2 j k).congr ?_)
      filter_upwards [ae_restrict_of_ae h0] with x hx
      rw [hx]
    have h3 := (memLp_indicator_iff_restrict (measurableSet_ball (x := c) (ε := r))).2 h1
    refine h3.of_le_mul (c := C) ((hΦm' i k).mul hVk).aestronglyMeasurable
      (.of_forall fun x => ?_)
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx, norm_mul]
      exact mul_le_mul_of_nonneg_right (hΦC i k x) (norm_nonneg _)
    · rw [hΦs x hx, Set.indicator_of_notMem (show x ∉ Metric.ball c r from hx)]
      simp
  -- the cocycle, for a.e. `x`
  have hcoc : ∀ t, s ≤ t → ∀ᵐ ω ∂P, ∀ᵐ x, E' t ω x = W (t - s) ω x * E' s ω x := by
    intro t hst
    have hx : ∀ x, ∀ᵐ ω ∂P, E' t ω x = W (t - s) ω x * E' s ω x := fun x => by
      have h := Separable.sepChaos_restart_ae hX hk1 hk01 β s (t - s) x
      rw [add_tsub_cancel_of_le hst] at h
      filter_upwards [h, hE'.2 t x, hE'.2 s x, hV.2 (t - s) (lam • x)] with ω h1 h2 h3 h4
      change E' t ω x = sepChaos hX β t x ω at h2
      change E' s ω x = sepChaos hX β s x ω at h3
      change V (t - s) ω (lam • x) = sepChaos hR β (t - s) (lam • x) ω at h4
      simp only [hW]
      rw [h2, h3, h4]
      exact h1
    have hent : ∀ i j, ∀ᵐ ω ∂P, ∀ᵐ x, E' t ω x i j = (W (t - s) ω x * E' s ω x) i j := by
      intro i j
      have hm : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × Ω |
          E' t p.2 p.1 i j = (W (t - s) p.2 p.1 * E' s p.2 p.1) i j} := by
        refine measurableSet_eq_fun (Separable.sepMart_measurable_entry hE' t i j) ?_
        simp only [Matrix.mul_apply]
        exact Finset.measurable_fun_sum _ fun k _ =>
          ((((hWm (t - s)).comp measurable_swap).eval (a := i)).eval).mul
            (Separable.sepMart_measurable_entry hE' s k j)
      exact (Measure.ae_ae_comm hm).1 (.of_forall fun x => (hx x).mono fun ω h => by rw [h])
    have hall : ∀ᵐ ω ∂P, ∀ i j, ∀ᵐ x, E' t ω x i j = (W (t - s) ω x * E' s ω x) i j := by
      simpa only [ae_all_iff] using hent
    filter_upwards [hall] with ω h
    have h' : ∀ᵐ x, ∀ i j, E' t ω x i j = (W (t - s) ω x * E' s ω x) i j := by
      simpa only [ae_all_iff] using h
    exact h'.mono fun x hx => Matrix.ext hx
  -- the conditional second moment, for each `n` with `s < τ n`
  set J : ℕ → Ω → ℝ := fun n ω =>
    ∫ ω', (∫ x, frob (Ψ ω x) (W (τ n - s) ω' x - 1)) ^ 2 ∂P with hJ
  have hcond : ∀ n, ∀ᵐ ω ∂P, s < τ n →
      P[fun ω' => (funPairing Φ (E' (τ n) ω') - funPairing Φ (E' s ω')) ^ 2 | 𝓕 s] ω = J n ω := by
    intro n
    by_cases hn : s < τ n
    swap
    · exact .of_forall fun ω h => absurd h hn
    obtain ⟨hit, hmt, -⟩ := Noise.noiseVar_funPairing hd hk₀ hE' (τ n) hΦm' hΦ2 hΦs
    obtain ⟨his, hms, -⟩ := Noise.noiseVar_funPairing hd hk₀ hE' s hΦm' hΦ2 hΦs
    set k : Ω × EuclideanSpace ℝ (Fin d) × (Fin d → Fin d → ℝ) → ℝ := fun p =>
      frob (Ψ p.1 p.2.1) (Matrix.of p.2.2 - 1) with hk
    have hkm : Measurable[(𝓕 s).prod (inferInstance : MeasurableSpace
        (EuclideanSpace ℝ (Fin d) × (Fin d → Fin d → ℝ)))] k := by
      simp only [hk, frob_eq_sum_entries, hΨe, Matrix.sub_apply, of_apply]
      refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
        Measurable.mul (Finset.measurable_fun_sum _ fun l _ => Measurable.mul ?_ ?_)
          (Measurable.sub_const ?_ _)
      · exact (hΦm' i l).comp (measurable_fst.comp measurable_snd)
      · exact (hV₀e j l).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (measurable_snd.comp measurable_snd))
    have heq : (fun ω => (funPairing Φ (E' (τ n) ω) - funPairing Φ (E' s ω)) ^ 2) =ᵐ[P]
        fun ω => (∫ x, k (ω, x, W (τ n - s) ω x)) ^ 2 := by
      filter_upwards [hit, his, hcoc (τ n) hn.le, hV₀] with ω h1 h2 h3 h4
      rw [funPairing, funPairing, ← integral_sub h1 h2]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [h3, h4] with x hx hx0
      have hx0' : Matrix.of (V₀ ω x) = E' s ω x := hx0
      rw [hx, noiseVar_frob_restart]
      simp only [hk, hΨ, hx0']
      rfl
    have hint : Integrable (fun ω => (∫ x, k (ω, x, W (τ n - s) ω x)) ^ 2) P :=
      (hmt.sub hms).integrable_sq.congr heq
    have hfreeze := condExp_integral_field_indep_eq (E := Fin d → Fin d → ℝ)
      (mE := MeasurableSpace.pi) (F := ℝ) (G := ℝ) (𝓖 := 𝓕 s) (P := P) (𝓕.le s)
      (W := W (τ n - s)) (hWm _) (hWind _) volume (k := k) hkm (Φ := fun p => p.2 ^ 2)
      (measurable_snd.pow_const 2) hint
    filter_upwards [(condExp_congr_ae (m := 𝓕 s) heq).trans hfreeze] with ω hω _
    exact hω
  have hcond' : ∀ᵐ ω ∂P, ∀ n, s < τ n →
      P[fun ω' => (funPairing Φ (E' (τ n) ω') - funPairing Φ (E' s ω')) ^ 2 | 𝓕 s] ω = J n ω :=
    ae_all_iff.2 hcond
  filter_upwards [hcond', hΨ2, hV₀] with ω hc h2 h0
  -- the deterministic limit
  obtain ⟨hρ0, hρ1⟩ := noiseVar_tendsto_rho hγ hτ s
  have hψ0 : ∫ x, frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' s ω x) =
      Real.exp (-(β ^ 2 * s)) * Noise.noiseCorr (Ψ ω) 0 := by
    rw [Noise.noiseCorr, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h0] with x hx
    have hx' : Matrix.of (V₀ ω x) = E' s ω x := hx
    have hc1 : tensorC (1 / 2) (1 / 2) = 1 := by norm_num [tensorC]
    have hsmul : ∀ (a : ℝ) (M N : Matrix (Fin d) (Fin d) ℝ), frob M (a • N) = a * frob M N :=
      fun a M N => by rw [frob, frob, Matrix.mul_smul, trace_smul, smul_eq_mul]
    rw [energyDensity, hsmul, noiseVar_frob_energy, hc1, one_mul, sub_zero]
    simp only [hΨ, hx']
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun w => Noise.noiseCorr (Ψ ω) (lam⁻¹ • w) with hg
  have hgc : Continuous g := (Noise.continuous_noiseCorr h2).comp (continuous_const_smul _)
  have hu : Tendsto (fun n => τ n - s) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hτ.eventually_ge_atTop (b + s)] with n hn
    exact le_tsub_of_add_le_right hn
  have hA := (Noise.tendsto_integral_mul_noiseDensity (by omega : 1 ≤ d) hk₀ hγ hgc
    ⟨_, fun w => Noise.abs_noiseCorr_le h2 (lam⁻¹ • w)⟩).comp hu
  have hg0 : g 0 = Noise.noiseCorr (Ψ ω) 0 := by simp only [hg, smul_zero]
  rw [hg0] at hA
  set A : ℕ → ℝ := fun n => ∫ w, g w * Noise.noiseDensity k₀ (β ^ 2) (τ n - s) w with hAdef
  set R := (∫ x, ∑ i, ∑ j, |Ψ ω x i j|) ^ 2 with hR'
  have hsn : ∀ᶠ n in atTop, s < τ n := hτ.eventually_gt_atTop s
  have hrem : Tendsto (fun n => (noiseRho d (β ^ 2) (τ n))⁻¹ ^ 2 *
      (J n ω - noiseRho d (β ^ 2) (τ n - s) ^ 2 / (d * lam ^ d) * A n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => (noiseRho d (β ^ 2) (τ n))⁻¹ ^ 2 * R) ?_
      (by simpa using hρ0.mul_const R)
    filter_upwards [hsn] with n hn
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((Noise.noiseVar_pairing hd hk₀ hV (τ n - s) hlam0 (hΨm ω) h2
      (hΨs ω)).2.2 (tsub_pos_of_lt hn)) (sq_nonneg _)
  have hmain := (hρ1.mul (hA.div_const (d * lam ^ d))).add hrem
  have hval : Real.exp (-((β ^ 2 - d) * s)) *
      (noiseConst d (β ^ 2) k₀ * Noise.noiseCorr (Ψ ω) 0 / (d * lam ^ d)) + 0 =
      noiseConst d (β ^ 2) k₀ / d *
        ∫ x, frob ((Φ x)ᵀ * Φ x) (energyDensity (1 / 2) (1 / 2) β E' s ω x) := by
    have he : Real.exp (-(β ^ 2 * s)) = Real.exp (-((β ^ 2 - d) * s)) * (lam ^ d)⁻¹ := by
      rw [hlam, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring
    rw [hψ0, he, add_zero]
    ring
  rw [hval] at hmain
  refine hmain.congr' ?_
  filter_upwards [hsn] with n hn
  rw [hc n hn]
  simp only [Function.comp_apply]
  ring

end MatrixChaos.Provider
