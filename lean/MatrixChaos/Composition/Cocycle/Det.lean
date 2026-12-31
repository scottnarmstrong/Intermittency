module

public import MatrixChaos.Composition.Cocycle.DetMoments
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Composition.Cocycle.Cov
import MatrixChaos.Composition.Driver.Euler
import MatrixChaos.Composition.Forward.Version
import MatrixChaos.Composition.Instance.Driver

/-! # The Jacobian of the composition flow has determinant one

`sections/07-pf-composition.tex:3`: `det Dφ_{s,t}(x) = 1` almost surely, for all `s ≤ t` and `x`.
The Euler Jacobian is `∏ (1 + B_k)` with traceless steps `B_k`; its determinant tends to one along a
subsequence, since the cubic variation of the steps vanishes in `L¹` and their quadratic variation
in `L²` (no Itô calculus is used).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}

omit [IsProbabilityMeasure P] in
private theorem tendstoInMeasure_zero_of_lintegral {f : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (f n))
    (h0 : ∀ n ω, 0 ≤ f n ω)
    (hl : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop 0 := by
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hl.congr fun n => ?_)
  rw [sub_zero, eLpNorm_one_eq_lintegral_enorm (hm n).aestronglyMeasurable]
  exact lintegral_congr fun ω => (Real.enorm_of_nonneg (h0 n ω)).symm

omit [IsProbabilityMeasure P] in
private theorem tendstoInMeasure_zero_of_sq {f : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (f n))
    (hl : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (f n ω ^ 2) ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop 0 := by
  have h2 := tendstoInMeasure_zero_of_lintegral (fun n => (hm n).pow_const 2)
    (fun n ω => sq_nonneg (f n ω)) hl
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2 (ε ^ 2) (ENNReal.pow_pos hε 2))
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, edist_zero_right, Pi.zero_apply, enorm_pow] at hω ⊢
  gcongr

private theorem tendsto_grid_sums (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => ((2 ^ n : ℕ) : ℝ) * (a / ((2 ^ n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ((2 ^ n : ℕ) : ℝ) * (a / ((2 ^ n : ℕ) : ℝ)) ^ 2) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => ((2 ^ n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h0 : Tendsto (fun n : ℕ => a / ((2 ^ n : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  refine ⟨?_, ?_⟩
  · have e (n : ℕ) : ((2 ^ n : ℕ) : ℝ) * (a / ((2 ^ n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) =
        a * (a / ((2 ^ n : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) := by
      have hpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
      rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
        Real.rpow_add' (div_nonneg ha hpos.le) (by norm_num), Real.rpow_one]
      field_simp
    simp only [e]
    have := (h0.rpow_const (p := (1 : ℝ) / 2) (Or.inr (by norm_num))).const_mul a
    simpa only [Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0), mul_zero] using this
  · have e (n : ℕ) : ((2 ^ n : ℕ) : ℝ) * (a / ((2 ^ n : ℕ) : ℝ)) ^ 2 =
        a ^ 2 / ((2 ^ n : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
      field_simp
    simp only [e]
    exact tendsto_const_nhds.div_atTop hN

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The uniform grid points are increasing and stay in `[s, t]`, with equal steps. -/
private theorem grid_facts (s t : ℝ≥0) (hst : s ≤ t) (N k : ℕ) (hk : k < N) :
    (s ≤ s + (k : ℝ≥0) * (t - s) / N ∧
      s + (k : ℝ≥0) * (t - s) / N ≤ s + ((k + 1 : ℕ) : ℝ≥0) * (t - s) / N ∧
      s + ((k + 1 : ℕ) : ℝ≥0) * (t - s) / N ≤ t) ∧
    s + ((k + 1 : ℕ) : ℝ≥0) * (t - s) / N - (s + (k : ℝ≥0) * (t - s) / N) = (t - s) / N := by
  have hN : (0 : ℝ≥0) < N := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have e : s + ((k + 1 : ℕ) : ℝ≥0) * (t - s) / N =
      (s + (k : ℝ≥0) * (t - s) / N) + (t - s) / N := by
    push_cast
    ring
  refine ⟨⟨le_self_add, ?_, ?_⟩, ?_⟩
  · rw [e]
    exact le_self_add
  · calc s + ((k + 1 : ℕ) : ℝ≥0) * (t - s) / N ≤ s + (t - s) := by
          gcongr
          rw [div_le_iff₀ hN, mul_comm (t - s)]
          gcongr
          exact_mod_cast hk
      _ = t := add_tsub_cancel_of_le hst
  · rw [e]
    exact add_tsub_cancel_left _ _

/-- At a fixed point, an `L²` limit of the Euler Jacobians has determinant one almost surely. -/
private theorem ae_det_clm_eq_one (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) {s t : ℝ≥0}
    (hst : s ≤ t) (x : E d) {J : Ω → E d →L[ℝ] E d}
    (hJ : Tendsto (fun n : ℕ => eLpNorm
      (fun ω => fderiv ℝ (compEulerFlow W g s t (2 ^ n) ω) x - J ω) 2 P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, (clmMatrix (J ω)).det = 1 := by
  let V : ℝ≥0 → Ω → E d → E d := fun u ω y => -W u ω y
  let b : ℝ≥0 → ℝ≥0 → ℝ := fun a _ => Real.sqrt (g a)
  have h := hW.isFlowDriver_forward hd hQ s t
  let τ (n j : ℕ) : ℝ≥0 := s + (j : ℝ≥0) * (t - s) / ((2 ^ n : ℕ) : ℝ≥0)
  have hτ (n : ℕ) : ∀ k < 2 ^ n, s ≤ τ n k ∧ τ n k ≤ τ n (k + 1) ∧ τ n (k + 1) ≤ t :=
    fun k hk => (grid_facts s t hst _ k hk).1
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun a : ℝ≥0 => Real.sqrt (g a)) (s := Set.Icc s t)
    (Real.continuous_sqrt.comp hg).continuousOn
  have hb : ∀ a a', s ≤ a → a ≤ a' → a' ≤ t → |b a a'| ≤ B0 := fun a a' ha haa' ha' =>
    hB0 a ⟨ha, haa'.trans ha'⟩
  have hT1 := fun u u' y (_ : s ≤ u) (huu' : u ≤ u') (_ : u' ≤ t) =>
    hW.ae_trace_jacobian_neg hQ huu' y
  have hT2 := fun u u' y (_ : s ≤ u) (huu' : u ≤ u') (_ : u' ≤ t) =>
    hW.integral_trace_jacobian_neg_mul_self hQ huu' y
  obtain ⟨C1, hC1, hcub⟩ := h.exists_lintegral_cubic_le B0
  obtain ⟨C2, hC2, hquad⟩ := h.exists_lintegral_quadratic_le hT2 B0
  let a : ℝ := ((t - s : ℝ≥0) : ℝ)
  have hstep (n k : ℕ) (hk : k < 2 ^ n) :
      ((τ n (k + 1) - τ n k : ℝ≥0) : ℝ) = a / ((2 ^ n : ℕ) : ℝ) := by
    have := (grid_facts s t hst _ k hk).2
    simp only [τ, this, NNReal.coe_div, NNReal.coe_natCast, a]
  have hsum (n : ℕ) (p : ℝ) : ∑ k ∈ range (2 ^ n), ((τ n (k + 1) - τ n k : ℝ≥0) : ℝ) ^ p =
      ((2 ^ n : ℕ) : ℝ) * (a / ((2 ^ n : ℕ) : ℝ)) ^ p := by
    rw [Finset.sum_congr rfl fun k hk => by rw [hstep n k (Finset.mem_range.1 hk)]]
    simp
  have hsum2 (n : ℕ) : ∑ k ∈ range (2 ^ n), ((τ n (k + 1) - τ n k : ℝ≥0) : ℝ) ^ 2 =
      ((2 ^ n : ℕ) : ℝ) * (a / ((2 ^ n : ℕ) : ℝ)) ^ 2 := by
    rw [Finset.sum_congr rfl fun k hk => by rw [hstep n k (Finset.mem_range.1 hk)]]
    simp
  obtain ⟨hS3, hS2⟩ := tendsto_grid_sums a (NNReal.coe_nonneg _)
  let R (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ range (2 ^ n), frobNorm (flowStepJac V b (τ n) x k ω) ^ 3
  let Qn (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ range (2 ^ n), flowStepQuad V b (τ n) x k ω
  let D (n : ℕ) (ω : Ω) : E d →L[ℝ] E d := fderiv ℝ (compEulerFlow W g s t (2 ^ n) ω) x
  have hdet (n : ℕ) (ω : Ω) : (clmMatrix (D n ω)).det =
      ∏ k ∈ range (2 ^ n), (1 + flowStepJac V b (τ n) x k ω).det := by
    rw [← jacobian_eq_clmMatrix, compEulerFlow_eq_flowEuler _ _ _ _ _ (by positivity)]
    exact det_jacobian_flowEuler_range (fun u ω => (h.smooth u ω).differentiable (by simp))
      (τ n) ω x (2 ^ n)
  have hRl : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (R n ω) ∂P) atTop (𝓝 0) := by
    have h3 := ENNReal.tendsto_ofReal (hS3.const_mul C1)
    rw [mul_zero, ENNReal.ofReal_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
      (fun _ => zero_le) fun n => ?_
    rw [← hsum n]
    exact hcub b hb _ _ (hτ n) x
  have hQl : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (Qn n ω ^ 2) ∂P) atTop (𝓝 0) := by
    have h3 := ENNReal.tendsto_ofReal (hS2.const_mul C2)
    rw [mul_zero, ENNReal.ofReal_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
      (fun _ => zero_le) fun n => ?_
    rw [← hsum2 n]
    exact hquad b hb _ _ (hτ n) x
  have hRm : TendstoInMeasure P R atTop 0 :=
    tendstoInMeasure_zero_of_lintegral (fun n => h.measurable_cubic b (hτ n) x)
      (fun n ω => Finset.sum_nonneg fun k _ => pow_nonneg (frobNorm_nonneg _) 3) hRl
  have hQm : TendstoInMeasure P Qn atTop 0 :=
    tendstoInMeasure_zero_of_sq (fun n => h.measurable_quadratic b (hτ n) x) hQl
  have hDm : TendstoInMeasure P D atTop J := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hJ
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_prodMk hDm (tendstoInMeasure_prodMk hRm hQm)).exists_seq_tendsto_ae
  have htr : ∀ᵐ ω ∂P, ∀ n k, k < 2 ^ n → trace (flowStepJac V b (τ n) x k ω) = 0 := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ?_
    by_cases hk : k < 2 ^ n
    · filter_upwards [h.ae_trace_flowStepJac hT1 b (hτ n) x hk] with ω hω _ using hω
    · exact .of_forall fun ω hk' => absurd hk' hk
  filter_upwards [hae, htr] with ω hω htω
  have hDl := (continuous_fst.tendsto _).comp hω
  have hRl' := (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hω)
  have hQl' := (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hω)
  have hprod := tendsto_prod_det_one_add (m := fun j => 2 ^ ns j)
    (fun j k => flowStepJac V b (τ (ns j)) x k ω) (fun j k hk => htω (ns j) k hk) hRl' hQl'
  have hdetl := ((continuous_clmMatrix (d := d)).matrix_det.tendsto (J ω)).comp hDl
  exact tendsto_nhds_unique hdetl (hprod.congr fun j => (hdet (ns j) ω).symm)

/-- Almost surely `det Dφ_{s,t}(x) = 1` for all `s ≤ t` and `x`. -/
theorem det_jacobian_compFlow_eq_one (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g)
    {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : IsCompFlow P W g φ) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → ∀ x : EuclideanSpace ℝ (Fin d),
      (jacobian (fun y => (φ s t ω y : Fin d → ℝ)) x).det = 1 := by
  obtain ⟨φb, Jb, -, -, hcφ, hcJ, hder, he⟩ := exists_forward_C1_version hd hQ hW hg
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense
    {p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) | p.1 ≤ p.2.1}
  have hpt (s t : ℝ≥0) (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
      (fun ω => φ s t ω x) =ᵐ[P] fun ω => φb s t ω x :=
    tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hφ.tendsto_euler s t hst x).2)
      (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (he s t hst x).2.1)
  have h1 := (ae_ball_iff hDc).2 fun p _ => hpt p.1.1 p.1.2.1 p.2 p.1.2.2
  have h2 := (ae_ball_iff hDc).2 fun p _ =>
    ae_det_clm_eq_one hd hQ hW hg p.2 p.1.2.2 (he p.1.1 p.1.2.1 p.2 p.1.2.2).2.2
  filter_upwards [h1, h2] with ω h1 h2 s t hst x
  have e1 : φ s t ω = φb s t ω := funext fun x => congrFun (Continuous.ext_on hDd
    (hφ.continuous ω).domRestrict (continuousOn_iff_continuous_domRestrict.1 (hcφ ω)) h1)
    ⟨(s, t, x), hst⟩
  have e2 := congrFun (Continuous.ext_on hDd ((continuous_clmMatrix (d := d)).matrix_det.comp
    (continuousOn_iff_continuous_domRestrict.1 (hcJ ω))) continuous_const h2) ⟨(s, t, x), hst⟩
  rw [jacobian_eq_clmMatrix, e1, (hder ω s t hst x).fderiv]
  exact e2

end MatrixChaos
