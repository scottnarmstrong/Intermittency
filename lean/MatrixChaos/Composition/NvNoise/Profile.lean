module

public import MatrixChaos.Composition.NvNoise.JetsL2
public import MatrixChaos.Composition.NvNoise.ProdL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.L2Space

/-! # The Hilbert profiles of the jets

`prof X a u x (r, ω) = 1_{[0,u)}(r) e^{(n - 1/2) r} ∂^a X(e^r x)(ω)` on `ℝ × Ω` with the product of
`expMeasure 1` (density `e^{-r}`) and `P`; its `L²` norm squares are `∫_0^u e^{(2n-2) r} E |∂^a X(e^r x)|² dr`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace MatrixChaos.NvNoise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Fin d → EuclideanSpace ℝ (Fin d) → Ω → ℝ}

/-- The weight `1_{[0,u)}(r) e^{(n - 1/2) r}`. -/
@[expose] noncomputable def profWeight (n : ℕ) (u : ℝ≥0) (r : ℝ) : ℝ :=
  (Ico (0 : ℝ) u).indicator (fun r => Real.exp (((n : ℝ) - 1 / 2) * r)) r

variable (X) in
/-- The profile of a jet. -/
@[expose] noncomputable def prof (a : Idx d) (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d))
    (z : ℝ × Ω) : ℝ :=
  profWeight a.1 u z.1 * jet X a z.2 (Real.exp z.1 • x)

theorem measurable_profWeight (n : ℕ) (u : ℝ≥0) : Measurable (profWeight n u) :=
  (by fun_prop : Measurable fun r : ℝ => Real.exp (((n : ℝ) - 1 / 2) * r)).indicator
    measurableSet_Ico

theorem profWeight_sq_le (n : ℕ) (u : ℝ≥0) (r : ℝ) :
    profWeight n u r ^ 2 ≤ Real.exp (|2 * (n : ℝ) - 1| * u) := by
  unfold profWeight
  by_cases h : r ∈ Ico (0 : ℝ) u
  · rw [indicator_of_mem h, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have : (2 : ℕ) * (((n : ℝ) - 1 / 2) * r) = (2 * n - 1) * r := by push_cast; ring
    rw [this]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) h.1).trans
      (mul_le_mul_of_nonneg_left h.2.le (abs_nonneg _))
  · rw [indicator_of_notMem h]
    simpa using (Real.exp_pos _).le

theorem norm_exp_smul_le {r u : ℝ} (h : r ∈ Ico 0 u) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Real.exp r • x‖ ≤ Real.exp u * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h.2.le) (norm_nonneg _)

omit [IsProbabilityMeasure P] in
theorem integral_sq_smul_sub {j₁ j₂ : Ω → ℝ} (h₁ : MemLp j₁ 2 P) (h₂ : MemLp j₂ 2 P) (c₁ c₂ : ℝ) :
    ∫ ω, (c₁ * j₁ ω - c₂ * j₂ ω) ^ 2 ∂P = ‖c₁ • h₁.toLp j₁ - c₂ • h₂.toLp j₂‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (c₁ • h₁.toLp j₁) (c₂ • h₂.toLp j₂),
    Lp.coeFn_smul c₁ (h₁.toLp j₁), Lp.coeFn_smul c₂ (h₂.toLp j₂), h₁.coeFn_toLp,
    h₂.coeFn_toLp] with ω e1 e2 e3 e4 e5
  rw [e1, Pi.sub_apply, e2, e3, Pi.smul_apply, Pi.smul_apply, e4, e5]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, smul_eq_mul]

omit [IsProbabilityMeasure P] in
theorem measurable_prof_uncurry (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω)
    (hJm : ∀ a y, Measurable fun ω => jet X a ω y) (a : Idx d) (u : ℝ≥0) :
    Measurable (Function.uncurry fun (x : EuclideanSpace ℝ (Fin d)) (z : ℝ × Ω) =>
      prof X a u x z) :=
  ((measurable_profWeight _ _).comp (measurable_fst.comp measurable_snd)).mul
    ((measurable_jet_uncurry hs hJm a).comp (show Measurable fun p : EuclideanSpace ℝ (Fin d) ×
      (ℝ × Ω) => (Real.exp p.2.1 • p.1, p.2.2) by fun_prop))

omit [IsProbabilityMeasure P] in
theorem measurable_prof (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω)
    (hJm : ∀ a y, Measurable fun ω => jet X a ω y) (a : Idx d) (u : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) : Measurable (prof X a u x) := by
  have h1 : Measurable fun z : ℝ × Ω => (x, z) := measurable_const.prodMk measurable_id
  exact (measurable_prof_uncurry hs hJm a u).comp h1

theorem memLp_prof
    (hg : IsGaussianProcess (fun p : Fin d × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0) (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω)
    (hJm : ∀ a y, Measurable fun ω => jet X a ω y) (a : Idx d) (u : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) : MemLp (prof X a u x) 2 ((expMeasure 1).prod P) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_toLp_jet_le hg hm hs a (Real.exp u * ‖x‖)
  refine memLp_two_prod (measurable_prof hs hJm a u x)
    (fun r => ?_) (M := Real.exp (|2 * (a.1 : ℝ) - 1| * u) * B ^ 2) fun r => ?_
  · have key : (fun ω => prof X a u x (r, ω) ^ 2) =
        fun ω => (profWeight a.1 u r * jet X a ω (Real.exp r • x)) ^ 2 := rfl
    rw [key]
    exact ((memLp_jet hg hm hs a (Real.exp r • x)).const_mul (profWeight a.1 u r)).integrable_sq
  · have hj := memLp_jet hg hm hs a (Real.exp r • x)
    have key : (fun ω => prof X a u x (r, ω) ^ 2) =
        fun ω => (profWeight a.1 u r) ^ 2 * jet X a ω (Real.exp r • x) ^ 2 := by
      funext ω; simp only [prof, mul_pow]
    by_cases h : r ∈ Ico (0 : ℝ) u
    · rw [key, integral_const_mul, integral_sq_toLp hj]
      exact mul_le_mul (profWeight_sq_le _ _ _) (pow_le_pow_left₀ (norm_nonneg _)
        (hB _ (norm_exp_smul_le h x)) 2) (sq_nonneg _) (Real.exp_pos _).le
    · have h0 : profWeight a.1 u r = 0 := by simp [profWeight, h]
      rw [key, h0]
      simpa using mul_nonneg (Real.exp_pos _).le (sq_nonneg B)

variable (hg : IsGaussianProcess (fun p : Fin d × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P)
  (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0) (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω)
  (hJm : ∀ a y, Measurable fun ω => jet X a ω y)

/-- The class of a profile in `L²(expMeasure 1 ⊗ P)`. -/
@[expose] noncomputable def profL2 (a : Idx d) (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    Lp ℝ 2 ((expMeasure 1).prod P) :=
  (memLp_prof hg hm hs hJm a u x).toLp (prof X a u x)

include hg hm hs hJm in
theorem norm_profL2_sub_x_le (a : Idx d) (Λ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ≥0) (x x' : EuclideanSpace ℝ (Fin d)), u ≤ Λ → ‖x‖ ≤ Λ → ‖x'‖ ≤ Λ →
      ‖profL2 hg hm hs hJm a u x - profL2 hg hm hs hJm a u x'‖ ^ 2 ≤ C * ‖x - x'‖ ^ 2 := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_toLp_jet hg hm hs hJm a (Real.exp Λ * Λ)
  refine ⟨Real.exp (|2 * (a.1 : ℝ) - 1| * Λ) * (L * Real.exp Λ) ^ 2 * Λ, by positivity,
    fun u x x' hu hx hx' => ?_⟩
  have hsub : profL2 hg hm hs hJm a u x - profL2 hg hm hs hJm a u x' =
      ((memLp_prof hg hm hs hJm a u x).sub (memLp_prof hg hm hs hJm a u x')).toLp
        (prof X a u x - prof X a u x') :=
    (MemLp.toLp_sub _ _).symm
  rw [hsub]
  refine (norm_toLp_sq_le_prod ((measurable_prof hs hJm a u x).sub (measurable_prof hs hJm a u x'))
    _ (lo := 0) (hi := u) (M := Real.exp (|2 * (a.1 : ℝ) - 1| * Λ) * ((L * Real.exp Λ) * ‖x - x'‖) ^ 2)
    u.2 (by positivity) (fun r ω hr => ?_) fun r => ?_).trans ?_
  · simp [prof, profWeight, hr]
  · have key : (fun ω => ((prof X a u x - prof X a u x') (r, ω)) ^ 2) = fun ω =>
        (profWeight a.1 u r * jet X a ω (Real.exp r • x) -
          profWeight a.1 u r * jet X a ω (Real.exp r • x')) ^ 2 := rfl
    by_cases h : r ∈ Ico (0 : ℝ) u
    · have hΛ : (u : ℝ) ≤ Λ := hu
      have hR (y : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖ ≤ Λ) :
          ‖Real.exp r • y‖ ≤ Real.exp Λ * Λ :=
        (norm_exp_smul_le h y).trans (mul_le_mul (Real.exp_le_exp.2 hΛ) hy
          (norm_nonneg _) (Real.exp_pos _).le)
      have hT := hL (Real.exp r • x') (Real.exp r • x) (hR x' hx') (hR x hx)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hT
      rw [key, integral_sq_smul_sub (memLp_jet hg hm hs a _) (memLp_jet hg hm hs a _),
        ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      refine mul_le_mul ((profWeight_sq_le _ _ _).trans (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left hΛ (abs_nonneg _)))) ?_ (sq_nonneg _) (Real.exp_pos _).le
      refine pow_le_pow_left₀ (norm_nonneg _) (hT.trans ?_) 2
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (h.2.le.trans hΛ)) hL0) (norm_nonneg _)
    · have h0 : profWeight a.1 u r = 0 := by simp [profWeight, h]
      rw [key, h0]
      simpa using mul_nonneg (Real.exp_pos _).le (sq_nonneg ((L * Real.exp Λ) * ‖x - x'‖))
  · have hu' : (u : ℝ) ≤ Λ := hu
    calc _ ≤ Real.exp (|2 * (a.1 : ℝ) - 1| * Λ) * ((L * Real.exp Λ) * ‖x - x'‖) ^ 2 * Λ := by
          rw [sub_zero]; gcongr
      _ = _ := by ring

theorem profWeight_sub_eq_zero {n : ℕ} {u u' : ℝ≥0} (h : u ≤ u') {r : ℝ}
    (hr : r ∉ Ico (u : ℝ) u') : profWeight n u' r - profWeight n u r = 0 := by
  unfold profWeight
  by_cases h0 : r ∈ Ico (0 : ℝ) u
  · rw [indicator_of_mem h0, indicator_of_mem (show r ∈ Ico (0 : ℝ) u' from
    ⟨h0.1, h0.2.trans_le (NNReal.coe_le_coe.2 h)⟩), sub_self]
  · rw [indicator_of_notMem h0, indicator_of_notMem, sub_zero]
    exact fun h1 => hr ⟨not_lt.1 fun h2 => h0 ⟨h1.1, h2⟩, h1.2⟩

include hg hm hs hJm in
theorem norm_profL2_sub_u_le (a : Idx d) (Λ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u u' : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), u ≤ u' → u' ≤ Λ → ‖x‖ ≤ Λ →
      ‖profL2 hg hm hs hJm a u' x - profL2 hg hm hs hJm a u x‖ ^ 2 ≤ C * ((u' : ℝ) - u) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_toLp_jet_le hg hm hs a (Real.exp Λ * Λ)
  refine ⟨Real.exp (|2 * (a.1 : ℝ) - 1| * Λ) * B ^ 2, by positivity, fun u u' x huu hu' hx => ?_⟩
  have hsub : profL2 hg hm hs hJm a u' x - profL2 hg hm hs hJm a u x =
      ((memLp_prof hg hm hs hJm a u' x).sub (memLp_prof hg hm hs hJm a u x)).toLp
        (prof X a u' x - prof X a u x) :=
    (MemLp.toLp_sub _ _).symm
  rw [hsub]
  refine norm_toLp_sq_le_prod ((measurable_prof hs hJm a u' x).sub (measurable_prof hs hJm a u x))
    _ (lo := u) (hi := u') (M := Real.exp (|2 * (a.1 : ℝ) - 1| * Λ) * B ^ 2)
    (NNReal.coe_le_coe.2 huu) (by positivity) (fun r ω hr => ?_) fun r => ?_
  · simp only [Pi.sub_apply, prof, ← sub_mul, profWeight_sub_eq_zero huu hr, zero_mul]
  · have key : (fun ω => ((prof X a u' x - prof X a u x) (r, ω)) ^ 2) = fun ω =>
        ((profWeight a.1 u' r - profWeight a.1 u r) * jet X a ω (Real.exp r • x)) ^ 2 := by
      funext ω; simp only [Pi.sub_apply, prof, sub_mul]
    by_cases h : r ∈ Ico (u : ℝ) u'
    · have h0 : profWeight a.1 u r = 0 := by
        simp [profWeight, not_lt.2 h.1, mem_Ico]
      have hr0 : r ∈ Ico (0 : ℝ) u' := ⟨u.coe_nonneg.trans h.1, h.2⟩
      rw [key, h0, sub_zero]
      simp only [mul_pow]
      rw [integral_const_mul, integral_sq_toLp (memLp_jet hg hm hs a _)]
      refine mul_le_mul ((profWeight_sq_le _ _ _).trans (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left hu' (abs_nonneg _)))) (pow_le_pow_left₀ (norm_nonneg _)
          (hB _ ((norm_exp_smul_le hr0 x).trans (mul_le_mul (Real.exp_le_exp.2 hu') hx
            (norm_nonneg _) (Real.exp_pos _).le))) 2) (sq_nonneg _) (Real.exp_pos _).le
    · rw [key, profWeight_sub_eq_zero huu h]
      simpa using mul_nonneg (Real.exp_pos _).le (sq_nonneg B)

include hg hm hs hJm in
theorem profL2_holder (a : Idx d) (Λ : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (u u' : ℝ≥0) (x x' : EuclideanSpace ℝ (Fin d)), u ≤ Λ → u' ≤ Λ → ‖x‖ ≤ Λ →
      ‖x'‖ ≤ Λ → ‖profL2 hg hm hs hJm a u x - profL2 hg hm hs hJm a u' x'‖ ^ 2 ≤
        C * (|(u : ℝ) - u'| + ‖x - x'‖) := by
  obtain ⟨C₁, hC₁, h₁⟩ := norm_profL2_sub_x_le hg hm hs hJm a Λ
  obtain ⟨C₂, hC₂, h₂⟩ := norm_profL2_sub_u_le hg hm hs hJm a Λ
  refine ⟨(4 * Λ * C₁ + 2 * C₂).toNNReal, fun u u' x x' hu hu' hx hx' => ?_⟩
  have hA := h₁ u x x' hu hx hx'
  have hB : ‖profL2 hg hm hs hJm a u x' - profL2 hg hm hs hJm a u' x'‖ ^ 2 ≤
      C₂ * |(u : ℝ) - u'| := by
    rcases le_total u u' with h | h
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]
      exact h₂ u u' x' h hu' hx'
    · rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]
      exact h₂ u' u x' h hu hx'
  have hd : ‖x - x'‖ ≤ 2 * Λ := (norm_sub_le _ _).trans (by linarith)
  have htri : ‖profL2 hg hm hs hJm a u x - profL2 hg hm hs hJm a u' x'‖ ≤
      ‖profL2 hg hm hs hJm a u x - profL2 hg hm hs hJm a u x'‖ +
      ‖profL2 hg hm hs hJm a u x' - profL2 hg hm hs hJm a u' x'‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [Real.coe_toNNReal _ (by positivity)]
  have hN := norm_nonneg (profL2 hg hm hs hJm a u x - profL2 hg hm hs hJm a u' x')
  have ha := norm_nonneg (profL2 hg hm hs hJm a u x - profL2 hg hm hs hJm a u x')
  have hb := norm_nonneg (profL2 hg hm hs hJm a u x' - profL2 hg hm hs hJm a u' x')
  have hδ0 := norm_nonneg (x - x')
  have hτ := abs_nonneg ((u : ℝ) - u')
  generalize ‖profL2 hg hm hs hJm a u x - profL2 hg hm hs hJm a u' x'‖ = N at *
  generalize ‖profL2 hg hm hs hJm a u x - profL2 hg hm hs hJm a u x'‖ = A at *
  generalize ‖profL2 hg hm hs hJm a u x' - profL2 hg hm hs hJm a u' x'‖ = B at *
  generalize ‖x - x'‖ = δ at *
  generalize |(u : ℝ) - u'| = τ at *
  have hN2 : N ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
    nlinarith [sq_nonneg (A - B), pow_le_pow_left₀ hN htri 2]
  have hδ : C₁ * δ ^ 2 ≤ C₁ * (2 * Λ * δ) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hC₁
  nlinarith [mul_nonneg Λ.coe_nonneg (mul_nonneg hC₁ hτ), mul_nonneg hC₂ hδ0]

end MatrixChaos.NvNoise
