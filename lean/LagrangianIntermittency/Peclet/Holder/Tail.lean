module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Exponential moment of an integer-valued scale from its tail (`05-peclet.tex:39-41`)

`e^{λn} = ∑_{N ≤ n} c_N` with `c_0 = 1`, `c_{N+1} = e^{λ(N+1)} - e^{λN}`, so that
`E[e^{λX}] = ∑_N c_N P[X ≥ N]`; the terms `N ≤ k` are bounded by `1` and the others by the tail. -/

public section

open MeasureTheory Finset

namespace LagrangianIntermittency

/-- The increments of `n ↦ e^{λn}`. -/
private noncomputable def liholder_c (lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | N + 1 => Real.exp (lam * ((N + 1 : ℕ) : ℝ)) - Real.exp (lam * N)

private theorem liholder_c_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (N : ℕ) : 0 ≤ liholder_c lam N := by
  cases N with
  | zero => exact zero_le_one
  | succ N =>
    refine sub_nonneg.2 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ h0))
    exact_mod_cast Nat.le_succ N

private theorem liholder_c_sum (lam : ℝ) (n : ℕ) :
    ∑ N ∈ range (n + 1), liholder_c lam N = Real.exp (lam * n) := by
  induction n with
  | zero => simp [liholder_c]
  | succ n ih => rw [sum_range_succ, ih, liholder_c]; ring

private theorem liholder_c_le {lam : ℝ} (N : ℕ) :
    liholder_c lam (N + 1) ≤ lam * Real.exp (lam * ((N + 1 : ℕ) : ℝ)) := by
  rw [liholder_c]
  have h1 : Real.exp (lam * N) = Real.exp (lam * ((N + 1 : ℕ) : ℝ)) * Real.exp (-lam) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have h2 := Real.add_one_le_exp (-lam)
  have h3 := Real.exp_pos (lam * ((N + 1 : ℕ) : ℝ))
  rw [h1]
  nlinarith

/-- The real-number estimate behind (e.pe.expmoment): `b = a - λ`, `k ≥ C + 1`. -/
private theorem liholder_tail_real {a lam C : ℝ} {k : ℕ} (ha : 0 < a)
    (hl : lam ≤ a / 2) (hC : 0 ≤ C) (hk : C + 1 ≤ k) :
    C * lam * Real.exp (a * C) * Real.exp (-(a - lam) * ((k : ℝ) + 1)) ≤
      C * Real.exp (lam * k) * (1 - Real.exp (-(a - lam))) := by
  have hb : 0 < a - lam := by linarith
  have hD : (a - lam) * Real.exp (-(a - lam)) ≤ 1 - Real.exp (-(a - lam)) := by
    have := Real.add_one_le_exp (a - lam)
    have h := Real.exp_pos (-(a - lam))
    have h1 : Real.exp (a - lam) * Real.exp (-(a - lam)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  have hE : Real.exp (a * C) * Real.exp (-(a - lam) * ((k : ℝ) + 1)) ≤
      Real.exp (lam * k) * Real.exp (-(a - lam)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have hCk : 0 ≤ C * Real.exp (lam * k) := by positivity
  calc C * lam * Real.exp (a * C) * Real.exp (-(a - lam) * ((k : ℝ) + 1))
      = C * (lam * (Real.exp (a * C) * Real.exp (-(a - lam) * ((k : ℝ) + 1)))) := by ring
    _ ≤ C * ((a - lam) * (Real.exp (lam * k) * Real.exp (-(a - lam)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hE (by positivity) hb.le) hC
    _ = C * Real.exp (lam * k) * ((a - lam) * Real.exp (-(a - lam))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hCk

/-- Fubini: `E e^{λX} = ∑_N c_N P[X ≥ N]`. -/
private theorem liholder_lintegral_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Ω → ℕ} (hX : Measurable X) {lam : ℝ} (h0 : 0 ≤ lam) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X ω)) ∂μ =
      ∑' N : ℕ, ENNReal.ofReal (liholder_c lam N) * μ {ω | N ≤ X ω} := by
  classical
  have hmeas : ∀ N : ℕ, MeasurableSet {ω | N ≤ X ω} := fun N ↦
    hX (measurableSet_Ici : MeasurableSet (Set.Ici N))
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (lam * X ω)) =
      ∑' N : ℕ, {ω | N ≤ X ω}.indicator (fun _ ↦ ENNReal.ofReal (liholder_c lam N)) ω := by
    intro ω
    rw [tsum_eq_sum (s := range (X ω + 1)), ← liholder_c_sum, ENNReal.ofReal_sum_of_nonneg
      (fun N _ ↦ liholder_c_nonneg h0 N)]
    · refine sum_congr rfl fun N hN ↦ ?_
      rw [Set.indicator_of_mem]
      simpa [Nat.lt_succ_iff] using hN
    · intro N hN
      refine Set.indicator_of_notMem ?_ _
      simpa [Nat.lt_succ_iff] using hN
  simp_rw [hpt]
  rw [lintegral_tsum fun N ↦ (measurable_const.indicator (hmeas N)).aemeasurable]
  refine tsum_congr fun N ↦ ?_
  rw [lintegral_indicator_const (hmeas N)]

/-- The terms `N ≥ k + 1` of the series are dominated by a geometric series. -/
private theorem liholder_terms_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Ω → ℕ} {C a lam : ℝ} {k : ℕ} (hC : 0 < C) (ha : 0 < a) (h0 : 0 ≤ lam) (hla : lam ≤ a / 2)
    (hk : C + 1 ≤ (k : ℝ))
    (htail : ∀ N : ℕ, μ {ω | N ≤ X ω} ≤ ENNReal.ofReal (C * Real.exp (-(a * ((N : ℝ) - C))))) :
    ∑' i : ℕ, ENNReal.ofReal (liholder_c lam (i + (k + 1))) * μ {ω | i + (k + 1) ≤ X ω} ≤
      ENNReal.ofReal (C * Real.exp (lam * k)) := by
  set b : ℝ := a - lam with hb_def
  have hb : 0 < b := by linarith
  set r : ℝ := Real.exp (-b) with hr_def
  have hr1 : r < 1 := by rw [hr_def]; simpa using Real.exp_lt_exp.2 (neg_neg_of_pos hb)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  set G : ℝ := C * lam * Real.exp (a * C) * Real.exp (-b * ((k : ℝ) + 1)) with hG_def
  have hG0 : 0 ≤ G := by positivity
  have hterm : ∀ i : ℕ, ENNReal.ofReal (liholder_c lam (i + (k + 1))) *
      μ {ω | i + (k + 1) ≤ X ω} ≤ ENNReal.ofReal (G * r ^ i) := by
    intro i
    obtain ⟨N, hN⟩ : ∃ N : ℕ, i + (k + 1) = N + 1 := ⟨i + k, by omega⟩
    rw [hN]
    refine (mul_le_mul' le_rfl (htail (N + 1))).trans ?_
    rw [← ENNReal.ofReal_mul (liholder_c_nonneg h0 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := liholder_c_le (lam := lam) N
    have h2 : Real.exp (lam * ((N + 1 : ℕ) : ℝ)) * Real.exp (-(a * (((N + 1 : ℕ) : ℝ) - C))) =
        Real.exp (a * C) * Real.exp (-b * ((k : ℝ) + 1)) * r ^ i := by
      rw [hr_def, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have : (N : ℝ) + 1 = i + (k + 1) := by exact_mod_cast hN.symm
      rw [hb_def]; push_cast; rw [this]; ring
    calc _ ≤ lam * Real.exp (lam * ((N + 1 : ℕ) : ℝ)) *
            (C * Real.exp (-(a * (((N + 1 : ℕ) : ℝ) - C)))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = C * lam * (Real.exp (lam * ((N + 1 : ℕ) : ℝ)) *
            Real.exp (-(a * (((N + 1 : ℕ) : ℝ) - C)))) := by ring
      _ = G * r ^ i := by rw [h2, hG_def]; ring
  have hsumG : Summable fun i : ℕ ↦ G * r ^ i := (summable_geometric_of_lt_one hr0 hr1).mul_left G
  calc _ ≤ ∑' i : ℕ, ENNReal.ofReal (G * r ^ i) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' i : ℕ, G * r ^ i) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) hsumG).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
        have hD : 0 < 1 - r := by linarith
        rw [← div_eq_mul_inv, div_le_iff₀ hD]
        have := liholder_tail_real ha hla hC.le hk
        rwa [← hb_def] at this

/-- (e.pe.expmoment): an `ℕ`-valued `X` with `P[X ≥ N] ≤ C exp(-(N-C)/(4Cγ))` has
`E[e^{λX}] ≤ (1+C) e^{λ k}` for `k = ⌈C⌉ + 1` and `0 ≤ λ ≤ (8Cγ)⁻¹`. -/
theorem liholder_expMoment_of_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℕ} (hX : Measurable X) {C γ : ℝ} (hC : 1 ≤ C) (hγ : 0 < γ)
    (htail : ∀ N : ℕ, μ {ω | N ≤ X ω} ≤
      ENNReal.ofReal (C * Real.exp (-((1 - 1 / 2 : ℝ) ^ 2 * ((N : ℝ) - C)) / (C * γ))))
    {lam : ℝ} (h0 : 0 ≤ lam) (hl : lam ≤ (8 * C * γ)⁻¹) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X ω)) ∂μ ≤
      ENNReal.ofReal ((1 + C) * Real.exp (lam * ((⌈C⌉₊ + 1 : ℕ) : ℝ))) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = (1 - 1 / 2 : ℝ) ^ 2 / (C * γ) := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; positivity
  have hla : lam ≤ a / 2 := by
    refine hl.trans (le_of_eq ?_)
    rw [ha_def]; ring
  have hk : C + 1 ≤ ((⌈C⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil C]
  have htail' : ∀ N : ℕ, μ {ω | N ≤ X ω} ≤
      ENNReal.ofReal (C * Real.exp (-(a * ((N : ℝ) - C)))) := by
    intro N
    refine (htail N).trans (le_of_eq ?_)
    rw [ha_def]; congr 3; ring
  set k : ℕ := ⌈C⌉₊ + 1 with hk_def
  set f : ℕ → ENNReal := fun N ↦ ENNReal.ofReal (liholder_c lam N) * μ {ω | N ≤ X ω} with hf
  have hsplit : ∑ N ∈ range (k + 1), f N + ∑' i : ℕ, f (i + (k + 1)) = ∑' N, f N :=
    Summable.sum_add_tsum_nat_add' (f := f) (k := k + 1) ENNReal.summable
  rw [liholder_lintegral_eq μ hX h0, ← hsplit]
  have hfirst : ∑ N ∈ range (k + 1), f N ≤ ENNReal.ofReal (Real.exp (lam * (k : ℝ))) := by
    calc _ ≤ ∑ N ∈ range (k + 1), ENNReal.ofReal (liholder_c lam N) * 1 :=
          sum_le_sum fun N _ ↦ mul_le_mul' le_rfl prob_le_one
      _ = _ := by
          simp_rw [mul_one]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun N _ ↦ liholder_c_nonneg h0 N), liholder_c_sum]
  calc _ ≤ ENNReal.ofReal (Real.exp (lam * (k : ℝ))) +
        ENNReal.ofReal (C * Real.exp (lam * (k : ℝ))) :=
        add_le_add hfirst (liholder_terms_le μ hC0 ha h0 hla hk htail')
    _ = _ := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
        congr 1; ring

end LagrangianIntermittency
