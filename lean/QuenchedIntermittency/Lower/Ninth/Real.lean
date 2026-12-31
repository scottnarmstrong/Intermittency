module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Real-variable facts for the central ninth (Corollary 3.2, `05-lower.tex:47-49`)

The depth `k_N = ⌈(3/c₀) log (N+3)⌉` and the bounds of the proof: `k₀ ≤ k_N ≤ N - 2 - k_in`,
`k_N ≤ (4/c₀) log (N+3)`, the decay of the left side of (e.lower.eta) in `k`, and the comparison of
the exponents in (e.lower.bound) and (e.ninth.bound). -/

public section

open Filter Topology

namespace QuenchedIntermittency.Ninth

/-- The depth `k_N` of the proof of Corollary 3.2. -/
noncomputable def depth (c₀ : ℝ) (N : ℕ) : ℤ := ⌈(3 / c₀) * Real.log ((N : ℝ) + 3)⌉

lemma depth_ge {c₀ : ℝ} (N : ℕ) : (3 / c₀) * Real.log ((N : ℝ) + 3) ≤ (depth c₀ N : ℝ) :=
  Int.le_ceil _

lemma depth_le {c₀ : ℝ} (hc : 0 < c₀) (hc1 : c₀ ≤ 1) (N : ℕ) :
    (depth c₀ N : ℝ) ≤ (4 / c₀) * Real.log ((N : ℝ) + 3) := by
  have h1 : (1 : ℝ) ≤ Real.log ((N : ℝ) + 3) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_three
    have : (3 : ℝ) ≤ (N : ℝ) + 3 := by simp
    linarith
  have h2 := Int.ceil_lt_add_one ((3 / c₀) * Real.log ((N : ℝ) + 3))
  have h3 : 1 ≤ (1 / c₀) * Real.log ((N : ℝ) + 3) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc]; linarith
  have : (4 / c₀) * Real.log ((N : ℝ) + 3) =
      (3 / c₀) * Real.log ((N : ℝ) + 3) + (1 / c₀) * Real.log ((N : ℝ) + 3) := by ring
  unfold depth; linarith

lemma tendsto_depth {c₀ : ℝ} (hc : 0 < c₀) :
    Tendsto (fun N : ℕ ↦ (depth c₀ N : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono depth_ge ?_
  refine Tendsto.const_mul_atTop (by positivity) ?_
  exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- `k_N ≤ N - 2 - K` for large `N`. -/
lemma eventually_depth_le {c₀ : ℝ} (hc : 0 < c₀) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, (depth c₀ N : ℝ) + 2 + K ≤ N := by
  have hlo : Real.log =o[atTop] (fun x : ℝ ↦ x) := Real.isLittleO_log_id_atTop
  have hlo' := (hlo.comp_tendsto
    (tendsto_atTop_add_const_right _ (3 : ℝ) tendsto_natCast_atTop_atTop))
  have hb := hlo'.def (c := c₀ / 6) (by positivity)
  filter_upwards [hb, eventually_ge_atTop (⌈2 * |K| + 10⌉₊)] with N hN hN2
  have hlog : Real.log ((N : ℝ) + 3) ≤ c₀ / 6 * ((N : ℝ) + 3) := by
    have := hN
    simp only [Function.comp, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (by rw [abs_of_pos (by positivity)]))
  have hN2' : 2 * |K| + 10 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN2)
  have h1 := Int.ceil_lt_add_one ((3 / c₀) * Real.log ((N : ℝ) + 3))
  have h2 : (3 / c₀) * Real.log ((N : ℝ) + 3) ≤ ((N : ℝ) + 3) / 2 := by
    calc (3 / c₀) * Real.log ((N : ℝ) + 3) ≤ (3 / c₀) * (c₀ / 6 * ((N : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = ((N : ℝ) + 3) / 2 := by field_simp; ring
  have := le_abs_self K
  unfold depth; linarith

lemma tendsto_poly_mul_rpow {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ ↦ (x + 3) ^ 12 * (3 : ℝ) ^ (-(β * x))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 12 (β * Real.log 3)
    (by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); positivity)).comp
    (tendsto_atTop_add_const_right _ (3 : ℝ) tendsto_id)
  have h2 := h.const_mul (Real.exp (3 * (β * Real.log 3)))
  rw [mul_zero] at h2
  refine h2.congr fun x ↦ ?_
  simp only [Function.comp, id]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, ← mul_assoc, mul_comm _ ((x + 3) ^ 12), mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- The left side of (e.lower.eta) tends to `0` with `k` (at `m - m' = 2`). -/
lemma exists_eta_small {C₁ Cα γ η : ℝ} {Δ : ℕ} (hC : 0 ≤ C₁) (hΔ : 1 ≤ Δ) (hη : 0 < η) :
    ∃ K : ℤ, ∀ k : ℤ, K ≤ k →
      C₁ * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * (2 : ℝ)) *
        ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
          (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η / 5 := by
  set b : ℝ := min (3 / 32) (1 / (10 * (Δ : ℝ))) with hb
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hbpos : 0 < b := lt_min (by norm_num) (by positivity)
  set L : ℝ := C₁ * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * (2 : ℝ)) * ((3 : ℝ) ^ (3 / 4 : ℝ) + 1) with hL
  have hLnn : 0 ≤ L := by positivity
  have hT := tendsto_poly_mul_rpow hbpos
  have hε : 0 < η / 5 / (L + 1) := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hT.eventually (ge_mem_nhds hε))
  refine ⟨max 0 ⌈K⌉, fun k hk ↦ ?_⟩
  have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast (le_max_left _ _).trans hk
  have hkK : K ≤ (k : ℝ) :=
    (Int.le_ceil K).trans (by exact_mod_cast (le_max_right _ _).trans hk)
  have h1 := hK k hkK
  have hfl : (k : ℝ) / 8 - 1 ≤ (⌊(k : ℝ) / 8⌋ : ℝ) := (Int.sub_one_lt_floor _).le
  have e1 : (3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) ≤
      (3 : ℝ) ^ (3 / 4 : ℝ) * (3 : ℝ) ^ (-(b * k)) := by
    rw [← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : b ≤ 3 / 32 := min_le_left _ _
    nlinarith
  have e2 : (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ)))) ≤ (3 : ℝ) ^ (-(b * k)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : b ≤ 1 / (10 * (Δ : ℝ)) := min_le_right _ _
    rw [neg_le_neg_iff, div_eq_mul_one_div, mul_comm b]
    exact mul_le_mul_of_nonneg_left this hk0
  have hpos : 0 ≤ ((k : ℝ) + 3) ^ 12 := by positivity
  have hP : 0 ≤ (3 : ℝ) ^ (-(b * k)) := by positivity
  calc _ ≤ C₁ * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * (2 : ℝ)) *
        (((3 : ℝ) ^ (3 / 4 : ℝ) + 1) * (3 : ℝ) ^ (-(b * k))) := by
        gcongr
        linarith
    _ = L * (((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (-(b * k))) := by rw [hL]; ring
    _ ≤ (L + 1) * (η / 5 / (L + 1)) := by
        gcongr
        linarith
    _ = η / 5 := by field_simp

/-- The comparison of the exponents of (e.lower.bound) and (e.ninth.bound): `A = A_d(p)`,
`T = m - m' + k = 2 + k_N`, `2γA ≤ p`, `3^{k_N} ≤ (N+3)^{4 log 3 / c₀}`. -/
lemma ninth_exponent_le {A γ p h Cexp c₀ T cs η : ℝ} {N : ℕ} (hc : 0 < c₀) (hA : 0 ≤ A)
    (hγ : 0 < γ) (hp : 0 ≤ p) (hh : 1 ≤ h) (hC : 0 ≤ Cexp) (hcs : 0 ≤ cs) (hη : 0 ≤ η)
    (h2A : 2 * γ * A ≤ p) (hT0 : 0 ≤ T) (hT : T ≤ 2 + (4 / c₀) * Real.log ((N : ℝ) + 3)) :
    ((3 : ℝ) ^ (-(1 + Cexp)) * cs) ^ p * η ^ (p / 2) *
        ((N : ℝ) + 3) ^ (-(4 * Real.log 3 / c₀ * (1 + Cexp) * γ * A)) ≤
      cs ^ p * η ^ (p / 2) * (3 : ℝ) ^ (-(γ * (A * (1 + Cexp / h) - p / 2) * T)) := by
  have h3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hL : 0 ≤ Real.log ((N : ℝ) + 3) := Real.log_nonneg (by have : (0 : ℝ) ≤ N := by positivity
                                                              linarith)
  rw [Real.mul_rpow (by positivity) hcs, ← Real.rpow_mul (by norm_num)]
  have key : (3 : ℝ) ^ (-(1 + Cexp) * p) * ((N : ℝ) + 3) ^ (-(4 * Real.log 3 / c₀ * (1 + Cexp) * γ * A))
      ≤ (3 : ℝ) ^ (-(γ * (A * (1 + Cexp / h) - p / 2) * T)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 3), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e1 : A * (1 + Cexp / h) ≤ A * (1 + Cexp) := by
      gcongr
      exact div_le_self hC hh
    have e2 : γ * (A * (1 + Cexp / h) - p / 2) * T ≤ γ * (A * (1 + Cexp)) * T := by
      have : A * (1 + Cexp / h) - p / 2 ≤ A * (1 + Cexp) := by linarith
      gcongr
    have e3 : γ * (A * (1 + Cexp)) * T ≤
        γ * (A * (1 + Cexp)) * (2 + (4 / c₀) * Real.log ((N : ℝ) + 3)) := by gcongr
    have e4 : γ * (A * (1 + Cexp)) * 2 ≤ (1 + Cexp) * p := by nlinarith
    have : γ * (A * (1 + Cexp)) * ((4 / c₀) * Real.log ((N : ℝ) + 3)) * Real.log 3 =
        Real.log ((N : ℝ) + 3) * (4 * Real.log 3 / c₀ * (1 + Cexp) * γ * A) := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_right (e2.trans e3) h3.le]
  calc _ = cs ^ p * η ^ (p / 2) * ((3 : ℝ) ^ (-(1 + Cexp) * p) *
        ((N : ℝ) + 3) ^ (-(4 * Real.log 3 / c₀ * (1 + Cexp) * γ * A))) := by ring
    _ ≤ _ := by gcongr

/-- `A_d(p) ≥ 0` and `2 γ A_d(p) ≤ p` when `p ≥ 2`, `d ≥ 1`, `γ p² ≤ 1`. -/
lemma growth_facts {d : ℕ} {γ p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) (hγ : 0 < γ) (h : γ * p ^ 2 ≤ 1) :
    0 ≤ p * (p + d) / (2 * (d + 2)) ∧ 2 * γ * (p * (p + d) / (2 * (d + 2))) ≤ p := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨by positivity, ?_⟩
  have h1 : p * (p + d) / (2 * (d + 2)) ≤ p ^ 2 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ d) (by linarith : (0 : ℝ) ≤ p))
      (by linarith : (0 : ℝ) ≤ p - 2)]
  nlinarith

end QuenchedIntermittency.Ninth
