module

public import MatrixChaos.Composition.Double.Coupling2.Weighted
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compEulerBack
import MatrixChaos.Composition.Backward.Partition
import MatrixChaos.Composition.Double.Coupling.Jets
import MatrixChaos.Composition.Instance.Driver

/-! # The Jacobian of the backward Euler scheme against the frozen-position product

For a composition noise `W`, a weight `0 ≤ g ≤ γ` and the backward scheme `compEulerBack W g 0 u N`
with mesh `u / N ≤ 1`, `E|𝒥_N v - 𝒩_N v|² ≤ C γ |v|²`, where `𝒥_N` is its Jacobian at `x` and
`𝒩_N` the product with the position frozen at `x`. The weights satisfy
`∑ g(jh) h ≤ Λ`, and `C` depends only on `d`, `Q`, `Λ`: not on the probability space, `W`, the horizon
`u` or `N` (`sections/07-pf-composition.tex:68`): the instance of
`IsFlowDriver.exists_coupleEuler_diff_weighted` with `ε_k = g e^{-2s} h`, `δ_k = g h`, `ρ_k = e^{s'}`,
`σ_k = 2 γ e^{-2 s'}` for the physical step `[s, s']`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private theorem couple_geom_sum (u : ℝ) {h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) (k : ℕ) :
    ∑ j ∈ range k, h * Real.exp (-2 * (u - (j + 1) * h)) ≤ 2 * Real.exp (-2 * (u - k * h)) := by
  have he : Real.exp (-2 * h) ≤ 1 - h / 2 := by
    have h2 : 2 * h + 1 ≤ Real.exp (2 * h) := by linarith [Real.add_one_le_exp (2 * h)]
    have : Real.exp (-2 * h) = (Real.exp (2 * h))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    rw [this, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    refine le_trans ?_ h2
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  induction k with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ k ih =>
    rw [sum_range_succ]
    have e1 : Real.exp (-2 * (u - k * h)) = Real.exp (-2 * (u - ((k + 1 : ℕ) : ℝ) * h)) *
        Real.exp (-2 * h) := by rw [← Real.exp_add]; push_cast; ring_nf
    have e2 : -2 * (u - ((k : ℕ) + 1) * h) = -2 * (u - ((k + 1 : ℕ) : ℝ) * h) := by push_cast; ring
    have hpos := Real.exp_pos (-2 * (u - ((k + 1 : ℕ) : ℝ) * h))
    rw [e2]
    rw [e1] at ih
    nlinarith [mul_le_mul_of_nonneg_left he hpos.le]

private theorem couple_sq_rpow {b : ℝ} (hb : 0 ≤ b) (m : ℕ) : (b ^ 2) ^ ((m : ℝ) / 2) = b ^ m := by
  rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb,
    show ((2 : ℕ) : ℝ) * ((m : ℝ) / 2) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]

private theorem couple_scale_lintegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Ω → F} {b A : ℝ} (hb : 0 ≤ b) (m : ℕ)
    (hf : ∫⁻ ω, ‖f ω‖ₑ ^ m ∂P ≤ ENNReal.ofReal A) :
    ∫⁻ ω, ‖b • f ω‖ₑ ^ m ∂P ≤ ENNReal.ofReal (b ^ m * A) := by
  simp_rw [enorm_smul, mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top),
    ENNReal.ofReal_mul (pow_nonneg hb _), ENNReal.ofReal_pow hb, Real.enorm_of_nonneg hb]
  exact mul_le_mul' le_rfl hf

private theorem couple_scale_bound {g c K X : ℝ} (hg : 0 ≤ g) (hc : c ≤ K) (hX : 0 ≤ X) (m : ℕ) :
    Real.sqrt g ^ m * (c * X ^ ((m : ℝ) / 2)) ≤ K * (g * X) ^ ((m : ℝ) / 2) := by
  rw [Real.mul_rpow hg hX, ← Real.sq_sqrt hg, couple_sq_rpow (Real.sqrt_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)]
  have : 0 ≤ Real.sqrt g ^ m * X ^ ((m : ℝ) / 2) := mul_nonneg (by positivity) (by positivity)
  nlinarith

omit [MeasurableSpace Ω] in
theorem couple_back_incr (u a a' : ℝ≥0) (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) :
    revNoise W u a' ω y - revNoise W u a ω y = W (u - a) ω y - W (u - a') ω y := by
  simp only [revNoise]
  abel

/-- The grid times of the physical step `m` (backward) and `N - 1 - m` (forward). -/
theorem couple_back_time {u : ℝ≥0} {N m : ℕ} (hm : m < N) :
    u - ((m + 1 : ℕ) : ℝ≥0) * u / N = ((N - 1 - m : ℕ) : ℝ≥0) * u / N ∧
      u - (m : ℝ≥0) * u / N = (((N - 1 - m : ℕ) : ℝ≥0) + 1) * u / N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = m + k + 1 := ⟨N - m - 1, by omega⟩
  have hN : ((m + k + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
  have hle (a : ℕ) (ha : a ≤ m + k + 1) : (a : ℝ≥0) * u / ((m + k + 1 : ℕ) : ℝ≥0) ≤ u := by
    rw [div_le_iff₀ (pos_iff_ne_zero.2 hN), mul_comm u]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) zero_le
  rw [show m + k + 1 - 1 - m = k by omega]
  refine ⟨?_, ?_⟩ <;> rw [← NNReal.coe_inj, NNReal.coe_sub (hle _ (by omega))] <;> push_cast <;>
    field_simp <;> ring

/-- **The Jacobian of the backward scheme against the frozen-position product.** -/
theorem IsCompNoise.exists_coupleBack_vec (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), IsCompNoise P W Q →
      ∀ u : ℝ≥0, ∀ γ : ℝ, 0 < γ → ∀ g : ℝ≥0 → ℝ, (∀ r, 0 ≤ g r ∧ g r ≤ γ) →
      ∀ N : ℕ, 0 < N → (u : ℝ) ≤ N → ∑ j ∈ range N, g (j * u / N) * ((u : ℝ) / N) ≤ Λ →
      ∀ x v : EuclideanSpace ℝ (Fin d), v ≠ 0 →
      MemLp (fun ω => fderiv ℝ (compEulerBack W g 0 u N ω) x v -
        coupleNVec (revNoise W u) (fun _ a' => Real.sqrt (g (u - a')))
          (fun k : ℕ => (k : ℝ≥0) * u / N) x v N ω) 2 P ∧
      ∫ ω, ‖fderiv ℝ (compEulerBack W g 0 u N ω) x v -
        coupleNVec (revNoise W u) (fun _ a' => Real.sqrt (g (u - a')))
          (fun k : ℕ => (k : ℝ≥0) * u / N) x v N ω‖ ^ 2 ∂P ≤ C * γ * ‖v‖ ^ 2 := by
  obtain ⟨c1, hc1, J1⟩ := exists_coupleJet_position (d := d) (Q := Q) hQ
  obtain ⟨c2, hc2, J2⟩ := exists_coupleJet_fderiv (d := d) (Q := Q) hQ
  obtain ⟨c3, hc3, J3⟩ := exists_coupleJet_sub hd hQ
  have hK : 0 ≤ c1 + c2 + c3 := by positivity
  obtain ⟨C0, hC0, hG⟩ := exists_coupleEuler_diff_weighted (d := d) hK Λ
  refine ⟨C0 * max Λ 0 * 2, by positivity,
    fun {Ω} _ P _ W hW u γ hγ g hg N hN hu1 hΛ x v hv => ?_⟩
  set hh : ℝ := (u : ℝ) / N with hhdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hh0 : 0 ≤ hh := by positivity
  have hh1 : hh ≤ 1 := (div_le_one hNpos).2 hu1
  have hhN : hh * N = u := by rw [hhdef]; field_simp
  set τ : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * u / N with hτdef
  have hτR (k : ℕ) : ((τ k : ℝ≥0) : ℝ) = k * hh := by simp only [τ, hhdef]; push_cast; ring
  have hτu (k : ℕ) (hk : k ≤ N) : τ k ≤ u := by
    rw [← NNReal.coe_le_coe, hτR, ← hhN, mul_comm hh]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh0
  have hsR (k : ℕ) (hk : k ≤ N) : ((u - τ k : ℝ≥0) : ℝ) = u - k * hh := by
    rw [NNReal.coe_sub (hτu k hk), hτR]
  have hτle (k : ℕ) : τ k ≤ τ (k + 1) := by
    rw [← NNReal.coe_le_coe, hτR, hτR]
    push_cast
    nlinarith
  have hstep (k : ℕ) (hk : k < N) : (((u - τ k : ℝ≥0) - (u - τ (k + 1)) : ℝ≥0) : ℝ) = hh := by
    rw [NNReal.coe_sub (tsub_le_tsub_left (hτle k) u), hsR k hk.le, hsR (k + 1) hk]
    push_cast
    ring
  have hE : compEulerBack W g 0 u N = flowEuler (revNoise W u)
      (fun _ a' => Real.sqrt (g (u - a'))) ((List.range (N + 1)).map τ) := by
    rw [compEulerBack_eq_flowEuler_horizon zero_le le_rfl hN]
    congr 1
    simp only [gridOn, tsub_self, zero_add, tsub_zero, τ]
  set δ : ℕ → ℝ := fun k => g (u - τ (k + 1)) * hh with hδdef
  set ε : ℕ → ℝ := fun k => g (u - τ (k + 1)) *
    (Real.exp (-2 * ((u - τ (k + 1) : ℝ≥0) : ℝ)) * hh) with hεdef
  set ρ : ℕ → ℝ := fun k => Real.exp ((u - τ k : ℝ≥0) : ℝ) with hρdef
  set σ : ℕ → ℝ := fun k => 2 * γ * Real.exp (-2 * ((u - τ k : ℝ≥0) : ℝ)) with hσdef
  have hg0 (k : ℕ) : 0 ≤ g (u - τ (k + 1)) := (hg _).1
  have hδ0 (k : ℕ) : 0 ≤ δ k := mul_nonneg (hg0 k) hh0
  have hε0 (k : ℕ) : 0 ≤ ε k := mul_nonneg (hg0 k) (by positivity)
  have hεδ (k : ℕ) : ε k ≤ δ k := by
    have : Real.exp (-2 * ((u - τ (k + 1) : ℝ≥0) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := NNReal.coe_nonneg (u - τ (k + 1)); linarith)
    exact mul_le_mul_of_nonneg_left (by nlinarith) (hg0 k)
  have hsum : ∑ k ∈ range N, δ k ≤ Λ := by
    rw [← sum_range_reflect (fun j => g (j * u / N) * ((u : ℝ) / N)) N] at hΛ
    refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_)) hΛ
    have hk' := mem_range.1 hk
    simp only [δ]
    congr 2
    exact (couple_back_time hk').1
  have hle (k : ℕ) : u - τ (k + 1) ≤ u - τ k := tsub_le_tsub_left (hτle k) u
  have hK1 : c1 ≤ c1 + c2 + c3 := by linarith
  have hK2 : c2 ≤ c1 + c2 + c3 := by linarith
  have hK3 : c3 ≤ c1 + c2 + c3 := by linarith
  have H1 : ∀ k < N, ∀ m : ℕ, m = 2 ∨ m = 4 → ∀ y, ∫⁻ ω, ‖Real.sqrt (g (u - τ (k + 1))) •
      (revNoise W u (τ (k + 1)) ω y - revNoise W u (τ k) ω y)‖ₑ ^ m ∂P ≤
        ENNReal.ofReal ((c1 + c2 + c3) * ε k ^ ((m : ℝ) / 2)) := by
    intro k hk m hm y
    simp only [couple_back_incr]
    refine (couple_scale_lintegral (Real.sqrt_nonneg _) m (J1 P W hW (hle k) y m hm)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hstep k hk]
    exact couple_scale_bound (hg0 k) hK1 (by positivity) m
  have H2 : ∀ k < N, ∀ m : ℕ, m = 2 ∨ m = 4 → ∀ y, ∫⁻ ω, ‖Real.sqrt (g (u - τ (k + 1))) •
      fderiv ℝ (fun z => revNoise W u (τ (k + 1)) ω z - revNoise W u (τ k) ω z) y‖ₑ ^ m ∂P ≤
        ENNReal.ofReal ((c1 + c2 + c3) * δ k ^ ((m : ℝ) / 2)) := by
    intro k hk m hm y
    simp only [couple_back_incr]
    refine (couple_scale_lintegral (Real.sqrt_nonneg _) m (J2 P W hW (hle k) y m hm)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hstep k hk]
    exact couple_scale_bound (hg0 k) hK2 hh0 m
  have H3 : ∀ k < N, ∀ y, ∫⁻ ω, ‖Real.sqrt (g (u - τ (k + 1))) •
      (fderiv ℝ (fun z => revNoise W u (τ (k + 1)) ω z - revNoise W u (τ k) ω z) y -
        fderiv ℝ (fun z => revNoise W u (τ (k + 1)) ω z - revNoise W u (τ k) ω z) x)‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal ((c1 + c2 + c3) * δ k * (ρ k * ‖y - x‖) ^ 2) := by
    intro k hk y
    simp only [couple_back_incr]
    refine (couple_scale_lintegral (Real.sqrt_nonneg _) 2 (J3 P W hW (hle k) y x)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hstep k hk, mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt (hg0 k)]
    have h0 : 0 ≤ g (u - τ (k + 1)) * (hh * (Real.exp (2 * ((u - τ k : ℝ≥0) : ℝ)) *
      ‖y - x‖ ^ 2)) := mul_nonneg (hg0 k) (by positivity)
    simp only [δ, Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_right hK3 h0]
  have hσ : ∀ k < N, 0 < σ k ∧ ∑ j ∈ range k, ε j ≤ σ k ∧
      ρ k ^ 2 * σ k * ‖v‖ ^ 2 ≤ 2 * γ * ‖v‖ ^ 2 := by
    intro k hk
    refine ⟨by simp only [σ]; positivity, ?_, ?_⟩
    · have h1 : ∀ j ∈ range k, ε j ≤ γ * (hh * Real.exp (-2 * (u - (j + 1) * hh))) := by
        intro j hj
        have hj' : j + 1 ≤ N := by have := mem_range.1 hj; omega
        simp only [ε]
        rw [hsR _ hj']
        push_cast
        calc _ ≤ γ * (Real.exp (-2 * (u - (j + 1) * hh)) * hh) :=
              mul_le_mul_of_nonneg_right (hg _).2 (by positivity)
          _ = _ := by ring
      refine (sum_le_sum h1).trans ?_
      rw [← mul_sum]
      simp only [σ]
      rw [hsR _ hk.le]
      have := couple_geom_sum (u : ℝ) hh0 hh1 k
      nlinarith [this]
    · simp only [ρ, σ]
      rw [← Real.exp_nat_mul]
      simp only [Nat.cast_ofNat]
      have : Real.exp (2 * ((u - τ k : ℝ≥0) : ℝ)) *
        Real.exp (-2 * ((u - τ k : ℝ≥0) : ℝ)) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      exact le_of_eq (by linear_combination (2 * γ * ‖v‖ ^ 2) * this)
  have hτ' : ∀ k < N, (0 : ℝ≥0) ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ u :=
    fun k hk => ⟨zero_le, hτle k, hτu (k + 1) hk⟩
  have key := hG (hW.isFlowDriver_rev hd hQ u) (fun _ a' => Real.sqrt (g (u - a'))) δ ε ρ σ N τ hτ' (fun k _ => hδ0 k)
    (fun k _ => hε0 k) (fun k _ => (Real.exp_pos _).le) hsum
    (((sum_le_sum fun k _ => hεδ k)).trans hsum) x v hv (2 * γ * ‖v‖ ^ 2) H1 H2 H3 hσ
  rw [hE]
  refine ⟨key.1, key.2.trans ?_⟩
  have hM : 0 ≤ 2 * γ * ‖v‖ ^ 2 := by positivity
  calc C0 * (∑ k ∈ range N, δ k) * (2 * γ * ‖v‖ ^ 2) ≤ C0 * max Λ 0 * (2 * γ * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsum.trans (le_max_left _ _)) hC0) hM
    _ = _ := by ring

end MatrixChaos
