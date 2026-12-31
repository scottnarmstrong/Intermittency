module

public import MatrixChaos.Composition.Double.Cells.Discrete
public import MatrixChaos.Composition.Double.Coupling2.Backward
import MatrixChaos.Composition.Double.Coupling.Jets
import MatrixChaos.Composition.Instance.Driver

/-! # Two frozen positions in the backward scheme

For the backward scheme with weights `0 ≤ g ≤ γ`, `∑ g(jh) h ≤ Λ`, mesh `h = u / N ≤ 1`, and two
positions with `e^u |x - x'| ≤ R`, the frozen-position products of the time-reversed driver satisfy
`E|𝒩^x_N v - 𝒩^{x'}_N v|² ≤ C γ R² |v|²` (`sections/07-pf-composition.tex:73`): the instance of
`exists_coupleNVec_sub_moment` with `δ_k = g h`, `ε_k = δ_k (e^{u-τ_k}|x - x'|)²`; the decay
`∑ h e^{-2 k h} ≤ 2` of the weights gives `∑ ε_k ≤ 2 γ R²`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- `∑_{k<N} h e^{-2kh} ≤ 2` for a mesh `0 ≤ h ≤ 1`. -/
private theorem cells_geom_sum {h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) (N : ℕ) :
    ∑ k ∈ range N, h * Real.exp (-2 * (k * h)) ≤ 2 := by
  rcases hh.eq_or_lt with rfl | hpos
  · simp
  set r := Real.exp (-2 * h) with hr
  have hr1 : r ≤ 1 - h / 2 := by
    have h2 : 2 * h + 1 ≤ Real.exp (2 * h) := by linarith [Real.add_one_le_exp (2 * h)]
    have : r = (Real.exp (2 * h))⁻¹ := by rw [hr, ← Real.exp_neg]; ring_nf
    rw [this, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    refine le_trans ?_ h2
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hr0 : 0 < r := Real.exp_pos _
  have hrk (k : ℕ) : Real.exp (-2 * (k * h)) = r ^ k := by
    rw [hr, ← Real.exp_nat_mul]; ring_nf
  simp only [hrk, ← mul_sum]
  have hne : r ≠ 1 := by linarith
  rw [geom_sum_eq hne, div_eq_mul_inv]
  have hpow : 0 ≤ r ^ N := pow_nonneg hr0.le _
  have hden : 0 < 1 - r := by linarith
  have : (r ^ N - 1) * (r - 1)⁻¹ ≤ (1 - r)⁻¹ := by
    rw [show (r - 1)⁻¹ = -(1 - r)⁻¹ by rw [← neg_sub, inv_neg]]
    have := inv_pos.2 hden
    nlinarith
  calc h * ((r ^ N - 1) * (r - 1)⁻¹) ≤ h * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left this hh
    _ ≤ h * (2 / h) := by
        refine mul_le_mul_of_nonneg_left ?_ hh
        rw [inv_eq_one_div, div_le_div_iff₀ hden hpos]
        linarith
    _ = 2 := by field_simp

private theorem cells_lintegral_smul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (s : ℝ) {A : ℝ}
    (hf : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal A) :
    ∫⁻ ω, ‖s • f ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (s ^ 2 * A) := by
  simp_rw [enorm_smul, mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top), ENNReal.ofReal_mul (sq_nonneg _),
    show ‖s‖ₑ ^ 2 = ENNReal.ofReal (s ^ 2) by
      rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]]
  exact mul_le_mul' le_rfl hf

/-- **Two frozen-position products of the backward scheme.** -/
theorem IsCompNoise.exists_coupleBack_sub_vec (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), IsCompNoise P W Q →
      ∀ u : ℝ≥0, ∀ γ : ℝ, 0 < γ → ∀ g : ℝ≥0 → ℝ, (∀ r, 0 ≤ g r ∧ g r ≤ γ) →
      ∀ N : ℕ, 0 < N → (u : ℝ) ≤ N → ∑ j ∈ range N, g (j * u / N) * ((u : ℝ) / N) ≤ Λ →
      ∀ (x x' v : EuclideanSpace ℝ (Fin d)) (R : ℝ), Real.exp u * ‖x - x'‖ ≤ R →
      MemLp (fun ω => coupleNVec (revNoise W u) (fun _ a' => Real.sqrt (g (u - a')))
          (fun k : ℕ => (k : ℝ≥0) * u / N) x v N ω -
        coupleNVec (revNoise W u) (fun _ a' => Real.sqrt (g (u - a')))
          (fun k : ℕ => (k : ℝ≥0) * u / N) x' v N ω) 2 P ∧
      ∫ ω, ‖coupleNVec (revNoise W u) (fun _ a' => Real.sqrt (g (u - a')))
          (fun k : ℕ => (k : ℝ≥0) * u / N) x v N ω -
        coupleNVec (revNoise W u) (fun _ a' => Real.sqrt (g (u - a')))
          (fun k : ℕ => (k : ℝ≥0) * u / N) x' v N ω‖ ^ 2 ∂P ≤ C * γ * R ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨c2, hc2, J2⟩ := exists_coupleJet_fderiv (d := d) (Q := Q) hQ
  obtain ⟨c3, hc3, J3⟩ := exists_coupleJet_sub hd hQ
  have hK : 0 ≤ c2 + c3 := by positivity
  obtain ⟨C0, hC0, hG⟩ := exists_coupleNVec_sub_moment (d := d) hK Λ
  refine ⟨C0 * 2, by positivity,
    fun {Ω} _ P _ W hW u γ hγ g hg N hN hu1 hΛ x x' v R hR => ?_⟩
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
  set δ : ℕ → ℝ := fun k => g (u - τ (k + 1)) * hh with hδdef
  set ρ : ℕ → ℝ := fun k => Real.exp ((u - τ k : ℝ≥0) : ℝ) with hρdef
  set ε : ℕ → ℝ := fun k => δ k * (ρ k * ‖x - x'‖) ^ 2 with hεdef
  have hg0 (k : ℕ) : 0 ≤ g (u - τ (k + 1)) := (hg _).1
  have hδ0 (k : ℕ) : 0 ≤ δ k := mul_nonneg (hg0 k) hh0
  have hε0 (k : ℕ) : 0 ≤ ε k := mul_nonneg (hδ0 k) (sq_nonneg _)
  have hsum : ∑ k ∈ range N, δ k ≤ Λ := by
    rw [← sum_range_reflect (fun j => g (j * u / N) * ((u : ℝ) / N)) N] at hΛ
    refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_)) hΛ
    have hk' := mem_range.1 hk
    simp only [δ]
    congr 2
    exact (couple_back_time hk').1
  have hle (k : ℕ) : u - τ (k + 1) ≤ u - τ k := tsub_le_tsub_left (hτle k) u
  have hK2 : c2 ≤ c2 + c3 := by linarith
  have hK3 : c3 ≤ c2 + c3 := by linarith
  have H1 : ∀ k < N, ∀ y, ∫⁻ ω, ‖Real.sqrt (g (u - τ (k + 1))) •
      fderiv ℝ (fun z => revNoise W u (τ (k + 1)) ω z - revNoise W u (τ k) ω z) y‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal ((c2 + c3) * δ k) := by
    intro k hk y
    simp only [couple_back_incr]
    refine (cells_lintegral_smul _ (J2 P W hW (hle k) y 2 (Or.inl rfl))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hstep k hk, Real.sq_sqrt (hg0 k), show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    simp only [δ]
    nlinarith [mul_nonneg (hg0 k) hh0]
  have H2 : ∀ k < N, ∫⁻ ω, ‖Real.sqrt (g (u - τ (k + 1))) •
      (fderiv ℝ (fun z => revNoise W u (τ (k + 1)) ω z - revNoise W u (τ k) ω z) x -
        fderiv ℝ (fun z => revNoise W u (τ (k + 1)) ω z - revNoise W u (τ k) ω z) x')‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal ((c2 + c3) * ε k) := by
    intro k hk
    simp only [couple_back_incr]
    refine (cells_lintegral_smul _ (J3 P W hW (hle k) x x')).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hstep k hk, Real.sq_sqrt (hg0 k)]
    simp only [ε, δ, ρ, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    have h0 : 0 ≤ g (u - τ (k + 1)) * (hh * (Real.exp (2 * ((u - τ k : ℝ≥0) : ℝ)) *
      ‖x - x'‖ ^ 2)) := mul_nonneg (hg0 k) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hK3 h0]
  have hτ' : ∀ k < N, (0 : ℝ≥0) ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ u :=
    fun k hk => ⟨zero_le, hτle k, hτu (k + 1) hk⟩
  obtain ⟨hm, hint⟩ := hG (hW.isFlowDriver_rev hd hQ u) (fun _ a' => Real.sqrt (g (u - a'))) δ ε
    N τ hτ' (fun k _ => hδ0 k) (fun k _ => hε0 k) hsum x x' v H1 H2
  refine ⟨hm, hint.trans ?_⟩
  -- the weights: `∑ ε ≤ 2 γ R²`
  have hε : ∑ k ∈ range N, ε k ≤ 2 * (γ * R ^ 2) := by
    have h1 : ∀ k ∈ range N, ε k ≤ γ * (Real.exp u * ‖x - x'‖) ^ 2 *
        (hh * Real.exp (-2 * (k * hh))) := by
      intro k hk
      have hk' : k ≤ N := (mem_range.1 hk).le
      simp only [ε, δ, ρ]
      rw [hsR k hk', mul_pow, ← Real.exp_nat_mul]
      have : Real.exp (↑(2 : ℕ) * (↑u - ↑k * hh)) = Real.exp (2 * u) * Real.exp (-2 * (k * hh)) := by
        rw [← Real.exp_add]; push_cast; ring_nf
      rw [this, mul_pow, ← Real.exp_nat_mul]
      simp only [Nat.cast_ofNat]
      have hg' : g (u - τ (k + 1)) ≤ γ := (hg _).2
      have e0 : 0 ≤ hh * (Real.exp (2 * u) * Real.exp (-2 * (k * hh)) * ‖x - x'‖ ^ 2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hg' e0]
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    have := cells_geom_sum hh0 hh1 N
    have hsq : (Real.exp u * ‖x - x'‖) ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (by positivity) hR 2
    calc γ * (Real.exp u * ‖x - x'‖) ^ 2 * ∑ k ∈ range N, hh * Real.exp (-2 * (k * hh))
        ≤ γ * R ^ 2 * 2 := by gcongr
      _ = _ := by ring
  have hv : 0 ≤ ‖v‖ ^ 2 := by positivity
  calc C0 * (∑ k ∈ range N, ε k) * ‖v‖ ^ 2 ≤ C0 * (2 * (γ * R ^ 2)) * ‖v‖ ^ 2 := by gcongr
    _ = _ := by ring

end MatrixChaos
