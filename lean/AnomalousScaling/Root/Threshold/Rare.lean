module

public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Root.Algebra.Calculus
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Constants.Order.Arithmetic

/-!
# Capped rare events

AZ Lemma l.root.threshold (`sections/07-root.tex:169-181`, proof `213-219`). The conditions on
the power `N` are those of Appendix A, (Q4). The lemma is stated for expansions on an arbitrary
probability space with an arbitrary outside σ-algebra, so it applies at every root and, as in
`07:185`, to the expansions of the fields with copies.
-/

public section

open MeasureTheory
open AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Root

/-- The two numerical bounds in the proof of Lemma l.root.threshold (`07:218`). -/
private theorem exists_rare_numerics {κ s₀ Estar β : ℝ} (hκ : 2 / 3 < κ) {N : ℕ}
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hNβ : Estar * κ / Real.log 3 + 20 < β * N)
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
        Real.sqrt (p * γ) ≤ γ ^ β →
        ∀ E t : ℝ, 0 ≤ E → E ≤ Estar →
          ((h : ℝ) ^ (-C) ≤ t → Real.exp (E * h) * (t ^ N)⁻¹ *
              (C * (C * Real.sqrt (p * γ)) ^ N) ≤ γ ^ 10) ∧
          (C⁻¹ ≤ t → Real.exp (E * h) * (t ^ N)⁻¹ *
              (C * (C * (3 : ℝ) ^ (-(s₀ * h))) ^ N) ≤ γ ^ 10) := by
  have hC0 : 0 < C := one_pos.trans_le hC
  have hκ0 : 0 < κ := by linarith only [hκ]
  have h10 : Estar * κ / Real.log 3 + 10 < β * N := by
    linarith only [hNβ]
  obtain ⟨γ₁, hγ₁, hγ₁256, H⟩ :=
    AnomalousScaling.Constants.exists_threshold_rare_power_of_rarePower hκ hC0 h10
  refine ⟨min γ₁ (C ^ (2 * N + 1))⁻¹, lt_min hγ₁ (by positivity),
    (min_le_left _ _).trans hγ₁256, fun γ p hγ hγ₀ h hh hpow E t hE hEs ↦ ?_⟩
  have h256 : γ ≤ 1 / 256 := (hγ₀.trans (min_le_left _ _)).trans hγ₁256
  have hγ1 : γ ≤ 1 := h256.trans (by norm_num)
  have h4 : 4 ≤ h := AnomalousScaling.Range.four_le_block_length hγ h256 hκ hh
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by lia)
  have hEh : Real.exp (E * h) ≤ Real.exp (Estar * h) := by gcongr
  constructor
  · intro ht
    have ht0 : 0 < t := (Real.rpow_pos_of_pos hh0 _).trans_le ht
    have htN : (t ^ N)⁻¹ ≤ (h : ℝ) ^ (C * N) := by
      have := pow_le_pow_left₀ (Real.rpow_nonneg hh0.le _) ht N
      rw [← Real.rpow_mul_natCast hh0.le, neg_mul, Real.rpow_neg hh0.le] at this
      exact inv_le_of_inv_le₀ (Real.rpow_pos_of_pos hh0 _) this
    have hsqrt : Real.sqrt (p * γ) ^ N ≤ γ ^ (β * N) := by
      simpa only [Real.rpow_mul_natCast hγ.le] using
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hpow N
    have hEstar : 0 ≤ Estar := hE.trans hEs
    calc Real.exp (E * h) * (t ^ N)⁻¹ * (C * (C * Real.sqrt (p * γ)) ^ N)
        = C ^ (N + 1) * Real.exp (E * h) * (t ^ N)⁻¹ * Real.sqrt (p * γ) ^ N := by
          rw [mul_pow, pow_succ]; ring
      _ ≤ C ^ (N + 1) * (Real.exp Estar * γ ^ (-Estar * κ / Real.log 3)) *
            (h : ℝ) ^ (C * N) * γ ^ (β * N) := by
          have := hEh.trans (AnomalousScaling.Range.exp_mul_block_length_le hγ hγ1 hh hEstar)
          gcongr
      _ = C ^ (N + 1) * Real.exp Estar * (h : ℝ) ^ (C * N) *
            γ ^ (β * N - Estar * κ / Real.log 3) := by
          rw [sub_eq_neg_add, Real.rpow_add hγ, neg_mul, neg_div]; ring
      _ ≤ γ ^ 10 := H γ hγ (hγ₀.trans (min_le_left _ _)) h hh
  · intro ht
    have ht0 : 0 < t := (inv_pos.2 hC0).trans_le ht
    have htN : (t ^ N)⁻¹ ≤ C ^ N := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.2 ht0.le) (inv_le_of_inv_le₀ hC0 ht) N
    have hexp : Real.exp (E * h) * ((3 : ℝ) ^ (-(s₀ * h))) ^ N ≤ γ ^ 20 := by
      have hγκ : ((3 : ℝ) ^ (-(h : ℝ))) ^ (20 / κ) ≤ γ ^ 20 := by
        refine (Real.rpow_le_rpow (Real.rpow_nonneg zero_le_three _)
          (AnomalousScaling.Range.three_rpow_neg_block_length_le hγ hγ1 hh) (by positivity)).trans_eq ?_
        rw [← Real.rpow_mul hγ.le, mul_div_cancel₀ _ hκ0.ne', Real.rpow_ofNat]
      refine le_trans ?_ hγκ
      rw [← Real.rpow_mul_natCast zero_le_three, ← Real.rpow_mul zero_le_three,
        Real.rpow_def_of_pos three_pos, Real.rpow_def_of_pos three_pos, ← Real.exp_add,
        Real.exp_le_exp]
      have h1 : E + 20 * Real.log 3 / κ ≤ N * s₀ * Real.log 3 := by
        linarith only [hNs, hEs, le_max_right (1 : ℝ) (20 * Real.log 3 / κ)]
      refine le_of_sub_nonneg ((mul_nonneg (sub_nonneg.2 h1) hh0.le).trans_eq ?_)
      ring
    have hsmall : C ^ (2 * N + 1) * γ ^ 10 ≤ 1 := by
      have h1 : γ ^ 10 ≤ (C ^ (2 * N + 1))⁻¹ :=
        (pow_le_of_le_one hγ.le hγ1 (by norm_num)).trans (hγ₀.trans (min_le_right _ _))
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
      exact mul_inv_cancel₀ (by positivity)
    calc Real.exp (E * h) * (t ^ N)⁻¹ * (C * (C * (3 : ℝ) ^ (-(s₀ * h))) ^ N)
        = C ^ (N + 1) * (t ^ N)⁻¹ *
            (Real.exp (E * h) * ((3 : ℝ) ^ (-(s₀ * h))) ^ N) := by
          rw [mul_pow, pow_succ]; ring
      _ ≤ C ^ (N + 1) * C ^ N * γ ^ 20 := by gcongr
      _ = C ^ (2 * N + 1) * γ ^ 10 * γ ^ 10 := by
          rw [← pow_add C, show N + 1 + N = 2 * N + 1 by lia, show 20 = 10 + 10 from rfl,
            pow_add γ, mul_assoc]
      _ ≤ γ ^ 10 := mul_le_of_le_one_left (by positivity) hsmall

/-- The order ceiling in the AZ range implies the quarter-power rare-event bound. -/
theorem sqrt_mul_le_quarter_power_of_range {κ γ p c : ℝ} (hκ : 2 / 3 < κ)
    (hγ : 0 < γ) (hγ256 : γ ≤ 1 / 256) (hp : 0 ≤ p) (hc : c ≤ 1)
    (hpc : p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)))
    {h : ℕ} (hh : (h : ℤ) = blockLength κ γ) :
    Real.sqrt (p * γ) ≤ γ ^ (1 / 4 : ℝ) := by
  have hh4 := Range.four_le_block_length hγ hγ256 hκ hh
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hh0 : 0 < h := by omega
  have hγh : 0 < γ * (h : ℝ) := by positivity
  rw [← hh, Int.cast_natCast, Real.rpow_neg hγh.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    le_div_iff₀ (Real.sqrt_pos.2 hγh)] at hpc
  have hrange := pow_le_one₀ (n := 2) (mul_nonneg hp (Real.sqrt_nonneg _)) (hpc.trans hc)
  rw [mul_pow, Real.sq_sqrt hγh.le, ← mul_assoc] at hrange
  have hmul := Range.mul_gamma_le_range (p := p) hγ.le hh0 zero_le_one le_rfl
    (by simpa only [one_pow] using hrange)
  exact (Range.root_range_bounds hγ.le hh0 hmul).1.trans
    (mul_le_of_le_one_right (Real.rpow_nonneg hγ.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hh1 (by norm_num)))

/-- Capped rare-event expansions under a power bound on `√(pγ)`. -/
theorem exists_threshold_rare_of_rarePower {κ s₀ Estar β : ℝ} (hκ : 2 / 3 < κ) {N : ℕ}
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hNβ : Estar * κ / Real.log 3 + 20 < β * N)
    (hNcap : Estar / Real.log 3 + 2 < (N : ℝ) / 4)
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ {Ω Atom ι ι' : Type*} {m : MeasurableSpace Ω} [Countable ι] [Countable ι']
        {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ] {outside : MeasurableSpace Ω},
        outside ≤ m →
      ∀ {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {Y Φ Z : Ω → ℝ≥0∞}
        (EY : Expansion (m := m) ι μ outside countExp error Y)
        (EΦ : Expansion (m := m) ι' μ outside countExp error Φ) {dY dΦ aΦ : ℕ},
        (∀ i, (EY.index i).Admissible dY 0) → (∀ i, (EΦ.index i).Admissible dΦ aΦ) →
      ∀ E t : ℝ, 0 ≤ E → E ≤ Estar → 0 < t → (∀ ω, Z ω ≤ ENNReal.ofReal (Real.exp (E * h))) →
        (∀ (B : Set Ω) (ω : Ω),
          ({ω | ENNReal.ofReal t < Y ω} ∩ B).indicator (fun ω ↦ Z ω * Φ ω) ω ≤
            ENNReal.ofReal (Real.exp (E * h) * (t ^ N)⁻¹) * (Φ ω * Y ω ^ N)) ∧
        ∃ E' : Expansion (m := m) (ι' × Expansion.PowerIndex ι (N - 1)) μ outside countExp error
            (fun ω ↦ ENNReal.ofReal (Real.exp (E * h) * (t ^ N)⁻¹) * (Φ ω * Y ω ^ N)),
          (∀ i, (E'.index i).Admissible (N * dY + dΦ) aΦ) ∧
          ∀ (CX : ℝ) (radiusProfile : ℕ → ℝ≥0∞) (q : ℝ≥0∞), 1 ≤ q → q ≠ ⊤ →
            EΦ.norm CX radiusProfile (2 * q) ≤ ENNReal.ofReal C →
            (EY.norm CX radiusProfile (2 * N * q) ≤ ENNReal.ofReal (C * Real.sqrt (p * γ)) ∧
                (h : ℝ) ^ (-C) ≤ t ∨
              EY.norm CX radiusProfile (2 * N * q) ≤
                  ENNReal.ofReal (C * (3 : ℝ) ^ (-(s₀ * h))) ∧ C⁻¹ ≤ t) →
            E'.norm CX radiusProfile q ≤ ENNReal.ofReal (γ ^ 10) := by
  obtain ⟨γ₀, hγ₀, hγ₀256, H⟩ := exists_rare_numerics hκ hNs hNβ hC
  refine ⟨γ₀, hγ₀, hγ₀256, ?_⟩
  intro γ p hγ hγγ₀ _hp hpow h hh Ω Atom ι ι' m _ _ μ _ outside hout countExp error Y Φ Z EY EΦ dY dΦ aΦ
    hY hΦ E t hE hEs ht hZ
  have hN : N - 1 + 1 = N := by
    have hEstar : 0 ≤ Estar / Real.log 3 :=
      div_nonneg (hE.trans hEs) (Real.log_nonneg (by norm_num))
    have : (0 : ℝ) < N := by linarith only [hNcap, hEstar]
    have : 0 < N := by exact_mod_cast this
    lia
  set a := Real.exp (E * h) * (t ^ N)⁻¹ with ha
  refine ⟨fun B ↦ Set.indicator_le' (g := fun ω ↦ ENNReal.ofReal a * (Φ ω * Y ω ^ N))
    (fun ω hω ↦ ?_) (fun _ _ ↦ zero_le), ?_⟩
  · have haZ : ENNReal.ofReal (Real.exp (E * h)) = ENNReal.ofReal a * ENNReal.ofReal t ^ N := by
      rw [← ENNReal.ofReal_pow ht.le, ← ENNReal.ofReal_mul (by positivity), ha,
        inv_mul_cancel_right₀ (pow_ne_zero _ ht.ne')]
    calc Z ω * Φ ω ≤ ENNReal.ofReal a * ENNReal.ofReal t ^ N * Φ ω := by
          rw [← haZ]; exact mul_le_mul' (hZ ω) le_rfl
      _ ≤ ENNReal.ofReal a * Y ω ^ N * Φ ω := by
          gcongr
          exact hω.1.le
      _ = ENNReal.ofReal a * (Φ ω * Y ω ^ N) := by ring
  · let P := EΦ.mul (EY.power (N - 1)) le_rfl le_rfl
    let E₀ := P.mulOutside (Z := fun _ ↦ ENNReal.ofReal a) measurable_const
    refine ⟨⟨E₀.coeff, E₀.measurable_coeff, E₀.index, by simpa only [hN] using E₀.dominates⟩,
      fun i ↦ ?_, fun CX radiusProfile q hq hqt hnΦ hcase ↦ ?_⟩
    · obtain ⟨hd, hr, h0⟩ := EY.admissible_power hY (N - 1) i.2
      have hdY := hd.trans_eq (congrArg (· * dY) hN)
      rw [mul_zero] at hr
      obtain ⟨hd', hr', h0'⟩ := hΦ i.1
      exact PureIndex.admissible_append (by lia) (by lia) h0' h0
    · have hnorm : E₀.norm CX radiusProfile q ≤
          ENNReal.ofReal a * (EΦ.norm CX radiusProfile (2 * q) *
            EY.norm CX radiusProfile (2 * N * q) ^ N) := by
        refine (P.norm_mulOutside_const_le hout _ CX radiusProfile q).trans
          (mul_le_mul' le_rfl ?_)
        refine (EΦ.norm_mul_le (EY.power (N - 1)) le_rfl le_rfl hout CX radiusProfile hq
          hqt).trans (mul_le_mul' le_rfl ?_)
        refine (EY.norm_power_le hout CX radiusProfile (q := 2 * q)
          (hq.trans (le_mul_of_one_le_left' one_le_two))
          (ENNReal.mul_ne_top (by norm_num) hqt) (N - 1)).trans_eq ?_
        rw [show ((N - 1 : ℕ) : ℝ≥0∞) + 1 = N by exact_mod_cast hN, hN, ← mul_assoc,
          mul_comm (N : ℝ≥0∞)]
      have hfin : ∀ b : ℝ, 0 ≤ b → EY.norm CX radiusProfile (2 * N * q) ≤ ENNReal.ofReal b →
          a * (C * b ^ N) ≤ γ ^ 10 → E₀.norm CX radiusProfile q ≤ ENNReal.ofReal (γ ^ 10) := by
        intro b hb hnY hnum
        refine hnorm.trans ((mul_le_mul' le_rfl
          (mul_le_mul' hnΦ (pow_le_pow_left' hnY N))).trans ?_)
        rw [← ENNReal.ofReal_pow hb, ← ENNReal.ofReal_mul (zero_le_one.trans hC),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hnum
      have hnum := H γ p hγ hγγ₀ h hh hpow E t hE hEs
      have hC0 : 0 ≤ C := zero_le_one.trans hC
      rcases hcase with ⟨hnY, htb⟩ | ⟨hnY, htb⟩
      · exact hfin _ (by positivity) hnY (hnum.1 htb)
      · exact hfin _ (by positivity) hnY (hnum.2 htb)

/-- **Lemma l.root.threshold** (capped rare events, `07:169-181`). `N` satisfies the conditions
(Q4) of Appendix A and `γ₀` depends also on `C = C_∘`. In the range, let `Y` and `Φ` have
expansions with base radii, `Y` of rate zero and degree at most `dY`, `Φ` of rate at most `aΦ`
and degree at most `dΦ`, and let `Z ≤ e^{Eh}` with `0 ≤ E ≤ E_*`, `t > 0`. Then
`Z Φ 1{Y > t} 1_B ≤ e^{Eh} t^{-N} Φ Y^N` for every set `B`, and the right side has one expansion,
of degree at most `N dY + dΦ` and rate at most `aΦ` (hence admissible when `N dY + dΦ ≤ D` and
`aΦ ≤ a_*`), whose norm is at most `γ^{10}` at every order `q` with `𝔫_{2q}(Φ) ≤ C` and either
(i) `𝔫_{2Nq}(Y) ≤ C √(pγ)`, `t ≥ h^{-C}`, or (ii) `𝔫_{2Nq}(Y) ≤ C 3^{-s₀h}`, `t ≥ C⁻¹`. -/
theorem exists_threshold_rare {κ s₀ Estar : ℝ} (hκ : 2 / 3 < κ) {N : ℕ}
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4)
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ c γ p : ℝ, c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ {Ω Atom ι ι' : Type*} {m : MeasurableSpace Ω} [Countable ι] [Countable ι']
        {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ] {outside : MeasurableSpace Ω},
        outside ≤ m →
      ∀ {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {Y Φ Z : Ω → ℝ≥0∞}
        (EY : Expansion (m := m) ι μ outside countExp error Y)
        (EΦ : Expansion (m := m) ι' μ outside countExp error Φ) {dY dΦ aΦ : ℕ},
        (∀ i, (EY.index i).Admissible dY 0) → (∀ i, (EΦ.index i).Admissible dΦ aΦ) →
      ∀ E t : ℝ, 0 ≤ E → E ≤ Estar → 0 < t → (∀ ω, Z ω ≤ ENNReal.ofReal (Real.exp (E * h))) →
        (∀ (B : Set Ω) (ω : Ω),
          ({ω | ENNReal.ofReal t < Y ω} ∩ B).indicator (fun ω ↦ Z ω * Φ ω) ω ≤
            ENNReal.ofReal (Real.exp (E * h) * (t ^ N)⁻¹) * (Φ ω * Y ω ^ N)) ∧
        ∃ E' : Expansion (m := m) (ι' × Expansion.PowerIndex ι (N - 1)) μ outside countExp error
            (fun ω ↦ ENNReal.ofReal (Real.exp (E * h) * (t ^ N)⁻¹) * (Φ ω * Y ω ^ N)),
          (∀ i, (E'.index i).Admissible (N * dY + dΦ) aΦ) ∧
          ∀ (CX : ℝ) (radiusProfile : ℕ → ℝ≥0∞) (q : ℝ≥0∞), 1 ≤ q → q ≠ ⊤ →
            EΦ.norm CX radiusProfile (2 * q) ≤ ENNReal.ofReal C →
            (EY.norm CX radiusProfile (2 * N * q) ≤ ENNReal.ofReal (C * Real.sqrt (p * γ)) ∧
                (h : ℝ) ^ (-C) ≤ t ∨
              EY.norm CX radiusProfile (2 * N * q) ≤
                  ENNReal.ofReal (C * (3 : ℝ) ^ (-(s₀ * h))) ∧ C⁻¹ ≤ t) →
            E'.norm CX radiusProfile q ≤ ENNReal.ofReal (γ ^ 10) := by
  obtain ⟨γ₀, hγ₀, hγ₀256, H⟩ := exists_threshold_rare_of_rarePower hκ hNs
    (β := 1 / 4) (by simpa only [one_div_mul_eq_div] using (le_max_left _ _).trans_lt hN4)
    ((le_max_right _ _).trans_lt hN4) hC
  refine ⟨γ₀, hγ₀, hγ₀256, ?_⟩
  intro c γ p hc hr h hh Ω Atom ι ι' m _ _ μ _ outside hout countExp error Y Φ Z EY EΦ dY dΦ aΦ
  have hp : 2 ≤ p := hr.2.2.1
  exact H γ p hr.1 hr.2.1 (one_le_two.trans hp)
    (sqrt_mul_le_quarter_power_of_range hκ hr.1 (hr.2.1.trans hγ₀256)
      (zero_le_one.trans (one_le_two.trans hp)) hc hr.2.2.2 hh) h hh
    (Z := Z) hout EY EΦ (dY := dY) (dΦ := dΦ) (aΦ := aΦ)

end AnomalousScaling.Root
