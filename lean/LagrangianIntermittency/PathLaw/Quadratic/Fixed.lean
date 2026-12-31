module

public import LagrangianIntermittency.Laws.QuadVar.Bound
public import LagrangianIntermittency.PathLaw.Quadratic.Limit

/-!
# Convergence of the compensator at a fixed time (Theorem 3.18, Step 3)

Abstract form. On probability spaces `μ_N`, let `X_N` have compensator `A_N` in the sense of the
partition-sum estimate, with `(X_N)` close at the partition points to `v_N · φ_N`, where
`(v_N, φ_N)` converges in law to `(v, √2 W)`, and with `A_N` uniformly equicontinuous in
probability. Under uniform moment bounds, `A_N(sτ_N) − 2s|v_N|² → 0` in probability.

The paper extracts a subsequence along which `(M̃, Ã)` converges and identifies the limit of `Ã` by
the quadratic variation of the limit of `M̃`. Here the partition sums are compared before the limit:
their error is small uniformly in `N`, so no subsequence is needed.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Finset
open SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace LagrangianIntermittency.PathLaw

open Laws.QuadVar

variable {d : ℕ} {t₀ : ℝ}

private theorem llpath2_measurable_modulus {Ω : Type*} [MeasurableSpace Ω] {f : ℝ≥0 → Ω → ℝ}
    (hf : ∀ t, Measurable (f t)) (s : ℝ≥0) (k : ℕ) :
    Measurable fun p ↦ llqv_modulus (fun t ↦ f t p) s k :=
  Finset.measurable_range_sup''
    (f := fun i p ↦ |f (llqv_pt s k (i + 1)) p - f (llqv_pt s k i) p|)
    fun _ _ ↦ continuous_abs.measurable.comp ((hf _).sub (hf _))

/-- `|v · y| ≤ d ‖v‖ ‖y‖` in the sup norm of `Vec d`. -/
private theorem llpath2_abs_vecDot_le (v y : Vec d) : |vecDot v y| ≤ d * (‖v‖ * ‖y‖) := by
  unfold vecDot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖v‖ * ‖y‖)
    fun i _ ↦ ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  rw [abs_mul]
  exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm y i) (abs_nonneg _) (norm_nonneg _)

/-- Two partition sums whose increments are close. -/
private theorem llpath2_abs_sum_sq_sub_le (k : ℕ) (x y : ℕ → ℝ) {δ R : ℝ} (hδ : 0 ≤ δ)
    (hxy : ∀ i ≤ k + 1, |x i - y i| ≤ δ) (hy : ∀ i ≤ k + 1, |y i| ≤ R) :
    |∑ i ∈ range (k + 1), (x (i + 1) - x i) ^ 2 -
        ∑ i ∈ range (k + 1), (y (i + 1) - y i) ^ 2| ≤
      (k + 1) * (2 * δ * (2 * δ + 4 * R)) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
    (2 * δ * (2 * δ + 4 * R)) fun i hi ↦ ?_).trans_eq
      (by rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ]))
  have hi := mem_range.1 hi
  have h1 := abs_le.1 (hxy (i + 1) (by omega))
  have h2 := abs_le.1 (hxy i (by omega))
  have h3 := abs_le.1 (hy (i + 1) (by omega))
  have h4 := abs_le.1 (hy i (by omega))
  have hR : 0 ≤ R := (abs_nonneg _).trans (hy 0 (by omega))
  rw [sq_sub_sq, abs_mul, mul_comm (2 * δ)]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
  · rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  · rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The compensator at a fixed time** `s ∈ [0, t₀]`: see the module docstring. The partition sums
are over the physical times `[0, sτ_N]`, and `ψ(z) = v · φ`. -/
theorem llpath2_fixed_time {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    [∀ N, IsProbabilityMeasure (μ N)] (ht₀ : 0 ≤ t₀)
    (Z : ℕ → Ω → Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d)) (hZ : ∀ N, Measurable (Z N))
    (ν : Measure (Vec d)) [IsProbabilityMeasure ν]
    {W : ContinuousPath (Vec d) → C(Set.Icc (0 : ℝ) t₀, Vec d)} (hW : Measurable W)
    (hWv : ∀ w (a : Set.Icc (0 : ℝ) t₀), W w a = w (a : ℝ).toNNReal)
    (hlaw : ∀ f : (Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d)) →ᵇ ℝ≥0,
      Tendsto (fun N ↦ ∫⁻ p, f (Z N p) ∂μ N) atTop (𝓝 (∫⁻ z, f z
        ∂ν.prod ((Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure.map W))))
    (X A : ℕ → ℝ≥0 → Ω → ℝ) (hXm : ∀ N t, Measurable (X N t))
    (hAm : ∀ N t, Measurable (A N t))
    (hA : ∀ N, ∀ᵐ p ∂μ N, Monotone (fun t ↦ A N t p) ∧ A N 0 p = 0)
    (τ : ℕ → ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) t₀)
    (herr : ∀ N (k : ℕ) (ε : ℝ), 0 < ε →
      μ N {p | ε < |llqv_err (X N) (A N) (s * τ N).toNNReal k p|} ≤
        ENNReal.ofReal (4 / ε ^ 2) *
          ∫⁻ p, ENNReal.ofReal (llqv_g (X N) (A N) (s * τ N).toNNReal k p) ∂μ N)
    {C : ℝ} (hC : 0 ≤ C)
    (hmom : ∀ᶠ N in atTop,
      ∫⁻ p, ENNReal.ofReal (A N (s * τ N).toNNReal p ^ 4) ∂μ N ≤ ENNReal.ofReal C ∧
        ∃ B : Ω → ℝ, Measurable B ∧ ∫⁻ p, ENNReal.ofReal (B p ^ 8) ∂μ N ≤ ENNReal.ofReal C ∧
          ∀ᵐ p ∂μ N, ∀ t ≤ (s * τ N).toNNReal, |X N t p| ≤ B p)
    (hmodA : ∀ δ : ℝ, 0 < δ → ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      μ N {p | δ < llqv_modulus (fun t ↦ A N t p) (s * τ N).toNNReal k} ≤ η)
    (haff : ∀ δ : ℝ, 0 < δ → ∀ k : ℕ, Tendsto (fun N ↦ μ N {p | ∃ i ∈ range (k + 2),
      δ < |X N (llqv_pt (s * τ N).toNNReal k i) p -
        llpath2_proj ht₀ (Z N p) (llqv_pt s.toNNReal k i)|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ N in atTop, μ N {p | 3 * ε < |A N (s * τ N).toNNReal p -
      2 * s * vecNormSq (Z N p).1|} ≤ η := by
  set ρ := ν.prod ((Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure.map W) with hρ
  have : IsProbabilityMeasure (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure :=
    (Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).2
  have : IsProbabilityMeasure
      ((Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  set T : ℕ → ℝ≥0 := fun N ↦ (s * τ N).toNNReal with hT
  have hsL : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
  have hη4 : 0 < η / 4 := ENNReal.div_pos hη.ne' (by norm_num)
  have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' (by norm_num)
  -- the modulus of `X` is small in probability
  have hmodX : ∀ δ : ℝ, 0 < δ → ∀ η' : ℝ≥0∞, 0 < η' → ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      μ N {p | δ < llqv_modulus (fun t ↦ X N t p) (T N) k} ≤ η' := by
    intro δ hδ η' hη'
    have hη'2 : 0 < η' / 2 := ENNReal.div_pos hη'.ne' (by norm_num)
    filter_upwards [llpath2_eventually_measure_le hZ hlaw
      (fun k ↦ llpath2_isClosed_modulus ht₀ s.toNNReal k (δ / 2))
      (llpath2_tendsto_modulus ht₀ s.toNNReal (half_pos hδ) ρ) hη'2] with k hk
    filter_upwards [hk, (haff (δ / 4) (by positivity) k).eventually (ge_mem_nhds hη'2)]
      with N h1 h2
    refine (measure_mono fun p hp ↦ ?_).trans ((measure_union_le _ _).trans
      ((add_le_add h2 h1).trans_eq (ENNReal.add_halves _)))
    by_contra h
    rw [Set.mem_union, not_or] at h
    obtain ⟨h3, h4⟩ := h
    have h3' : ∀ i < k + 2, |X N (llqv_pt (T N) k i) p -
        llpath2_proj ht₀ (Z N p) (llqv_pt s.toNNReal k i)| ≤ δ / 4 := fun i hi ↦
      not_lt.1 fun hc ↦ h3 ⟨i, mem_range.2 hi, hc⟩
    have h4' : llqv_modulus (llpath2_proj ht₀ (Z N p)) s.toNNReal k < δ / 2 := not_le.1 h4
    refine not_lt.2 (Finset.sup'_le _ _ fun i hi ↦ ?_) (show δ < _ from hp)
    have hi' := mem_range.1 hi
    have e1 := abs_le.1 (h3' (i + 1) (by omega))
    have e2 := abs_le.1 (h3' i (by omega))
    have e3 := abs_le.1 ((llqv_abs_le_modulus (llpath2_proj ht₀ (Z N p)) s.toNNReal
      (Nat.lt_succ_iff.1 hi')).trans h4'.le)
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  -- the error term of the partition sums is small
  have hg : ∀ ζ : ℝ, 0 < ζ → ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      ∫⁻ p, ENNReal.ofReal (llqv_g (X N) (A N) (T N) k p) ∂μ N ≤ ENNReal.ofReal ζ := by
    intro ζ hζ
    set C' : ℝ := 257 * C with hC'
    have hC'0 : 0 ≤ C' := by positivity
    set θ : ℝ := ζ / (8 * (1 + C')) with hθd
    have hθ : 0 < θ := by positivity
    set c : ℝ := 1 + 1 / (4 * θ) with hc
    have hc0 : 0 < c := by positivity
    have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        c * (x ^ 4 + C' * x) + (x ^ 2 + C' * x) / (4 * θ) < ζ / 2 := by
      have h : Continuous fun x : ℝ ↦
          c * (x ^ 4 + C' * x) + (x ^ 2 + C' * x) / (4 * θ) := by fun_prop
      have h0 := h.tendsto 0
      rw [show c * ((0 : ℝ) ^ 4 + C' * 0) + (0 ^ 2 + C' * 0) / (4 * θ) = 0 by ring] at h0
      exact (h0.mono_left nhdsWithin_le_nhds).eventually_lt_const (half_pos hζ)
    obtain ⟨x, hx, hx0⟩ := (hsmall.and self_mem_nhdsWithin).exists
    have hx0 : 0 < x := hx0
    set Λ : ℝ := 1 / x with hΛd
    have hΛ : 0 < Λ := by positivity
    have e1 : 0 < ζ / (8 * c * Λ) := by positivity
    have e2 : 0 < ζ * θ / (2 * Λ) := by positivity
    filter_upwards [hmodX x hx0 _ (ENNReal.ofReal_pos.2 e1),
      hmodA x hx0 _ (ENNReal.ofReal_pos.2 e2)] with k hk1 hk2
    filter_upwards [hk1, hk2, hmom] with N h1 h2 ⟨hA4, B, hBm, hB8, hXB⟩
    set m : Ω → ℝ := fun p ↦ llqv_modulus (fun t ↦ X N t p) (T N) k with hm
    set a : Ω → ℝ := fun p ↦ llqv_modulus (fun t ↦ A N t p) (T N) k with ha
    have hmm : Measurable m := llpath2_measurable_modulus (hXm N) _ _
    have ham : Measurable a := llpath2_measurable_modulus (hAm N) _ _
    have hae : ∀ᵐ p ∂μ N, 0 ≤ a p ∧ a p ≤ A N (T N) p ∧ 0 ≤ m p := by
      filter_upwards [hA N] with p ⟨hmono, h00⟩
      refine ⟨llqv_modulus_nonneg _ _ _, Finset.sup'_le _ _ fun i hi ↦ ?_,
        llqv_modulus_nonneg _ _ _⟩
      have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have h1 : 0 ≤ A N (llqv_pt (T N) k i) p := h00.symm.le.trans (hmono zero_le)
      have h2 := hmono (llqv_pt_mono (T N) k i.le_succ)
      have h3 := hmono (llqv_pt_le (T N) (Nat.succ_le_succ hi'))
      dsimp only at h2 h3 ⊢
      rw [abs_of_nonneg (sub_nonneg.2 h2)]
      linarith
    have hm8 : ∫⁻ p, ENNReal.ofReal (m p ^ 8) ∂μ N ≤ ENNReal.ofReal C' := by
      have hle : ∀ᵐ p ∂μ N, ENNReal.ofReal (m p ^ 8) ≤
          ENNReal.ofReal 256 * ENNReal.ofReal (B p ^ 8) := by
        filter_upwards [hXB] with p hp
        rw [← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := pow_le_pow_left₀ (llqv_modulus_nonneg (fun t ↦ X N t p) (T N) k)
          (llqv_modulus_le hp k) 8
        exact h.trans_eq (by ring)
      refine (lintegral_mono_ae hle).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right hB8 _).trans ?_
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by rw [hC']; linarith)
    have hA4' : ∫⁻ p, ENNReal.ofReal (A N (T N) p ^ 4) ∂μ N ≤ ENNReal.ofReal C' :=
      hA4.trans (ENNReal.ofReal_le_ofReal (by rw [hC']; linarith))
    have h := llpath2_lintegral_error_le (μ N) (hAm N (T N)) hmm ham hae hC'0 hA4' hm8
      (δ := x) hθ hΛ
    refine (show _ ≤ _ from h).trans ?_
    have hCΛ : C' / Λ = C' * x := by rw [hΛd, div_div_eq_mul_div, div_one]
    have t1 : 2 * θ * (1 + C') = ζ / 4 := by
      rw [hθd]; field_simp; ring
    have t2 : ENNReal.ofReal (c * Λ) * μ N {p | x < m p} ≤ ENNReal.ofReal (ζ / 8) := by
      refine (mul_le_mul_right h1 _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    have t3 : ENNReal.ofReal (Λ / (4 * θ)) * μ N {p | x < a p} ≤ ENNReal.ofReal (ζ / 8) := by
      refine (mul_le_mul_right h2 _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
    rw [← hc, hCΛ]
    refine (add_le_add (add_le_add
      (ENNReal.ofReal_le_ofReal (q := 3 * ζ / 4) ?_) t2) t3).trans_eq ?_
    · rw [t1, add_assoc]
      linarith
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
  -- tightness, the Brownian partition sums, and the choice of the parameters
  obtain ⟨n, hn⟩ := (llpath2_eventually_measure_le hZ hlaw
    (S := fun k ↦ {z : Vec d × C(Set.Icc (0 : ℝ) t₀, Vec d) | (k : ℝ) ≤ ‖z‖})
    (fun _ ↦ isClosed_le continuous_const continuous_norm) (llpath2_tendsto_tail ρ) hη4).exists
  have hQ := llpath2_eventually_measure_le hZ hlaw
    (fun k ↦ llpath2_isClosed_qv ht₀ s.toNNReal k ε)
    (llpath2_tendsto_qv ht₀ (s := s.toNNReal) (hsL.le.trans hs.2) hε ν hW hWv) hη4
  have hE : ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      μ N {p | ε < |llqv_err (X N) (A N) (T N) k p|} ≤ η / 4 := by
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη4
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr0
    filter_upwards [hg (r * ε ^ 2 / 4) (by positivity)] with k hk
    filter_upwards [hk] with N hN
    refine (herr N k ε hε).trans ((mul_le_mul_right hN _).trans (le_trans ?_ hr.le))
    rw [← ENNReal.ofReal_mul (by positivity), show 4 / ε ^ 2 * (r * ε ^ 2 / 4) = (r : ℝ) by
      field_simp, ENNReal.ofReal_coe_nnreal]
  obtain ⟨k, hk1, hk2⟩ := (hQ.and hE).exists
  set R : ℝ := d * ((n : ℝ) * n) with hR
  have hR0 : 0 ≤ R := by positivity
  set δ : ℝ := min 1 (ε / ((k + 1) * (2 * (2 + 4 * R)))) with hδd
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδε : (k + 1) * (2 * δ * (2 * δ + 4 * R)) ≤ ε := by
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 : δ * ((k + 1) * (2 * (2 + 4 * R))) ≤ ε :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    refine le_trans ?_ h2
    have h3 : 2 * δ + 4 * R ≤ 2 + 4 * R := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ((k : ℝ) + 1) * (2 * δ) by positivity)
    calc _ = ((k : ℝ) + 1) * (2 * δ) * (2 * δ + 4 * R) := by ring
      _ ≤ ((k : ℝ) + 1) * (2 * δ) * (2 + 4 * R) := h4
      _ = _ := by ring
  filter_upwards [hn, hk1, hk2, (haff δ hδ k).eventually (ge_mem_nhds hη4)] with N h1 h2 h3 h4
  have hsum : η / 4 + (η / 4 + η / 4) + η / 4 = η := by
    have h : η / 4 + η / 4 = η / 2 := by
      rw [ENNReal.div_add_div_same, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]
    rw [h, show η / 4 + η / 2 + η / 4 = η / 2 + (η / 4 + η / 4) by ac_rfl, h, ENNReal.add_halves]
  refine (measure_mono fun p hp ↦ ?_).trans ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add h3 ((measure_union_le _ _).trans
      (add_le_add h1 h4)))) h2).trans_eq hsum))
  by_contra h
  simp only [Set.mem_union, not_or] at h
  obtain ⟨⟨h5, h6, h7⟩, h8⟩ := h
  have h5' : |llqv_err (X N) (A N) (T N) k p| ≤ ε := not_lt.1 h5
  have h6' : ‖Z N p‖ < n := not_le.1 h6
  have h7' : ∀ i ≤ k + 1, |X N (llqv_pt (T N) k i) p -
      llpath2_proj ht₀ (Z N p) (llqv_pt s.toNNReal k i)| ≤ δ := fun i hi ↦
    not_lt.1 fun hc ↦ h7 ⟨i, mem_range.2 (by omega), hc⟩
  have h8' : |llpath2_qvErr ht₀ s.toNNReal k (Z N p)| < ε := not_le.1 h8
  have hy (i : ℕ) : |llpath2_proj ht₀ (Z N p) (llqv_pt s.toNNReal k i)| ≤ R := by
    refine (llpath2_abs_vecDot_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
    exact mul_le_mul ((norm_fst_le _).trans h6'.le)
      (((Z N p).2.norm_coe_le_norm _).trans ((norm_snd_le _).trans h6'.le)) (norm_nonneg _)
      (Nat.cast_nonneg n)
  have hdiff := (llpath2_abs_sum_sq_sub_le k (fun i ↦ X N (llqv_pt (T N) k i) p)
    (fun i ↦ llpath2_proj ht₀ (Z N p) (llqv_pt s.toNNReal k i)) hδ.le h7'
    (fun i _ ↦ hy i)).trans hδε
  have e : A N (T N) p - 2 * s * vecNormSq (Z N p).1 =
      -llqv_err (X N) (A N) (T N) k p +
        (∑ i ∈ range (k + 1), (X N (llqv_pt (T N) k (i + 1)) p - X N (llqv_pt (T N) k i) p) ^ 2 -
          ∑ i ∈ range (k + 1), (llpath2_proj ht₀ (Z N p) (llqv_pt s.toNNReal k (i + 1)) -
            llpath2_proj ht₀ (Z N p) (llqv_pt s.toNNReal k i)) ^ 2) +
        llpath2_qvErr ht₀ s.toNNReal k (Z N p) := by
    unfold llqv_err llpath2_qvErr
    rw [hsL]
    ring
  refine not_lt.2 ?_ (show 3 * ε < _ from hp)
  change |A N (T N) p - 2 * s * vecNormSq (Z N p).1| ≤ 3 * ε
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg]
  linarith

end LagrangianIntermittency.PathLaw
