module

public import ScalarMultifractal.Stationary.State.Average

/-! # Attainable laws are stationary (Section 10b.1, Step 3)

Source: `sections/10b-heights.tex:12` and `30-34`. Let the digits be sampled by laws `R_n` whose words of
length `n` cost a relative entropy `o(n)`. A weak limit `Q` of the averaged laws of the states is
stationary for the chain, and `∫ H₃(w) dQ` is the limit of the mean informations `I_n(R_n)` and of the
entropies `h_n(R_n)`. -/

public section

open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ScalarMultifractal.Stationary

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A] {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]

/-- A law `Q` on the states is attainable from `x = (P, g)` if it is a weak limit, along a subsequence, of
the averaged laws of the states along addresses sampled by laws `R_n ≪ P_n`, and
`D_KL(R_n ‖ P_n) / n → 0` along the subsequence. The laws `R_n` are laws of
full addresses, but the conditions concern only their words of length `n`. -/
@[expose] def IsAttainable (θ : A → G → G) (x : State A G) (Q : ProbabilityMeasure (State A G)) : Prop :=
  ∃ (R : ℕ → AddressLaw A) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ n, wordLaw (R n) n ≪ wordLaw x.1 n) ∧
    Tendsto (fun k ↦ klDiv (wordLaw (R (φ k)) (φ k)) (wordLaw x.1 (φ k)) / (φ k : ℝ≥0∞)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ avgLaw θ x (R (φ k)) (φ k)) atTop (𝓝 Q)

section Sequence

variable {P : AddressLaw A} {R : ℕ → AddressLaw A} {φ : ℕ → ℕ}

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Nonempty A] in
private theorem eventually_ac
    (hKL : Tendsto (fun k ↦ klDiv (wordLaw (R k) (φ k)) (wordLaw P (φ k)) / (φ k : ℝ≥0∞)) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, wordLaw (R k) (φ k) ≪ wordLaw P (φ k) := by
  filter_upwards [hKL.eventually_lt_const ENNReal.zero_lt_top] with k hk
  by_contra h
  rw [klDiv_of_not_ac h, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)] at hk
  exact lt_irrefl _ hk

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Nonempty A] in
private theorem tendsto_toReal_kl
    (hKL : Tendsto (fun k ↦ klDiv (wordLaw (R k) (φ k)) (wordLaw P (φ k)) / (φ k : ℝ≥0∞)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (φ k : ℝ)⁻¹ * (klDiv (wordLaw (R k) (φ k)) (wordLaw P (φ k))).toReal) atTop (𝓝 0) := by
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hKL).congr fun k ↦ ?_
  rw [Function.comp_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, div_eq_inv_mul]

/-- The conditional digit laws of `R_n` and of `P` are close on average. -/
theorem tendsto_mean_digitDist (hφ : Tendsto φ atTop atTop)
    (hKL : Tendsto (fun k ↦ klDiv (wordLaw (R k) (φ k)) (wordLaw P (φ k)) / (φ k : ℝ≥0∞)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (φ k : ℝ)⁻¹ * ∑ j ∈ Finset.range (φ k),
      ∫ α, digitDist (condLaw (R k) α j) (condLaw P α j) ∂(R k : Measure (ℕ → A))) atTop (𝓝 0) := by
  have h0 (k : ℕ) : 0 ≤ (φ k : ℝ)⁻¹ * ∑ j ∈ Finset.range (φ k),
      ∫ α, digitDist (condLaw (R k) α j) (condLaw P α j) ∂(R k : Measure (ℕ → A)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ integral_nonneg fun α ↦
      Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  refine Metric.tendsto_atTop'.2 fun ε hε ↦ eventually_atTop.1 ?_ |>.imp fun N h n hn ↦ h n hn.le
  have hlim := (tendsto_toReal_kl hKL).const_mul (ε / 2)⁻¹
  rw [mul_zero] at hlim
  filter_upwards [eventually_ac hKL, hφ.eventually_ne_atTop 0, hlim.eventually_lt_const (half_pos hε)]
    with k hac hk hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 k)]
  refine (mul_le_mul_of_nonneg_left (sum_integral_digitDist_le hac (half_pos hε))
    (by positivity : (0 : ℝ) ≤ (φ k : ℝ)⁻¹)).trans_lt ?_
  rw [mul_add, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hk), mul_left_comm]
  linarith

variable {θ : A → G → G} {g : G} {Q : ProbabilityMeasure (State A G)}

/-- **Stationarity.** A weak limit of the averaged laws is stationary, if the relative entropy per digit
tends to zero. -/
theorem invariant_of_tendsto_avgLaw [TopologicalSpace.PseudoMetrizableSpace G] (hθ : ∀ i, Continuous (θ i))
    (hφ : Tendsto φ atTop atTop)
    (hKL : Tendsto (fun k ↦ klDiv (wordLaw (R k) (φ k)) (wordLaw P (φ k)) / (φ k : ℝ≥0∞)) atTop (𝓝 0))
    (hQ : Tendsto (fun k ↦ avgLaw θ (P, g) (R k) (φ k)) atTop (𝓝 Q)) :
    (chainKernel θ hθ).Invariant (Q : Measure (State A G)) := by
  refine invariant_of_integral_eq hθ fun f ↦ ?_
  let Kf : State A G →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (chainMean θ f)
    (continuous_chainMean hθ f) ‖f‖ (abs_chainMean_le f.norm_coe_le_norm)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQ
  refine sub_eq_zero.1 (tendsto_nhds_unique ((h Kf).sub (h f)) ?_)
  have hr := ((tendsto_mean_digitDist hφ hKL).add
    ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hφ)).const_mul 2)).const_mul ‖f‖
  rw [mul_zero, add_zero, mul_zero] at hr
  refine squeeze_zero_norm' ((hφ.eventually_ne_atTop 0).mono fun k hk ↦ ?_) hr
  exact abs_integral_chainMean_sub_le hθ (P, g) (R k) hk f

/-- **The entropy**, first part: `h_n(R_n) → ∫ H₃(w) dQ`. -/
theorem tendsto_meanInformation_self (hφ : Tendsto φ atTop atTop)
    (hKL : Tendsto (fun k ↦ klDiv (wordLaw (R k) (φ k)) (wordLaw P (φ k)) / (φ k : ℝ≥0∞)) atTop (𝓝 0))
    (hQ : Tendsto (fun k ↦ avgLaw θ (P, g) (R k) (φ k)) atTop (𝓝 Q)) :
    Tendsto (fun k ↦ meanInformation (R k) (R k) (φ k)) atTop
      (𝓝 (∫ y, digitEntropy y.1 ∂(Q : Measure (State A G)))) := by
  let H : State A G →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact ⟨_, continuous_digitEntropy⟩).compContinuous
    ⟨Prod.fst, continuous_fst⟩
  have h : Tendsto (fun k ↦ ∫ y, digitEntropy y.1 ∂(avgLaw θ (P, g) (R k) (φ k) : Measure (State A G))) atTop
      (𝓝 (∫ y, digitEntropy y.1 ∂(Q : Measure (State A G)))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQ H
  refine (tendsto_iff_of_dist ?_).1 h
  refine Metric.tendsto_atTop'.2 fun ε hε ↦ eventually_atTop.1 ?_ |>.imp fun N h n hn ↦ h n hn.le
  obtain ⟨C, hC, hle⟩ := exists_abs_digitEntropy_sub_le (A := A) (half_pos hε)
  have hlim := (tendsto_mean_digitDist hφ hKL).const_mul C
  rw [mul_zero] at hlim
  filter_upwards [hφ.eventually_ne_atTop 0, hlim.eventually_lt_const (half_pos hε)] with k hk hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq, meanInformation_self,
    integral_digitEntropy_avgLaw θ (P, g) (R k) hk, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (φ k : ℝ)⁻¹)]
  have hstep (j : ℕ) : |∫ α, digitEntropy (condLaw (R k) α j) ∂(R k : Measure (ℕ → A)) -
      ∫ α, digitEntropy (condLaw P α j) ∂(R k : Measure (ℕ → A))| ≤
        ε / 2 + C * ∫ α, digitDist (condLaw (R k) α j) (condLaw P α j) ∂(R k : Measure (ℕ → A)) := by
    have hd := integrable_of_dependsOn (R k) (dependsOn_condLaw₂ P (R k) j digitDist)
    rw [← integral_sub (integrable_of_dependsOn (R k) (dependsOn_condLaw₂ P (R k) j fun r _ ↦ digitEntropy r))
      (integrable_of_dependsOn (R k) (dependsOn_condLaw₂ P (R k) j fun _ w ↦ digitEntropy w)),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((integrable_const (ε / 2)).add (hd.const_mul C))
      (.of_forall fun α ↦ hle _ _)).trans_eq ?_
    rw [integral_add' (integrable_const _) (hd.const_mul C), integral_const_mul]
    simp
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ ↦ hstep j)) (by positivity)).trans_lt ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hk), mul_left_comm]
  linarith

/-- **The entropy**, second part: `I_n(R_n) → ∫ H₃(w) dQ`. -/
theorem tendsto_meanInformation (hφ : Tendsto φ atTop atTop)
    (hKL : Tendsto (fun k ↦ klDiv (wordLaw (R k) (φ k)) (wordLaw P (φ k)) / (φ k : ℝ≥0∞)) atTop (𝓝 0))
    (hQ : Tendsto (fun k ↦ avgLaw θ (P, g) (R k) (φ k)) atTop (𝓝 Q)) :
    Tendsto (fun k ↦ meanInformation P (R k) (φ k)) atTop
      (𝓝 (∫ y, digitEntropy y.1 ∂(Q : Measure (State A G)))) := by
  have h := (tendsto_meanInformation_self hφ hKL hQ).add ((tendsto_toReal_kl hKL).const_mul (Real.log 3)⁻¹)
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ac hKL, hφ.eventually_ne_atTop 0] with k hac hk
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hk' : (φ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [toReal_klDiv_wordLaw hac]
  field_simp
  ring

end Sequence

/-- Every attainable law is stationary. -/
theorem IsAttainable.invariant [TopologicalSpace.PseudoMetrizableSpace G] {θ : A → G → G}
    (hθ : ∀ i, Continuous (θ i)) {x : State A G} {Q : ProbabilityMeasure (State A G)}
    (h : IsAttainable θ x Q) : (chainKernel θ hθ).Invariant (Q : Measure (State A G)) := by
  obtain ⟨R, φ, hφ, -, hKL, hQ⟩ := h
  exact invariant_of_tendsto_avgLaw hθ hφ.tendsto_atTop hKL hQ

end ScalarMultifractal.Stationary
