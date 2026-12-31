module

public import ScalarMultifractal.Stationary.Laws.Words
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The entropy interval (Section 10b.1, Step 4)

Source: `sections/10b-heights.tex:36`. Let `T_n(q) = -(n log 3)⁻¹ log ∑_v P_n(v)^q`. For every law
`R ≪ P_n`, `T_n(q) ≤ q I_n(R) - h_n(R)`, with equality for the tilted law `R ∝ P_n^q`. So if `T_n → T`
near one, the mean entropy `t` of an attainable law satisfies `T(q) ≤ (q - 1) t`, and lies between the
one-sided derivatives of `T` at one. Conversely the inequality at the orders `1` and `1 + 2δ` bounds
`I_n` of the tilted law of the order `1 + δ` by difference quotients of `T_n`, and mixtures of tilted laws
of orders above and below one give every value between the two derivatives. -/

public section

open MeasureTheory Set PiNat Filter Topology InformationTheory
open scoped ENNReal NNReal

namespace ScalarMultifractal.Stationary

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A]

/-- `T_n(q) = -(n log 3)⁻¹ log ∑_v P_n(v)^q`, over the words `v` of length `n`, for `q > 0`. -/
@[expose] noncomputable def wordPressure (P : AddressLaw A) (n : ℕ) (q : ℝ) : ℝ :=
  -(n : ℝ)⁻¹ * Real.logb 3 (∑ v, wordMass P n v ^ q)

theorem wordPressure_one (P : AddressLaw A) (n : ℕ) : wordPressure P n 1 = 0 := by
  simp [wordPressure, sum_wordMass]

theorem sum_wordMass_rpow_pos (P : AddressLaw A) (n : ℕ) (q : ℝ) : 0 < ∑ v, wordMass P n v ^ q := by
  have h : ∃ v, wordMass P n v ≠ 0 := by
    by_contra! h
    have := sum_wordMass P n
    simp [h] at this
  obtain ⟨v, hv⟩ := h
  exact Finset.sum_pos' (fun w _ ↦ Real.rpow_nonneg (wordMass_nonneg _ _ _) _)
    ⟨v, Finset.mem_univ v, Real.rpow_pos_of_pos ((wordMass_nonneg _ _ _).lt_of_ne' hv) _⟩

private theorem mul_sub_eq (P R : AddressLaw A) (n : ℕ) (q : ℝ) :
    q * meanInformation P R n - meanInformation R R n = (n : ℝ)⁻¹ * ((Real.log 3)⁻¹ *
      ∑ v, wordMass R n v * (Real.log (wordMass R n v) - q * Real.log (wordMass P n v))) := by
  simp only [meanInformation_eq_sum, Real.logb, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- **The variational inequality** `T_n(q) ≤ q I_n(R) - h_n(R)`. -/
theorem wordPressure_le {P R : AddressLaw A} {n : ℕ} (hac : wordLaw R n ≪ wordLaw P n) (q : ℝ) :
    wordPressure P n q ≤ q * meanInformation P R n - meanInformation R R n := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set Z := ∑ v, wordMass P n v ^ q with hZ
  have hZ0 : 0 < Z := sum_wordMass_rpow_pos P n q
  have key : -Real.log Z ≤ ∑ v, wordMass R n v * (Real.log (wordMass R n v) - q * Real.log (wordMass P n v)) := by
    have h (v : Fin n → A) : wordMass R n v - wordMass P n v ^ q / Z - wordMass R n v * Real.log Z ≤
        wordMass R n v * (Real.log (wordMass R n v) - q * Real.log (wordMass P n v)) := by
      rcases (wordMass_nonneg R n v).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul, sub_zero, zero_sub, neg_nonpos]
        exact div_nonneg (Real.rpow_nonneg (wordMass_nonneg _ _ _) _) hZ0.le
      · have hP : 0 < wordMass P n v :=
          (wordMass_nonneg P n v).lt_of_ne' fun h' ↦ h0.ne' (wordLaw_ac_iff.1 hac v h')
        have hPq := Real.rpow_pos_of_pos hP q
        have h1 := Real.log_le_sub_one_of_pos (div_pos hPq (mul_pos hZ0 h0))
        rw [Real.log_div hPq.ne' (mul_pos hZ0 h0).ne', Real.log_mul hZ0.ne' h0.ne', Real.log_rpow hP] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 h0.le
        have h4 : wordMass R n v * (wordMass P n v ^ q / (Z * wordMass R n v) - 1) =
            wordMass P n v ^ q / Z - wordMass R n v := by field_simp
        rw [h4] at h2
        linarith
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v _ ↦ h v)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, sum_wordMass,
      ← hZ, div_self hZ0.ne']
    ring
  rw [mul_sub_eq, wordPressure, ← hZ, Real.logb]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key
    (inv_nonneg.2 h3.le)) (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹))
  ring

/-- **The tilted law** `R ∝ P_n^q` attains equality. -/
theorem exists_tilt (P : AddressLaw A) (n : ℕ) {q : ℝ} (hq : 0 < q) : ∃ R : AddressLaw A,
    wordLaw R n ≪ wordLaw P n ∧ q * meanInformation P R n - meanInformation R R n = wordPressure P n q := by
  set Z := ∑ v, wordMass P n v ^ q with hZ
  have hZ0 : 0 < Z := sum_wordMass_rpow_pos P n q
  obtain ⟨R, hR⟩ := exists_wordMass_eq (n := n) (r := fun v ↦ wordMass P n v ^ q / Z)
    (fun v ↦ div_nonneg (Real.rpow_nonneg (wordMass_nonneg _ _ _) _) hZ0.le)
    (by rw [← Finset.sum_div, ← hZ, div_self hZ0.ne'])
  refine ⟨R, wordLaw_ac_iff.2 fun v hv ↦ by rw [hR, hv, Real.zero_rpow hq.ne', zero_div], ?_⟩
  have h (v : Fin n → A) : wordMass R n v * (Real.log (wordMass R n v) - q * Real.log (wordMass P n v)) =
      wordMass R n v * -Real.log Z := by
    rcases (wordMass_nonneg P n v).eq_or_lt with h0 | h0
    · rw [hR, ← h0, Real.zero_rpow hq.ne', zero_div, zero_mul, zero_mul]
    · congr 1
      rw [hR, Real.log_div (Real.rpow_pos_of_pos h0 q).ne' hZ0.ne', Real.log_rpow h0]
      ring
  rw [mul_sub_eq, Finset.sum_congr rfl fun v _ ↦ h v, ← Finset.sum_mul, sum_wordMass, wordPressure, ← hZ,
    Real.logb]
  ring

/-! ### The two sides of one -/

private theorem tendsto_one_add (s : ℝ) : Tendsto (fun δ : ℝ ↦ 1 + s * δ) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous fun δ : ℝ ↦ 1 + s * δ := by fun_prop
  simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Difference quotients at one, from the side `s = ±1`. -/
private theorem tendsto_quotient {T : ℝ → ℝ} (hT1 : T 1 = 0) {m s : ℝ} (hs : s ≠ 0) {S : Set ℝ}
    (hS : ∀ δ > 0, 1 + s * δ ∈ S) (h1 : (1 : ℝ) ∉ S) (h : HasDerivWithinAt T m S 1) :
    Tendsto (fun δ ↦ T (1 + s * δ) / δ) (𝓝[>] 0) (𝓝 (s * m)) := by
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' h1).1 h
  have h3 : Tendsto (fun δ ↦ 1 + s * δ) (𝓝[>] (0 : ℝ)) (𝓝[S] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_add s, eventually_mem_nhdsWithin.mono hS⟩
  refine ((h2.comp h3).const_mul s).congr' (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ ?_)
  rw [Function.comp_apply, slope_def_field, hT1]
  field_simp
  ring

/-- On each side of one, tilted laws of orders close to one have a small relative entropy per digit and an
information close to the one-sided derivative. -/
private theorem eventually_exists_tilt {P : AddressLaw A} {T : ℝ → ℝ}
    (hT : ∀ᶠ q in 𝓝 1, Tendsto (fun n ↦ wordPressure P n q) atTop (𝓝 (T q))) {m s : ℝ} (hs : |s| = 1)
    (h : Tendsto (fun δ ↦ T (1 + s * δ) / δ) (𝓝[>] 0) (𝓝 (s * m))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ R : AddressLaw A, wordLaw R n ≪ wordLaw P n ∧ |meanInformation P R n - m| ≤ ε ∧
      meanInformation P R n - meanInformation R R n ≤ ε := by
  set η := ε / 7 with hη
  have hη0 : 0 < η := by positivity
  have h2 : Tendsto (fun δ : ℝ ↦ 2 * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ ?_⟩
    · simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · exact mul_pos two_pos hδ
  have hc := tendsto_one_add s
  obtain ⟨δ, ⟨ha1, ha2, hT1, hT2⟩, hq, hδ, hδ1⟩ := (((Metric.tendsto_nhds.1 h η hη0).and
    ((Metric.tendsto_nhds.1 (h.comp h2) η hη0).and ((hc.eventually hT).and
      ((hc.comp h2).eventually hT)))).and ((hc.eventually_const_lt one_pos).and
        (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)))).exists
  have hηδ : 0 < η * δ := mul_pos hη0 hδ
  filter_upwards [Metric.tendsto_nhds.1 hT1 _ hηδ, Metric.tendsto_nhds.1 hT2 _ hηδ] with n hn1 hn2
  obtain ⟨R, hR, hRq⟩ := exists_tilt P n hq
  have k1 := wordPressure_le hR 1
  have k2 := wordPressure_le hR (1 + s * (2 * δ))
  rw [wordPressure_one] at k1
  set I := meanInformation P R n
  set H := meanInformation R R n
  rw [Function.comp_apply] at ha2 hn2
  rw [Real.dist_eq, abs_lt] at ha1 ha2 hn1 hn2
  have e1 : T (1 + s * δ) = T (1 + s * δ) / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
  have e2 : T (1 + s * (2 * δ)) = T (1 + s * (2 * δ)) / (2 * δ) * (2 * δ) :=
    (div_mul_cancel₀ _ (mul_pos two_pos hδ).ne').symm
  have b1 := mul_lt_mul_of_pos_right ha1.1 hδ
  have b2 := mul_lt_mul_of_pos_right ha1.2 hδ
  have b3 := mul_lt_mul_of_pos_right ha2.1 (mul_pos two_pos hδ)
  have hI1 : δ * (s * (I - m)) ≤ δ * (5 * η) := by nlinarith only [k1, hRq, b2, hn1.2, e1, hηδ]
  have hI2 : δ * (-(5 * η)) ≤ δ * (s * (I - m)) := by
    nlinarith only [k2, hRq, b2, b3, hn1.2, hn2.1, e1, e2, hηδ]
  have hI : |I - m| ≤ 5 * η := by
    rw [← one_mul |I - m|, ← hs, ← abs_mul]
    exact abs_le.2 ⟨le_of_mul_le_mul_left hI2 hδ, le_of_mul_le_mul_left hI1 hδ⟩
  refine ⟨R, hR, hI.trans (by rw [hη]; linarith), ?_⟩
  have h7 : I - H ≤ 7 * η * δ := by nlinarith only [hRq, b2, hn1.2, e1, hI2]
  refine h7.trans ((mul_le_of_le_one_right (by positivity) hδ1.le).trans_eq ?_)
  rw [hη]
  ring

/-! ### The interval -/

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- **The entropy interval.** Let `T_n → T` near one, with one-sided derivatives `m₊` and `m₋` of `T` at one, and
let the averaged laws be relatively compact. Then the mean entropies of the attainable laws fill
`[m₊, m₋]`. -/
theorem setOf_entropy_attainable_eq_Icc {θ : A → G → G} {x : State A G} {T : ℝ → ℝ} {mp mm : ℝ}
    (hT : ∀ᶠ q in 𝓝 1, Tendsto (fun n ↦ wordPressure x.1 n q) atTop (𝓝 (T q)))
    (hp : HasDerivWithinAt T mp (Ioi 1) 1) (hm : HasDerivWithinAt T mm (Iio 1) 1)
    (hcpt : ∀ (R : ℕ → AddressLaw A) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∃ (Q : ProbabilityMeasure (State A G)) (ψ : ℕ → ℕ), StrictMono ψ ∧
        Tendsto (fun l ↦ avgLaw θ x (R (ψ l)) (φ (ψ l))) atTop (𝓝 Q)) :
    {t | ∃ Q, IsAttainable θ x Q ∧ t = ∫ y, digitEntropy y.1 ∂(Q : Measure (State A G))} = Icc mp mm := by
  have hT1 : T 1 = 0 := tendsto_nhds_unique hT.self_of_nhds (by simp only [wordPressure_one, tendsto_const_nhds])
  have hp' := tendsto_quotient hT1 one_ne_zero (fun δ hδ ↦ by simpa using hδ) (by simp) hp
  have hm' := tendsto_quotient hT1 (neg_ne_zero.2 one_ne_zero) (fun δ hδ ↦ by simpa using hδ) (by simp) hm
  have hle {Q : ProbabilityMeasure (State A G)} (hQ : IsAttainable θ x Q) :
      ∫ y, digitEntropy y.1 ∂(Q : Measure (State A G)) ∈ Icc mp mm := by
    obtain ⟨R, φ, hφ, hac, hKL, hQ⟩ := hQ
    set t := ∫ y, digitEntropy y.1 ∂(Q : Measure (State A G))
    have hq : ∀ᶠ q in 𝓝 1, T q ≤ (q - 1) * t := by
      filter_upwards [hT] with q hq
      have h1 := ((tendsto_meanInformation (θ := θ) (g := x.2) hφ.tendsto_atTop hKL hQ).const_mul q).sub
        (tendsto_meanInformation_self (θ := θ) (g := x.2) hφ.tendsto_atTop hKL hQ)
      refine (le_of_tendsto_of_tendsto' (hq.comp hφ.tendsto_atTop) h1 fun k ↦
        wordPressure_le (hac (φ k)) q).trans_eq (by ring)
    have hc (s : ℝ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), T (1 + s * δ) / δ ≤ s * t := by
      filter_upwards [(tendsto_one_add s).eventually hq, eventually_mem_nhdsWithin] with δ h1 h2
      rw [div_le_iff₀ h2]
      exact h1.trans_eq (by ring)
    constructor
    · simpa using le_of_tendsto hp' (hc 1)
    · simpa using le_of_tendsto hm' (hc (-1))
  refine Subset.antisymm ?_ fun t ht ↦ ?_
  · rintro _ ⟨Q, hQ, rfl⟩
    exact hle hQ
  obtain ⟨a, b, ha, hb, hab, rfl⟩ : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * mp + b * mm = t := by
    have := (segment_eq_Icc (ht.1.trans ht.2)).symm ▸ ht
    simpa only [segment, smul_eq_mul, mem_ofPred_eq] using this
  have key (k : ℕ) : ∀ᶠ n in atTop, ∃ R : AddressLaw A, n ≠ 0 ∧ wordLaw R n ≪ wordLaw x.1 n ∧
      |meanInformation x.1 R n - (a * mp + b * mm)| ≤ 1 / ((k : ℝ) + 1) ∧
        |meanInformation x.1 R n - meanInformation R R n| ≤ 1 / ((k : ℝ) + 1) := by
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    filter_upwards [eventually_exists_tilt hT abs_one hp' hk,
      eventually_exists_tilt hT (by simp) hm' hk, eventually_ne_atTop 0] with n ⟨R₁, h1, i1, j1⟩ ⟨R₂, h2, i2, j2⟩ hn
    obtain ⟨R, hR, hI, hH⟩ := exists_mixture h1 h2 ha hb hab
    refine ⟨R, hn, hR, ?_, ?_⟩
    · rw [hI, show a * meanInformation x.1 R₁ n + b * meanInformation x.1 R₂ n - (a * mp + b * mm) =
        a * (meanInformation x.1 R₁ n - mp) + b * (meanInformation x.1 R₂ n - mm) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact (add_le_add (mul_le_mul_of_nonneg_left i1 ha) (mul_le_mul_of_nonneg_left i2 hb)).trans_eq
        (by rw [← add_mul, hab, one_mul])
    · have h0 := wordPressure_le hR 1
      rw [wordPressure_one, one_mul] at h0
      rw [abs_of_nonneg h0, hI]
      have := add_le_add (mul_le_mul_of_nonneg_left j1 ha) (mul_le_mul_of_nonneg_left j2 hb)
      rw [← add_mul, hab, one_mul] at this
      linarith
  obtain ⟨φ, hφ, h⟩ := extraction_forall_of_eventually key
  choose R h0 hac hI hH using h
  obtain ⟨Q, ψ, hψ, hQ⟩ := hcpt R φ hφ.tendsto_atTop
  have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hKL := (tendsto_klDiv_of_sub hac h0 (squeeze_zero_norm hH hz)).comp hψ.tendsto_atTop
  have hI' : Tendsto (fun k ↦ meanInformation x.1 (R k) (φ k)) atTop (𝓝 (a * mp + b * mm)) :=
    tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm hI hz)
  refine ⟨Q, isAttainable_of_tendsto (hφ.comp hψ) (fun k ↦ hac (ψ k)) hKL hQ, ?_⟩
  exact tendsto_nhds_unique (hI'.comp hψ.tendsto_atTop)
    (tendsto_meanInformation (θ := θ) (g := x.2) (hφ.comp hψ).tendsto_atTop hKL hQ)

end ScalarMultifractal.Stationary
