module

public import MatrixChaos.Spectra.RootedBands.VariableTilt
import MatrixChaos.Spectra.Variational.Geometry

/-! # Deviations of the path from its mean under a varying tilt (`12-spectra.tex:137`, `12-spectra.tex:175`) -/

public section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {L : ℕ → Ω → Fin d → ℝ} {hd : 2 ≤ d} {v : ℝ} {θ : ℕ → Fin d → ℝ}

/-- The path minus its mean is the sum of the centred increments. -/
private theorem sub_variableTiltMean_eq (L : ℕ → Fin d → ℝ) (m : ℕ) :
    L m - L 0 - variableTiltMean d hd v θ m =
      ∑ i ∈ range m, (L (i + 1) - L i - (qrDrift d hd v + spectraK d hd v • θ i)) := by
  rw [variableTiltMean, sum_sub_distrib, sum_range_sub]

omit [IsProbabilityMeasure P] in
private theorem measurable_deviation (hL : ∀ n, Measurable[ℱ n] (L n)) (m : ℕ) (a : Fin d) :
    Measurable[ℱ m] fun ω => (L m ω - L 0 ω - variableTiltMean d hd v θ m) a :=
  (measurable_pi_apply a).comp
    (((hL m).sub ((hL 0).mono (ℱ.mono m.zero_le) le_rfl)).sub_const _)

private theorem lintegral_oneSided_deviation_le (hv : 0 < v) (hL : ∀ n, Measurable[ℱ n] (L n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (fun ω => L (n + 1) ω - L n ω) inferInstance)
      (ℱ n) P)
    (hlaw : ∀ (n : ℕ) (a : Fin d → ℝ),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (a ⬝ᵥ (L (n + 1) ω - L n ω - qrDrift d hd v))) ∂P =
        ENNReal.ofReal (Real.exp
          (spectraK d hd v / 2 * (projSumZero d a ⬝ᵥ projSumZero d a))))
    (hθ : ∀ i, θ i ∈ sumZero d) {m n : ℕ} (hmn : m ≤ n) (a : Fin d) (r c : ℝ) :
    ∫⁻ ω in {ω | c ≤ r * (L m ω - L 0 ω - variableTiltMean d hd v θ m) a},
        ENNReal.ofReal (variableTilt d hd v θ (fun i => L i ω) n) ∂P ≤
      ENNReal.ofReal (Real.exp (spectraK d hd v / 2 * r ^ 2 * m - c)) := by
  set A := {ω | c ≤ r * (L m ω - L 0 ω - variableTiltMean d hd v θ m) a} with hAdef
  have hdm := (measurable_deviation (hd := hd) (v := v) (θ := θ) hL m a).const_mul r
  have hA : MeasurableSet[ℱ m] A := by
    let _ : MeasurableSpace Ω := ℱ m
    exact measurableSet_le measurable_const hdm
  have hAΩ : MeasurableSet A := ℱ.le _ _ hA
  have hk := (spectraK_pos hd hv).le
  have hdev (ω : Ω) : r * (L m ω - L 0 ω - variableTiltMean d hd v θ m) a =
      ∑ i ∈ range m, Pi.single a r ⬝ᵥ (L (i + 1) ω - L i ω -
        (qrDrift d hd v + spectraK d hd v • θ i)) := by
    rw [sub_variableTiltMean_eq (fun i => L i ω), Finset.sum_apply, mul_sum]
    simp only [single_dotProduct]
  calc ∫⁻ ω in A, ENNReal.ofReal (variableTilt d hd v θ (fun i => L i ω) n) ∂P
      = ∫⁻ ω, ENNReal.ofReal (variableTilt d hd v θ (fun i => L i ω) n) * A.indicator 1 ω ∂P := by
        rw [← lintegral_indicator hAΩ]
        refine lintegral_congr fun ω => ?_
        by_cases h : ω ∈ A <;> simp [h]
    _ = ∫⁻ ω, ENNReal.ofReal (variableTilt d hd v θ (fun i => L i ω) m) * A.indicator 1 ω ∂P :=
        lintegral_variableTilt_mul_past hL hind hlaw hθ hmn
          ((@measurable_one ℝ≥0∞ Ω _ (ℱ m) _).indicator hA)
    _ ≤ ∫⁻ ω, ENNReal.ofReal (variableTilt d hd v θ (fun i => L i ω) m *
          Real.exp (∑ i ∈ range m, Pi.single a r ⬝ᵥ (L (i + 1) ω - L i ω -
            (qrDrift d hd v + spectraK d hd v • θ i)))) * ENNReal.ofReal (Real.exp (-c)) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← hdev, ENNReal.ofReal_mul (variableTilt_pos hd v θ _ m).le, mul_assoc,
          ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        gcongr
        by_cases h : ω ∈ A
        · rw [Set.indicator_of_mem h, Pi.one_apply, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
          linarith [show c ≤ _ from h]
        · simp [h]
    _ = ENNReal.ofReal (Real.exp (∑ i ∈ range m, spectraK d hd v / 2 *
          (projSumZero d (Pi.single a r) ⬝ᵥ projSumZero d (Pi.single a r)))) *
            ENNReal.ofReal (Real.exp (-c)) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_variableTilt_mul_exp hL hind hlaw hθ (fun _ => Pi.single a r) m]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, sum_const, card_range,
          nsmul_eq_mul]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (projSumZero_single_dot_le hd a r) (by positivity : 0 ≤ spectraK d hd v / 2))
          (Nat.cast_nonneg (α := ℝ) m)
        linarith

/-- **Path deviations at the root.** Under the varying tilt, the path stays within `u` of its mean
up to time `n ≤ T`, except with probability at most `2 d (n + 1) e^{-u² / (2 d k T)}`. -/
theorem lintegral_variableTilt_deviation_le (hv : 0 < v) (hL : ∀ n, Measurable[ℱ n] (L n))
    (hind : ∀ n, Indep (MeasurableSpace.comap (fun ω => L (n + 1) ω - L n ω) inferInstance)
      (ℱ n) P)
    (hlaw : ∀ (n : ℕ) (a : Fin d → ℝ),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (a ⬝ᵥ (L (n + 1) ω - L n ω - qrDrift d hd v))) ∂P =
        ENNReal.ofReal (Real.exp
          (spectraK d hd v / 2 * (projSumZero d a ⬝ᵥ projSumZero d a))))
    (hθ : ∀ i, θ i ∈ sumZero d) {n : ℕ} {T u : ℝ} (hT : 0 < T) (hnT : (n : ℝ) ≤ T) (hu : 0 ≤ u) :
    ∫⁻ ω in {ω | ∃ m ≤ n, u < euclidNorm (L m ω - L 0 ω - variableTiltMean d hd v θ m)},
        ENNReal.ofReal (variableTilt d hd v θ (fun i => L i ω) n) ∂P ≤
      ENNReal.ofReal (2 * d * (n + 1) * Real.exp (-(u ^ 2 / (2 * d * spectraK d hd v * T)))) := by
  classical
  have hk := spectraK_pos hd hv
  have hd0 : (0 : ℝ) < d := by positivity
  let k := spectraK d hd v
  let r := u / Real.sqrt d / (k * T)
  let c := u / Real.sqrt d * r
  let μ := P.withDensity fun ω => ENNReal.ofReal (variableTilt d hd v θ (fun i => L i ω) n)
  let S (m : ℕ) (ω : Ω) := L m ω - L 0 ω - variableTiltMean d hd v θ m
  let A (q : ℕ × Fin d × Bool) := {ω | c ≤ (if q.2.2 then r else -r) * S q.1 ω q.2.1}
  have hsub : {ω | ∃ m ≤ n, u < euclidNorm (S m ω)} ⊆
      ⋃ q ∈ range (n + 1) ×ˢ (univ : Finset (Fin d × Bool)), A q := by
    rintro ω ⟨m, hm, hlt⟩
    obtain ⟨a, ha⟩ : ∃ a, u / Real.sqrt d ≤ |S m ω a| := by
      by_contra hcon
      push Not at hcon
      have hle : S m ω ⬝ᵥ S m ω ≤ u ^ 2 := by
        calc S m ω ⬝ᵥ S m ω ≤ ∑ _a : Fin d, u ^ 2 / d := by
              refine sum_le_sum fun a _ => ?_
              have h := pow_le_pow_left₀ (abs_nonneg _) (hcon a).le 2
              rwa [sq_abs, div_pow, Real.sq_sqrt hd0.le, sq] at h
          _ = u ^ 2 := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp
      exact absurd hlt (not_lt.2 ((Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hu)))
    have hr : 0 ≤ r := by positivity
    simp only [Set.mem_iUnion]
    rcases le_total 0 (S m ω a) with h0 | h0
    · refine ⟨(m, a, true), by simp [hm], ?_⟩
      rw [abs_of_nonneg h0] at ha
      change c ≤ r * S m ω a
      rw [mul_comm r]
      exact mul_le_mul_of_nonneg_right ha hr
    · refine ⟨(m, a, false), by simp [hm], ?_⟩
      rw [abs_of_nonpos h0] at ha
      change c ≤ -r * S m ω a
      rw [neg_mul_comm, mul_comm r]
      exact mul_le_mul_of_nonneg_right ha hr
  have hA (q : ℕ × Fin d × Bool) (hq : q ∈ range (n + 1) ×ˢ (univ : Finset (Fin d × Bool))) :
      μ (A q) ≤ ENNReal.ofReal (Real.exp (-(u ^ 2 / (2 * d * k * T)))) := by
    have hm : q.1 ≤ n := Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hq).1)
    have hAm : MeasurableSet (A q) :=
      measurableSet_le measurable_const
        (((measurable_deviation hL q.1 q.2.1).mono (ℱ.le _) le_rfl).const_mul _)
    rw [withDensity_apply _ hAm]
    refine (lintegral_oneSided_deviation_le hv hL hind hlaw hθ hm q.2.1 _ c).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have hsq : (if q.2.2 then r else -r) ^ 2 = r ^ 2 := by split_ifs <;> ring
    have hmT : (q.1 : ℝ) ≤ T := (Nat.cast_le.2 hm).trans hnT
    rw [hsq]
    have hmul : k / 2 * r ^ 2 * q.1 ≤ k / 2 * r ^ 2 * T := by gcongr
    refine (sub_le_sub_right hmul c).trans_eq ?_
    have hs := Real.sq_sqrt hd0.le
    have hs0 : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd0).ne'
    have hk0 : k ≠ 0 := hk.ne'
    simp only [c, r]
    rw [show u ^ 2 / (2 * d * k * T) = u ^ 2 / (2 * Real.sqrt d ^ 2 * k * T) by rw [hs]]
    field_simp
    ring
  have hB : MeasurableSet {ω | ∃ m ≤ n, u < euclidNorm (S m ω)} := by
    have he : {ω | ∃ m ≤ n, u < euclidNorm (S m ω)} =
        ⋃ m ∈ Set.Iic n, {ω | u < euclidNorm (S m ω)} := by ext; simp
    rw [he]
    refine MeasurableSet.biUnion (Set.to_countable _) fun m _ => measurableSet_lt measurable_const ?_
    refine Real.continuous_sqrt.measurable.comp (Finset.measurable_fun_sum _ fun a _ => ?_)
    have h := (measurable_deviation (hd := hd) (v := v) (θ := θ) hL m a).mono (ℱ.le _) le_rfl
    exact h.mul h
  calc _ = μ {ω | ∃ m ≤ n, u < euclidNorm (S m ω)} := (withDensity_apply _ hB).symm
    _ ≤ ∑ q ∈ range (n + 1) ×ˢ (univ : Finset (Fin d × Bool)), μ (A q) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _q ∈ range (n + 1) ×ˢ (univ : Finset (Fin d × Bool)),
          ENNReal.ofReal (Real.exp (-(u ^ 2 / (2 * d * k * T)))) := sum_le_sum hA
    _ = _ := by
        rw [sum_const, card_product, card_range, card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 2
        push_cast
        ring

end MatrixChaos.Spectra
