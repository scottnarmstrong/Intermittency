module

public import MatrixChaos.Composition.Kunita.Strat.Bound
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Stratonovich sums have the same limit in probability as the Itô sums

Along the dyadic grids `N = 2 ^ n`, the `L¹` bound of `Bound.lean` (of order
`√((b - a) / 2 ^ n) + r_n`, where `E ‖ρ_j‖² ≤ r_n² (b - a) / 2 ^ n` and `r_n → 0`) shows that `fieldStochSum θ - fieldStochSum 0 → 0` in measure; hence the two sums have the same limit in
measure (`sections/07-pf-composition.tex:3`; clause 3 of `kunitaEquation_compFlow`).
-/

public section

open MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal

namespace MatrixChaos

universe u

variable {d : ℕ} {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure P] in
/-- The sums are random vectors if `X` is measurable on `[a, b]`. -/
theorem IsFlowDriver.measurable_fieldStochSum (h : IsFlowDriver P 𝓕 s₀ Λ V) {a b : ℝ≥0} {N : ℕ}
    (hab : a ≤ b) {θ : ℝ} {c : ℝ≥0 → ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ t ∈ Set.Icc a b, Measurable (X t)) : Measurable (fieldStochSum θ c V X a b N) := by
  have hev : ∀ u (Y : Ω → EuclideanSpace ℝ (Fin d)), Measurable Y →
      Measurable fun ω => V u ω (Y ω) := fun u Y hY =>
    (measurable_uncurry_of_continuous_of_measurable (u := fun y ω => V u ω y)
      (fun ω => (h.smooth u ω).continuous) (h.measurable u)).comp (hY.prodMk measurable_id)
  unfold fieldStochSum
  refine Finset.measurable_sum _ fun j hj => ?_
  have h0 : a + j * (b - a) / N = kunitaGrid a b N j := rfl
  have h1 : a + (j + 1) * (b - a) / N = kunitaGrid a b N (j + 1) := by
    simp [kunitaGrid]
  have hj' : j + 1 ≤ N := mem_range.1 hj
  have m0 := hX _ (show kunitaGrid a b N j ∈ Set.Icc a b from
    ⟨le_kunitaGrid j, kunitaGrid_le hab (by omega)⟩)
  have m1 := hX _ (show kunitaGrid a b N (j + 1) ∈ Set.Icc a b from
    ⟨le_kunitaGrid (j + 1), kunitaGrid_le hab hj'⟩)
  rw [h0, h1]
  have A := hev (kunitaGrid a b N (j + 1)) _ m0
  have B := hev (kunitaGrid a b N j) _ m0
  have C := hev (kunitaGrid a b N (j + 1)) _ m1
  have D := hev (kunitaGrid a b N j) _ m1
  exact (((A.sub B).const_smul (1 - θ)).add ((C.sub D).const_smul θ)).const_smul (c (kunitaGrid a b N j))

/-- **The Stratonovich sums have the limit of the Itô sums.** The points `X n` may depend on `n`; they
follow the Euler scheme on the dyadic grid of `[a, b]` with `2 ^ n` steps up to `ρ_j`, with
`E ‖ρ_j‖² ≤ r_n² δ` (`r_n → 0`), `E ‖X_{j+1} - X_j‖⁴ ≤ K δ²`, `E ‖X_j‖⁸ ≤ M` for `δ = (b - a) / 2 ^ n`. -/
theorem IsFlowDriver.tendstoInMeasure_fieldStochSum_of_zero (h : IsFlowDriver P 𝓕 s₀ Λ V)
    (hd : 2 ≤ d) {a b : ℝ≥0} (hs : s₀ ≤ a) (hab : a ≤ b) (hb : b ≤ Λ) {θ B K M : ℝ}
    {c : ℝ≥0 → ℝ} (hcB : ∀ u ∈ Set.Icc a b, |c u| ≤ B) (hK : 0 ≤ K) (hM : 0 ≤ M)
    {r : ℕ → ℝ} (hr0 : ∀ n, 0 ≤ r n) (hr : Tendsto r atTop (𝓝 0))
    {X : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n, ∀ t ∈ Set.Icc a b, Measurable[𝓕 t] (X n t))
    (hρ : ∀ n, ∀ j < 2 ^ n, ∫⁻ ω, ‖X n (kunitaGrid a b (2 ^ n) (j + 1)) ω -
        X n (kunitaGrid a b (2 ^ n) j) ω + c (kunitaGrid a b (2 ^ n) j) •
          (V (kunitaGrid a b (2 ^ n) (j + 1)) ω (X n (kunitaGrid a b (2 ^ n) j) ω) -
            V (kunitaGrid a b (2 ^ n) j) ω (X n (kunitaGrid a b (2 ^ n) j) ω))‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (r n ^ 2 * (((b - a : ℝ≥0) : ℝ) / 2 ^ n)))
    (hZ : ∀ n, ∀ j < 2 ^ n, ∫⁻ ω, ‖X n (kunitaGrid a b (2 ^ n) (j + 1)) ω -
        X n (kunitaGrid a b (2 ^ n) j) ω‖ₑ ^ 4 ∂P ≤
        ENNReal.ofReal (K * (((b - a : ℝ≥0) : ℝ) / 2 ^ n) ^ 2))
    (hY : ∀ n, ∀ j ≤ 2 ^ n, ∫⁻ ω, ‖X n (kunitaGrid a b (2 ^ n) j) ω‖ₑ ^ 8 ∂P ≤ ENNReal.ofReal M)
    {g : Ω → EuclideanSpace ℝ (Fin d)}
    (hlim : TendstoInMeasure P (fun n ω => fieldStochSum 0 c V (X n) a b (2 ^ n) ω) atTop g) :
    TendstoInMeasure P (fun n ω => fieldStochSum θ c V (X n) a b (2 ^ n) ω) atTop g := by
  obtain ⟨C, hC, hmain⟩ := h.exists_lintegral_stratonovich_le hd
  by_cases hba : b = a
  · have e : ∀ n ω, fieldStochSum θ c V (X n) a b (2 ^ n) ω =
        fieldStochSum 0 c V (X n) a b (2 ^ n) ω := fun n ω => by
      subst hba
      simp [fieldStochSum]
    simpa only [e] using hlim
  set L : ℝ := ((b - a : ℝ≥0) : ℝ) with hL
  have hL0 : 0 < L := by
    rw [hL, NNReal.coe_pos]
    exact tsub_pos_of_lt (lt_of_le_of_ne hab (Ne.symm hba))
  set s : ℕ → ℝ := fun n => Real.sqrt (L / 2 ^ n) with hsdef
  have hs0 : ∀ n, 0 < s n := fun n => Real.sqrt_pos.2 (by positivity)
  have hss : ∀ n, s n ^ 2 = L / ((2 ^ n : ℕ) : ℝ) := fun n => by
    rw [hsdef, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have h4 : ∀ n, s n ^ 4 = (L / 2 ^ n) ^ 2 := fun n => by
    rw [show s n ^ 4 = (s n ^ 2) ^ 2 by ring, hss]
    push_cast
    rfl
  set C' : ℝ := C * (1 + θ ^ 2 * B ^ 4 * L + |θ| * B * L * (1 + K + M)) with hC'
  have hD : ∀ n, ∫⁻ ω, ‖fieldStochSum θ c V (X n) a b (2 ^ n) ω -
      fieldStochSum 0 c V (X n) a b (2 ^ n) ω‖ₑ ∂P ≤ ENNReal.ofReal (C' * (s n + r n)) := fun n => by
    exact hmain hs hab hb (N := 2 ^ n) (s := s n) (by positivity) (hs0 n) (hss n) (θ := θ) (r := r n) hcB hK
      hM (hr0 n) (hX n) (fun j hj => by rw [hss]; push_cast; exact hρ n j hj) (fun j hj => by rw [h4]; exact hZ n j hj)
      (hY n)
  have hmeas : ∀ n, Measurable fun ω => fieldStochSum θ c V (X n) a b (2 ^ n) ω -
      fieldStochSum 0 c V (X n) a b (2 ^ n) ω := fun n =>
    (h.measurable_fieldStochSum hab fun t ht => (hX n t ht).mono (h.le t) le_rfl).sub
      (h.measurable_fieldStochSum hab fun t ht => (hX n t ht).mono (h.le t) le_rfl)
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => L / 2 ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul L
      simpa [div_eq_mul_inv, inv_pow] using this
    have := h1.sqrt
    rwa [Real.sqrt_zero] at this
  refine tendstoInMeasure_of_ne_top fun ε hε hεt => ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε2t : ε / 2 ≠ ⊤ := ENNReal.div_ne_top hεt (by norm_num)
  have hA : Tendsto (fun n => P {ω | ε / 2 ≤ ‖fieldStochSum θ c V (X n) a b (2 ^ n) ω -
      fieldStochSum 0 c V (X n) a b (2 ^ n) ω‖ₑ}) atTop (𝓝 0) := by
    have hb' : Tendsto (fun n => ENNReal.ofReal (C' * (s n + r n)) / (ε / 2)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (by simpa using (hs_lim.add hr).const_mul C'))
        (Or.inr (ENNReal.inv_ne_top.2 hε2.ne'))
      simpa [div_eq_mul_inv] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb' (fun _ => zero_le)
      fun n => ?_
    exact (meas_ge_le_lintegral_div (hmeas n).enorm.aemeasurable hε2.ne' hε2t).trans
      (ENNReal.div_le_div_right (hD n) _)
  have hB := hlim (ε / 2) hε2
  have := hA.add hB
  rw [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le)
    fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon hω
  rw [edist_eq_enorm_sub] at hω
  rw [edist_eq_enorm_sub] at hcon
  have h1 : ‖fieldStochSum θ c V (X n) a b (2 ^ n) ω - g ω‖ₑ ≤
      ‖fieldStochSum θ c V (X n) a b (2 ^ n) ω - fieldStochSum 0 c V (X n) a b (2 ^ n) ω‖ₑ +
      ‖fieldStochSum 0 c V (X n) a b (2 ^ n) ω - g ω‖ₑ := by
    refine le_trans (le_of_eq ?_) (enorm_add_le _ _)
    congr 1
    abel
  have h2 := ENNReal.add_lt_add hcon.1 hcon.2
  rw [ENNReal.add_halves] at h2
  exact absurd (hω.trans h1) (not_le.2 h2)

end MatrixChaos
