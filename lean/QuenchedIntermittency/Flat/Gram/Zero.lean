module

public import QuenchedIntermittency.Frozen.Defs.Flat_qigramComb
public import QuenchedIntermittency.Frozen.Defs.Flat_qigramMatrix
import QuenchedIntermittency.Flat.Gram.Quad
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Function.L2Space

/-! # When the determinant of the oscillations vanishes (`07-flat.tex:13`, Lemma 9.1(a))

`det G_Q(U) = 0` if and only if `∑ ξ_a U_a` is constant on `Q` for some `ξ` of Euclidean norm one;
for `U_a ∈ L²(Q)` "constant" means almost everywhere, and for `U_a` continuous on an open `Q`
it means everywhere. The unit sphere is `{ξ | ∑ ξ_a² = 1}`. -/

public section

namespace QuenchedIntermittency.Flat

open MeasureTheory

variable {d : ℕ} {Q : Set (Fin d → ℝ)} {U : Fin d → (Fin d → ℝ) → ℝ}

/-- The combination of the centred fields is the centred combination. -/
theorem qigram_comb_eq (hQ : volume Q ≠ ⊤) (hU : ∀ a, MemLp (U a) 2 (volume.restrict Q))
    (ξ : Fin d → ℝ) (x : Fin d → ℝ) :
    qigramComb Q U ξ x = ∑ a, ξ a * U a x - ⨍ y in Q, ∑ a, ξ a * U a y := by
  have := qigram_isFinite hQ
  simp only [qigramComb, qigramOsc, mul_sub, Finset.sum_sub_distrib, setAverage_eq,
    smul_eq_mul]
  rw [integral_finsetSum _ fun a _ ↦ ((hU a).integrable (by norm_num)).const_mul (ξ a),
    Finset.mul_sum]
  simp only [integral_const_mul, mul_left_comm _ (ξ _)]

private theorem qigram_det_zero_core (hQ0 : volume Q ≠ 0) (hQ : volume Q ≠ ⊤)
    (hU : ∀ a, MemLp (U a) 2 (volume.restrict Q)) :
    (qigramMatrix Q U).det = 0 ↔ ∃ ξ : Fin d → ℝ, ξ ≠ 0 ∧
      ∀ᵐ x ∂(volume.restrict Q), qigramComb Q U ξ x = 0 := by
  have hm : 0 < (volume Q).toReal := ENNReal.toReal_pos hQ0 hQ
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun ξ ↦ and_congr_right fun hξ ↦ ?_
  have hW := qigram_memLp_comb hQ hU ξ
  constructor
  · intro h
    have h0 : ξ ⬝ᵥ (qigramMatrix Q U).mulVec ξ = 0 := by simp [h]
    rw [qigram_quad hQ hU] at h0
    have h2 : ∫ x in Q, qigramComb Q U ξ x ^ 2 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h (inv_ne_zero hm.ne')
      · exact h
    have := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hW.integrable_sq).1 h2
    filter_upwards [this] with x hx
    simpa using hx
  · intro h
    ext a
    rw [qigram_mulVec_apply hQ hU]
    have : ∫ x in Q, qigramOsc Q U a x * qigramComb Q U ξ x = 0 := by
      rw [integral_eq_zero_of_ae]
      filter_upwards [h] with x hx
      simp [hx]
    simp [this]

/-- Lemma 9.1(a), almost-everywhere form: for `U_a ∈ L²(Q)` and `0 < |Q| < ∞`, `det G_Q(U) = 0` if
and only if `∑ ξ_a U_a` is almost everywhere constant on `Q` for some `ξ` with `∑ ξ_a² = 1`. -/
theorem qigram_det_eq_zero_iff (hQ0 : volume Q ≠ 0) (hQ : volume Q ≠ ⊤)
    (hU : ∀ a, MemLp (U a) 2 (volume.restrict Q)) :
    (qigramMatrix Q U).det = 0 ↔ ∃ ξ : Fin d → ℝ, ∑ a, ξ a ^ 2 = 1 ∧
      ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict Q), ∑ a, ξ a * U a x = c := by
  have := qigram_isFinite hQ
  rw [qigram_det_zero_core hQ0 hQ hU]
  have key : ∀ ξ : Fin d → ℝ, (∀ᵐ x ∂(volume.restrict Q), qigramComb Q U ξ x = 0) ↔
      ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict Q), ∑ a, ξ a * U a x = c := by
    intro ξ
    simp only [qigram_comb_eq hQ hU ξ, sub_eq_zero]
    constructor
    · exact fun h ↦ ⟨_, h⟩
    · rintro ⟨c, hc⟩
      have : ⨍ y in Q, ∑ a, ξ a * U a y = c := by
        rw [average_congr hc]
        exact setAverage_const hQ0 hQ c
      filter_upwards [hc] with x hx
      rw [hx, this]
  constructor
  · rintro ⟨ξ, hξ, h⟩
    have hs : 0 < ∑ a, ξ a ^ 2 := by
      by_contra hn
      refine hξ (funext fun a ↦ ?_)
      have := Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (ξ i)) |>.1
        (le_antisymm (not_lt.1 hn) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (ξ i))) a
        (Finset.mem_univ a)
      simpa using this
    set s := Real.sqrt (∑ a, ξ a ^ 2) with hsdef
    have hs0 : 0 < s := Real.sqrt_pos.2 hs
    refine ⟨fun a ↦ s⁻¹ * ξ a, ?_, ?_⟩
    · simp only [mul_pow, ← Finset.mul_sum, inv_pow, hsdef, Real.sq_sqrt hs.le]
      exact inv_mul_cancel₀ hs.ne'
    · obtain ⟨c, hc⟩ := (key ξ).1 h
      refine ⟨s⁻¹ * c, ?_⟩
      filter_upwards [hc] with x hx
      simp only [mul_assoc, ← Finset.mul_sum, hx]
  · rintro ⟨ξ, hξ, h⟩
    refine ⟨ξ, ?_, (key ξ).2 h⟩
    rintro rfl
    simp at hξ

/-- Lemma 9.1(a), pointwise form: for `Q` open with `0 < |Q| < ∞` and `U_a` continuous on `Q` and
in `L²(Q)`, `det G_Q(U) = 0` if and only if `∑ ξ_a U_a` is constant on `Q` for some `ξ` with
`∑ ξ_a² = 1`. -/
theorem qigram_det_eq_zero_iff_of_continuousOn (hQo : IsOpen Q) (hQ0 : volume Q ≠ 0)
    (hQ : volume Q ≠ ⊤) (hU : ∀ a, MemLp (U a) 2 (volume.restrict Q))
    (hc : ∀ a, ContinuousOn (U a) Q) :
    (qigramMatrix Q U).det = 0 ↔ ∃ ξ : Fin d → ℝ, ∑ a, ξ a ^ 2 = 1 ∧
      ∃ c : ℝ, ∀ x ∈ Q, ∑ a, ξ a * U a x = c := by
  rw [qigram_det_eq_zero_iff hQ0 hQ hU]
  refine exists_congr fun ξ ↦ and_congr_right fun _ ↦ exists_congr fun c ↦ ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · have hcont : ContinuousOn (fun x ↦ ∑ a, ξ a * U a x) Q :=
      continuousOn_finsetSum _ fun a _ ↦ continuousOn_const.mul (hc a)
    exact Measure.eqOn_open_of_ae_eq h hQo hcont continuousOn_const hx
  · exact (ae_restrict_iff' hQo.measurableSet).2 (Filter.Eventually.of_forall h)

end QuenchedIntermittency.Flat
