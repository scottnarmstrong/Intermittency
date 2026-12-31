module

public import IntermittentField.Inviscid.PreA.NewtonHolder
import AnomalousScaling.Prelim.HomogDet.Transport

/-!
# (e.inv.interpolation): the interpolation inequality on the unit cube (07:101)

For `w` Hölder continuous on `D̄`, `D = □_0`, the maximum of `|w|` is controlled by the `L¹(D)`-norm and the
Hölder seminorm: `‖w‖_{L^∞(D)} ≤ C(d)(r^{-d}‖w‖_{L¹(D)} + r^ϑ[w]_{C^{0,ϑ}(D̄)})` for `r ∈ (0,1]`.
-/

public section

open MeasureTheory AnomalousScaling Homogenization Set

namespace IntermittentField

variable {d : ℕ}

/-- The unit cube `□_0` is the open cube of side `1` about `0`, coordinatewise. -/
private theorem ivselA_mem_cube {x : Vec d} :
    x ∈ cube (0 : Vec d) 0 ↔ ∀ i, -(1 / 2 : ℝ) < x i ∧ x i < 1 / 2 := by
  rw [cube_zero_eq]
  simp [mem_openCubeSet_originCube_iff]

/-- (e.inv.interpolation) at a point: if `w` is `ϑ`-Hölder on `D̄` with seminorm `K`, then for `r ∈ (0, 1]`,
`|w x₀| ≤ 2^d d (r^{-d} ∫_D |w| + r^ϑ K)` for every `x₀ ∈ D̄` (so `‖w‖_{L^∞(D)} ≤ C(d)(⋯)`; 07:101). -/
theorem ivselA_interp [NeZero d] {ϑ r K : ℝ} (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hK : 0 ≤ K) {w : Vec d → ℝ} (hw : ContinuousOn w (closure (cube (0 : Vec d) 0)))
    (hH : ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
      |w x - w y| ≤ K * euclideanDist x y ^ ϑ) {x₀ : Vec d} (hx₀ : x₀ ∈ closure (cube (0 : Vec d) 0)) :
    |w x₀| ≤ 2 ^ d * d * ((r ^ d)⁻¹ * (∫ y in cube (0 : Vec d) 0, |w y|) + r ^ ϑ * K) := by
  set D := cube (0 : Vec d) 0 with hD
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hcl : closure D = Set.pi univ fun _ ↦ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    have : D = Set.pi univ fun _ ↦ Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
      ext x; rw [hD, ivselA_mem_cube, mem_univ_pi]; simp
    rw [this, closure_pi_set]
    exact Set.pi_congr rfl fun i _ ↦ closure_Ioo (by norm_num)
  have hx0 : ∀ i, -(1 / 2 : ℝ) ≤ x₀ i ∧ x₀ i ≤ 1 / 2 := fun i ↦ by
    have := hcl ▸ hx₀; exact (mem_univ_pi.1 this) i
  have hcpt : IsCompact (closure D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (cube_isDomain (0 : Vec d) 0).2.1.closure
  have hint : IntegrableOn (fun y ↦ |w y|) D :=
    (hw.abs.integrableOn_compact hcpt).mono_set subset_closure
  -- the small cube `S ⊆ D` around `x₀`
  set a : Vec d := fun i ↦ max (-(1 / 2 : ℝ)) (x₀ i - r / 2)
  set b : Vec d := fun i ↦ min (1 / 2 : ℝ) (x₀ i + r / 2)
  have hlen : ∀ i, r / 2 ≤ b i - a i := fun i ↦ by
    obtain ⟨h1, h2⟩ := hx0 i
    simp only [a, b]
    rcases max_cases (-(1 / 2 : ℝ)) (x₀ i - r / 2) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rcases min_cases (1 / 2 : ℝ) (x₀ i + r / 2) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> rw [h3, h4] <;> linarith
  have hab : ∀ i, a i ≤ b i := fun i ↦ by linarith [hlen i]
  set S : Set (Vec d) := Set.pi univ fun i ↦ Ioo (a i) (b i) with hS
  have hSD : S ⊆ D := fun y hy ↦ by
    rw [hD, ivselA_mem_cube]
    intro i
    have := mem_univ_pi.1 hy i
    exact ⟨lt_of_le_of_lt (le_max_left _ _) this.1, lt_of_lt_of_le this.2 (min_le_left _ _)⟩
  have hSmeas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hvol : (r / 2) ^ d ≤ (volume S).toReal := by
    rw [hS, volume_pi_pi, ENNReal.toReal_prod]
    simp only [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 (hab _))]
    calc (r / 2) ^ d = ∏ _i : Fin d, (r / 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin d, (b i - a i) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hlen i
  have hvolfin : volume S ≠ ⊤ := ((measure_mono hSD).trans_lt (cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top).ne
  -- pointwise lower bound on `S`
  have hdist : ∀ y ∈ S, euclideanDist x₀ y ≤ d * r := fun y hy ↦ by
    have hyi : ∀ i, (x₀ i - y i) * (x₀ i - y i) ≤ (r / 2) ^ 2 := fun i ↦ by
      have h := mem_univ_pi.1 hy i
      have h1 : x₀ i - r / 2 ≤ a i := le_max_right _ _
      have h2 : b i ≤ x₀ i + r / 2 := min_le_right _ _
      nlinarith [h.1, h.2]
    unfold euclideanDist euclideanNorm
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    simp only [vecNormSq, vecDot, Pi.sub_apply]
    calc ∑ i, (x₀ i - y i) * (x₀ i - y i) ≤ ∑ _i : Fin d, (r / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ hyi i
      _ = d * (r / 2) ^ 2 := by simp
      _ ≤ (d * r) ^ 2 := by nlinarith [sq_nonneg r, mul_nonneg (sub_nonneg.2 hd1) (sq_nonneg r)]
  have hlow : ∀ y ∈ S, |w x₀| - K * (d * r ^ ϑ) ≤ |w y| := fun y hy ↦ by
    have hyc : y ∈ closure D := subset_closure (hSD hy)
    have h1 : |w x₀| - |w y| ≤ |w x₀ - w y| := abs_sub_abs_le_abs_sub _ _
    have h2 : euclideanDist x₀ y ^ ϑ ≤ d * r ^ ϑ :=
      calc euclideanDist x₀ y ^ ϑ ≤ ((d : ℝ) * r) ^ ϑ :=
            Real.rpow_le_rpow (euclideanDist_nonneg _ _) (hdist y hy) hϑ.le
        _ = (d : ℝ) ^ ϑ * r ^ ϑ := Real.mul_rpow (by positivity) hr.le
        _ ≤ d * r ^ ϑ := by
            gcongr
            simpa using Real.rpow_le_rpow_of_exponent_le hd1 hϑ1
    have := hH x₀ hx₀ y hyc
    nlinarith [mul_le_mul_of_nonneg_left h2 hK]
  have hI : (volume S).toReal * (|w x₀| - K * (d * r ^ ϑ)) ≤ ∫ y in D, |w y| := by
    calc (volume S).toReal * (|w x₀| - K * (d * r ^ ϑ)) = ∫ _ in S, (|w x₀| - K * (d * r ^ ϑ)) := by
          rw [setIntegral_const, smul_eq_mul]; rfl
      _ ≤ ∫ y in S, |w y| := setIntegral_mono_on (integrableOn_const hvolfin) (hint.mono_set hSD) hSmeas hlow
      _ ≤ ∫ y in D, |w y| := setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall hSD)
  have hI0 : 0 ≤ ∫ y in D, |w y| := setIntegral_nonneg (cube_isDomain (0 : Vec d) 0).1.measurableSet
    fun _ _ ↦ abs_nonneg _
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hrd : 0 < r ^ d := by positivity
  have hc : |w x₀| - K * (d * r ^ ϑ) ≤ 2 ^ d * ((r ^ d)⁻¹ * ∫ y in D, |w y|) := by
    by_cases hc0 : |w x₀| - K * (d * r ^ ϑ) ≤ 0
    · exact hc0.trans (by positivity)
    · push Not at hc0
      have h1 : (r / 2) ^ d * (|w x₀| - K * (d * r ^ ϑ)) ≤ ∫ y in D, |w y| :=
        (mul_le_mul_of_nonneg_right hvol hc0.le).trans hI
      have h3 : (r / 2) ^ d = r ^ d / 2 ^ d := div_pow _ _ _
      rw [h3, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
      calc _ ≤ (∫ y in D, |w y|) * 2 ^ d / r ^ d := by
            rw [le_div_iff₀ hrd]; linarith
        _ = _ := by field_simp
  have hA : 0 ≤ (r ^ d)⁻¹ * ∫ y in D, |w y| := by positivity
  have hB : 0 ≤ r ^ ϑ * K := by positivity
  have h4 : 2 ^ d * ((r ^ d)⁻¹ * ∫ y in D, |w y|) ≤ 2 ^ d * d * ((r ^ d)⁻¹ * ∫ y in D, |w y|) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hd1) hA, mul_nonneg (sub_nonneg.2 h2d) hA]
  have h5 : K * (d * r ^ ϑ) ≤ 2 ^ d * d * (r ^ ϑ * K) := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h2d) (zero_le_one.trans hd1)) hB]
  rw [mul_add]
  linarith only [hc, h4, h5]

end IntermittentField
