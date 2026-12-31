module

public import AnomalousScaling.Prelim.Compare.FaceGeometry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Product cutoffs of the cube `D = (−1/2, 1/2)^d` with gradient `O(1/ε)`

For `0 < ε < 1/4` there is `ζ ∈ C_c^∞(D)` with `0 ≤ ζ ≤ 1`, `ζ = 1` on `{|x_i| ≤ 1/2 − 2ε ∀ i}` and
`|∂_j ζ| ≤ B/ε` with `B` independent of `ε`: the product over coordinates of
`s((1/2 − t)/ε − 1) · s((1/2 + t)/ε − 1)`, `s = Real.smoothTransition`.
Used by `srh10_mem` (`sections/10-second.tex:89`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling

namespace IntermittentField

noncomputable section

private theorem srh10_deriv_bound : ∃ K : ℝ, ∀ t, |deriv Real.smoothTransition t| ≤ K := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  have hs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (K := Set.Icc 0 1) isCompact_Icc fun x hx ↦ ?_
    rcases not_and_or.1 hx with h | h
    · have : Real.smoothTransition =ᶠ[nhds x] fun _ ↦ 0 :=
        Filter.mem_of_superset (Iio_mem_nhds (not_le.1 h)) fun y hy ↦
          Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [this.deriv_eq]; simp
    · have : Real.smoothTransition =ᶠ[nhds x] fun _ ↦ 1 :=
        Filter.mem_of_superset (Ioi_mem_nhds (not_le.1 h)) fun y hy ↦
          Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [this.deriv_eq]; simp
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨C, fun t ↦ by simpa using hC t⟩

/-- The one-dimensional cutoff. -/
private def srh10_cutF (ε t : ℝ) : ℝ :=
  Real.smoothTransition ((1 / 2 - t) / ε - 1) * Real.smoothTransition ((1 / 2 + t) / ε - 1)

private theorem srh10_cutF_contDiff (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (srh10_cutF ε) := by
  unfold srh10_cutF
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem srh10_cutF_zero {ε t : ℝ} (hε : 0 < ε) (ht : 1 / 2 - ε ≤ |t|) :
    srh10_cutF ε t = 0 := by
  unfold srh10_cutF
  rcases le_abs'.1 ht with h | h
  · have : (1 / 2 + t) / ε - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hε]; linarith
    rw [Real.smoothTransition.zero_of_nonpos this, mul_zero]
  · have : (1 / 2 - t) / ε - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hε]; linarith [(le_abs_self t)]
    rw [Real.smoothTransition.zero_of_nonpos this, zero_mul]

private theorem srh10_cutF_one {ε t : ℝ} (hε : 0 < ε) (ht : |t| ≤ 1 / 2 - 2 * ε) :
    srh10_cutF ε t = 1 := by
  unfold srh10_cutF
  have h1 := abs_le.1 ht
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith
  · rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith

private theorem srh10_cutF_mem (ε t : ℝ) : 0 ≤ srh10_cutF ε t ∧ srh10_cutF ε t ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)⟩

private theorem srh10_cutF_deriv {K : ℝ} (hK : ∀ t, |deriv Real.smoothTransition t| ≤ K) {ε : ℝ}
    (hε : 0 < ε) (t : ℝ) : |deriv (srh10_cutF ε) t| ≤ 2 * K / ε := by
  have h1 : HasDerivAt (fun t ↦ Real.smoothTransition ((1 / 2 - t) / ε - 1))
      (deriv Real.smoothTransition ((1 / 2 - t) / ε - 1) * (-1 / ε)) t := by
    have := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      ((1 / 2 - t) / ε - 1) |>.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 - t) / ε - 1) (-1 / ε) t := by
      have := (((hasDerivAt_id t).const_sub (1 / 2)).div_const ε).sub_const 1
      simpa only [id, zero_sub] using this
    exact this.comp t h2
  have h2 : HasDerivAt (fun t ↦ Real.smoothTransition ((1 / 2 + t) / ε - 1))
      (deriv Real.smoothTransition ((1 / 2 + t) / ε - 1) * (1 / ε)) t := by
    have := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      ((1 / 2 + t) / ε - 1) |>.hasDerivAt
    have h3 : HasDerivAt (fun t : ℝ ↦ (1 / 2 + t) / ε - 1) (1 / ε) t := by
      have := (((hasDerivAt_id t).const_add (1 / 2)).div_const ε).sub_const 1
      simpa only [id, zero_add] using this
    exact this.comp t h3
  have h12 := h1.mul h2
  have e : deriv (srh10_cutF ε) t = _ := h12.deriv
  rw [e]
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have e1 := hK ((1 / 2 - t) / ε - 1)
  have e2 := hK ((1 / 2 + t) / ε - 1)
  have a1 := Real.smoothTransition.nonneg ((1 / 2 - t) / ε - 1)
  have a2 := Real.smoothTransition.nonneg ((1 / 2 + t) / ε - 1)
  have b1 := Real.smoothTransition.le_one ((1 / 2 - t) / ε - 1)
  have b2 := Real.smoothTransition.le_one ((1 / 2 + t) / ε - 1)
  have hεinv : 0 < 1 / ε := by positivity
  have hneg : |(-1 / ε : ℝ)| = 1 / ε := by
    rw [neg_div, abs_neg, abs_of_pos hεinv]
  have hp1 : |deriv Real.smoothTransition ((1 / 2 - t) / ε - 1) * (-1 / ε) *
      Real.smoothTransition ((1 / 2 + t) / ε - 1)| ≤ K * (1 / ε) := by
    rw [abs_mul, abs_mul, hneg, abs_of_nonneg a2]
    calc _ ≤ K * (1 / ε) * 1 := by gcongr
      _ = _ := mul_one _
  have hp2 : |Real.smoothTransition ((1 / 2 - t) / ε - 1) *
      (deriv Real.smoothTransition ((1 / 2 + t) / ε - 1) * (1 / ε))| ≤ K * (1 / ε) := by
    rw [abs_mul, abs_mul, abs_of_pos hεinv, abs_of_nonneg a1]
    calc _ ≤ 1 * (K * (1 / ε)) := by gcongr
      _ = _ := one_mul _
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ K * (1 / ε) + K * (1 / ε) := add_le_add hp1 hp2
    _ = 2 * K / ε := by ring

private theorem srh10_tsupport_sub {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    tsupport (fun x : Vec d ↦ ∏ i, srh10_cutF ε (x i)) ⊆
      Set.pi Set.univ fun _ ↦ Set.Icc (-(1 / 2 - ε)) (1 / 2 - ε) := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_set_pi fun _ _ ↦ isClosed_Icc)
  by_contra hxS
  apply hx
  rw [Set.mem_pi] at hxS
  push Not at hxS
  obtain ⟨i, -, hi⟩ := hxS
  refine Finset.prod_eq_zero (Finset.mem_univ i) (srh10_cutF_zero hε ?_)
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hi
  rcases hi with h | h
  · linarith [neg_le_abs (x i)]
  · linarith [le_abs_self (x i)]

/-- **Product cutoffs.** There is `B` such that for every `0 < ε < 1/4` some `ζ ∈ C_c^∞(D)`, `D = cube 0 0`,
has `0 ≤ ζ ≤ 1`, `ζ = 1` on `{∀ i, |x_i| ≤ 1/2 − 2ε}` and `|∂_j ζ| ≤ B/ε`. -/
theorem srh10_exists_cutoff (d : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ ζ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ cube (0 : Vec d) 0 ∧
      (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧ (∀ x, (∀ i, |x i| ≤ 1 / 2 - 2 * ε) → ζ x = 1) ∧
      ∀ x j, |fderiv ℝ ζ x (Pi.single j 1)| ≤ B / ε := by
  classical
  obtain ⟨K, hK⟩ := srh10_deriv_bound
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  refine ⟨2 * K, by positivity, fun ε hε hε4 ↦ ?_⟩
  refine ⟨fun x ↦ ∏ i, srh10_cutF ε (x i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_prod fun i _ ↦ (srh10_cutF_contDiff ε).comp (contDiff_apply ℝ ℝ i)
  · exact (isCompact_univ_pi (s := fun _ ↦ Set.Icc (-(1 / 2 - ε)) (1 / 2 - ε)) fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_tsupport _)
      (srh10_tsupport_sub hε)
  · intro x hx
    have := srh10_tsupport_sub hε hx
    rw [compare_mem_cube]
    intro i
    have h := Set.mem_univ_pi.1 this i
    simp only [Pi.zero_apply, sub_zero, zpow_zero]
    rw [abs_lt]
    constructor <;> linarith [h.1, h.2]
  · exact fun x ↦ ⟨Finset.prod_nonneg fun i _ ↦ (srh10_cutF_mem ε _).1,
      Finset.prod_le_one₀ (fun i _ ↦ (srh10_cutF_mem ε _).1) fun i _ ↦ (srh10_cutF_mem ε _).2⟩
  · exact fun x hx ↦ Finset.prod_eq_one fun i _ ↦ srh10_cutF_one hε (hx i)
  · intro x j
    have hd : ∀ i ∈ (Finset.univ : Finset (Fin d)), HasFDerivAt (fun y : Vec d ↦ srh10_cutF ε (y i))
        (deriv (srh10_cutF ε) (x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) x :=
      fun i _ ↦ HasDerivAt.comp_hasFDerivAt (f := fun f : Vec d ↦ f i) x
        ((((srh10_cutF_contDiff ε).differentiable (by simp)) (x i)).hasDerivAt)
        (hasFDerivAt_apply i x)
    rw [(HasFDerivAt.finsetProd hd).fderiv]
    simp only [sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, mul_one]
      rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (srh10_cutF_mem ε _).1)]
      calc _ ≤ 1 * (2 * K / ε) := by
            refine mul_le_mul (Finset.prod_le_one₀ (fun i _ ↦ (srh10_cutF_mem ε _).1) fun i _ ↦ (srh10_cutF_mem ε _).2) (srh10_cutF_deriv hK hε _) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    · intro i _ hij
      simp [hij]
    · simp

end

end IntermittentField
