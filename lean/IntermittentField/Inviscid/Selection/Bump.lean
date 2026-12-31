module

public import SpontaneousStochasticity.PairingScaling.Normalize

/-!
# Smooth bumps with controlled gradient (07:96, Step 3)

The one-dimensional bump `ψ(s) = ζ(3s+1) - ζ(3s)` (`ζ` the smooth step), supported in `|s| < 1/3`, whose
translates by `m/3` add up to `1`; and the bound for the gradient of products of functions `g(a x_l + b)`.
-/

public section

open Homogenization

namespace IntermittentField

/-- `ψ(s) = ζ(3s+1) - ζ(3s)`: a bump supported in `|s| < 1/3`. -/
@[expose] noncomputable def ivselA_psi (s : ℝ) : ℝ :=
  Real.smoothTransition (3 * s + 1) - Real.smoothTransition (3 * s)

theorem ivselA_psi_nonneg (s : ℝ) : 0 ≤ ivselA_psi s :=
  sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))


theorem ivselA_psi_abs_lt {s : ℝ} (h : ivselA_psi s ≠ 0) : |s| < 1 / 3 := by
  by_contra hs
  rw [not_lt] at hs
  apply h
  unfold ivselA_psi
  rcases le_abs'.1 hs with h1 | h1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith)]
    simp

/-- The translates `ψ(s - (m - N)/3)`, `0 ≤ m ≤ 2N`, add up to `1` for `|s| ≤ N/3`. -/
theorem ivselA_psi_sum (N : ℕ) {s : ℝ} (hs : |s| ≤ N / 3) :
    ∑ m ∈ Finset.range (2 * N + 1), ivselA_psi (s - ((m : ℝ) - N) / 3) = 1 := by
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have h := Finset.sum_range_sub' (fun m : ℕ ↦ Real.smoothTransition (3 * s + N + 1 - m)) (2 * N + 1)
  have e : ∀ m : ℕ, ivselA_psi (s - ((m : ℝ) - N) / 3) =
      Real.smoothTransition (3 * s + N + 1 - m) - Real.smoothTransition (3 * s + N + 1 - ((m + 1 : ℕ) : ℝ)) :=
    fun m ↦ by
      unfold ivselA_psi
      push_cast
      congr 2 <;> ring
  simp_rw [e]
  rw [h]
  rw [Real.smoothTransition.one_of_one_le (by push_cast; linarith),
    Real.smoothTransition.zero_of_nonpos (by push_cast; linarith)]
  simp

/-- The smooth step has a bounded derivative. -/
theorem ivselA_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ s, |deriv Real.smoothTransition s| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := deriv Real.smoothTransition) hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun s ↦ ?_⟩
  by_cases h0 : s < 0
  · have : deriv Real.smoothTransition s = 0 := by
      have : Real.smoothTransition =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h0] with t ht
        exact Real.smoothTransition.zero_of_nonpos ht.le
      rw [this.deriv_eq]; simp
    simp [this]
  by_cases h1 : 1 < s
  · have : deriv Real.smoothTransition s = 0 := by
      have : Real.smoothTransition =ᶠ[nhds s] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h1] with t ht
        exact Real.smoothTransition.one_of_one_le ht.le
      rw [this.deriv_eq]; simp
    simp [this]
  · exact (by simpa using hM s ⟨not_lt.1 h0, not_lt.1 h1⟩ : |deriv Real.smoothTransition s| ≤ M).trans
      (le_max_left _ _)

variable {d : ℕ}

/-- `F` is `C¹`, bounded by `1` in absolute value, and its partial derivatives are at most `L`. -/
@[expose] def ivselA_IsBump (L : ℝ) (F : Vec d → ℝ) : Prop :=
  0 ≤ L ∧ ContDiff ℝ 1 F ∧ (∀ x, |F x| ≤ 1) ∧ ∀ x i, |fderiv ℝ F x (basisVec i)| ≤ L

/-- A smooth function of a coordinate, `g (a x_l + b)`, with `|g| ≤ 1` and `|g'| ≤ M`. -/
theorem ivselA_isBump_comp {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hg1 : ∀ s, |g s| ≤ 1) {M : ℝ}
    (hM : ∀ s, |deriv g s| ≤ M) (l : Fin d) (a b : ℝ) :
    ivselA_IsBump (|a| * M) (fun x : Vec d ↦ g (a * x l + b)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hh : ∀ x : Vec d, HasFDerivAt (fun x : Vec d ↦ a * x l + b)
      (a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) l) x := fun x ↦
    ((hasFDerivAt_apply l x).const_mul a).add_const b
  refine ⟨by positivity, hg.comp ((contDiff_const.mul (contDiff_apply ℝ ℝ l)).add contDiff_const),
    fun x ↦ hg1 _, fun x i ↦ ?_⟩
  have hd := (hg.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x (hh x)
  change HasFDerivAt (fun x : Vec d ↦ g (a * x l + b)) _ x at hd
  rw [hd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, basisVec]
  rw [abs_mul, abs_mul]
  have : |(Pi.single i (1 : ℝ) : Vec d) l| ≤ 1 := by
    by_cases h : l = i <;> simp [h]
  calc _ ≤ M * (|a| * 1) := by gcongr; exact hM _
    _ = _ := by ring

/-- Products of bumps. -/
theorem ivselA_isBump_mul {L L' : ℝ} {F G : Vec d → ℝ} (hF : ivselA_IsBump L F) (hG : ivselA_IsBump L' G) :
    ivselA_IsBump (L + L') (fun x ↦ F x * G x) := by
  obtain ⟨hL, hF1, hF2, hF3⟩ := hF
  obtain ⟨hL', hG1, hG2, hG3⟩ := hG
  refine ⟨add_nonneg hL hL', hF1.mul hG1, fun x ↦ ?_, fun x i ↦ ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (hF2 x) (hG2 x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · have hd := (hF1.differentiable one_ne_zero x).hasFDerivAt.mul (hG1.differentiable one_ne_zero x).hasFDerivAt
    change HasFDerivAt (fun x ↦ F x * G x) _ x at hd
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    calc |F x * fderiv ℝ G x (basisVec i) + G x * fderiv ℝ F x (basisVec i)|
        ≤ |F x| * |fderiv ℝ G x (basisVec i)| + |G x| * |fderiv ℝ F x (basisVec i)| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ 1 * L' + 1 * L := add_le_add (mul_le_mul (hF2 x) (hG3 x i) (abs_nonneg _) zero_le_one)
          (mul_le_mul (hG2 x) (hF3 x i) (abs_nonneg _) zero_le_one)
      _ = L + L' := by ring

/-- Finite products of bumps. -/
theorem ivselA_isBump_prod {ι : Type*} {L : ℝ} (s : Finset ι) {F : ι → Vec d → ℝ}
    (hF : ∀ m ∈ s, ivselA_IsBump L (F m)) :
    ivselA_IsBump (s.card * L) (fun x ↦ ∏ m ∈ s, F m x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, contDiff_const, fun x ↦ by simp, fun x i ↦ by simp⟩
  | insert a s ha ih =>
    have := ivselA_isBump_mul (hF a (Finset.mem_insert_self _ _))
      (ih fun m hm ↦ hF m (Finset.mem_insert_of_mem hm))
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    convert this using 1
    push_cast; ring

/-- A difference of two functions with values in `[0, 1]`. -/
theorem ivselA_isBump_sub {L L' : ℝ} {F G : Vec d → ℝ} (hF : ivselA_IsBump L F) (hG : ivselA_IsBump L' G)
    (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x) (hF1 : ∀ x, F x ≤ 1) (hG1 : ∀ x, G x ≤ 1) :
    ivselA_IsBump (L + L') (fun x ↦ F x - G x) := by
  obtain ⟨hL, hF', -, hF3⟩ := hF
  obtain ⟨hL', hG', -, hG3⟩ := hG
  refine ⟨add_nonneg hL hL', hF'.sub hG', fun x ↦ ?_, fun x i ↦ ?_⟩
  · rw [abs_le]; constructor <;> linarith [hF0 x, hG0 x, hF1 x, hG1 x]
  · have hd := (hF'.differentiable one_ne_zero x).hasFDerivAt.sub (hG'.differentiable one_ne_zero x).hasFDerivAt
    change HasFDerivAt (fun x ↦ F x - G x) _ x at hd
    rw [hd.fderiv]
    simp only [sub_apply]
    exact (abs_sub _ _).trans (add_le_add (hF3 x i) (hG3 x i))

end IntermittentField
