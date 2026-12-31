module

public import IntermittentField.Inviscid.Selection.Bump

/-!
# The boundary cutoffs `φ_j` (07:96, Step 3)

`φ_j(x) = ∏_F ζ(3^j d_F(x))` over the faces `F` of `D = □_0`, with `ζ = 0` on `(-∞, 6]` and `ζ = 1` on `[10, ∞)`.
Then `φ_0 = 0` on `D`, `φ_j ↑ 1`, and `φ_j - φ_{j-1} ≥ 0` is supported where the distance to `∂D` is in
`[6·3^{-j}, 30·3^{-j}]`.
-/

public section

open Homogenization Filter Topology

namespace IntermittentField

variable {d : ℕ}

/-- The two factors of the face cutoff at the coordinate `x_i`, at level `j`. -/
@[expose] noncomputable def ivselA_phi (j : ℕ) (x : Vec d) : ℝ :=
  ∏ i, (Real.smoothTransition (((3 : ℝ) ^ j * (1 / 2 - x i) - 6) / 4) *
    Real.smoothTransition (((3 : ℝ) ^ j * (1 / 2 + x i) - 6) / 4))

theorem ivselA_phi_nonneg (j : ℕ) (x : Vec d) : 0 ≤ ivselA_phi j x :=
  Finset.prod_nonneg fun _ _ ↦ mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem ivselA_phi_le_one (j : ℕ) (x : Vec d) : ivselA_phi j x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    fun _ _ ↦ (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- `φ_0 = 0` on `D`. -/
theorem ivselA_phi_zero [NeZero d] {x : Vec d} (hx : ∀ i, |x i| < 1 / 2) : ivselA_phi 0 x = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) ?_
  have := abs_lt.1 (hx ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)
  rw [Real.smoothTransition.zero_of_nonpos (by simp only [pow_zero]; linarith [this.1, this.2]), zero_mul]

/-- On `D`, `φ_{j-1} ≤ φ_j`. -/
theorem ivselA_phi_mono {x : Vec d} (hx : ∀ i, |x i| < 1 / 2) (j : ℕ) :
    ivselA_phi j x ≤ ivselA_phi (j + 1) x := by
  refine Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _)) fun i _ ↦ ?_
  have h := abs_lt.1 (hx i)
  have h3 : (3 : ℝ) ^ j ≤ 3 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine mul_le_mul (Real.smoothTransition.monotone ?_) (Real.smoothTransition.monotone ?_)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · have : (3 : ℝ) ^ j * (1 / 2 - x i) ≤ 3 ^ (j + 1) * (1 / 2 - x i) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    linarith
  · have : (3 : ℝ) ^ j * (1 / 2 + x i) ≤ 3 ^ (j + 1) * (1 / 2 + x i) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    linarith

/-- If `φ_j(x) ≠ 0` then `x` is at distance `> 6·3^{-j}` from every face. -/
theorem ivselA_phi_ne_zero {j : ℕ} {x : Vec d} (h : ivselA_phi j x ≠ 0) (i : Fin d) :
    6 < (3 : ℝ) ^ j * (1 / 2 - x i) ∧ 6 < (3 : ℝ) ^ j * (1 / 2 + x i) := by
  have hi := Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hi
  rw [Ne, Real.smoothTransition.zero_iff_nonpos, not_le] at h1 h2
  constructor <;> linarith

/-- If `φ_j(x) ≠ 1` then `x` is at distance `< 30·3^{-j}` of some face. -/
theorem ivselA_phi_ne_one {j : ℕ} {x : Vec d} (h : ivselA_phi j x ≠ 1) :
    ∃ i, (3 : ℝ) ^ j * (1 / 2 - x i) < 10 ∨ (3 : ℝ) ^ j * (1 / 2 + x i) < 10 := by
  by_contra hcon
  push Not at hcon
  apply h
  refine Finset.prod_eq_one fun i _ ↦ ?_
  obtain ⟨h1, h2⟩ := hcon i
  rw [(Real.smoothTransition.eq_one_iff_one_le).2 (by linarith), (Real.smoothTransition.eq_one_iff_one_le).2 (by linarith),
    one_mul]

/-- `φ_J(x) → 1` for `x ∈ D`. -/
theorem ivselA_phi_tendsto {x : Vec d} (hx : ∀ i, |x i| < 1 / 2) :
    Tendsto (fun J : ℕ ↦ ivselA_phi J x) atTop (𝓝 1) := by
  have hev : ∀ᶠ J : ℕ in atTop, ivselA_phi J x = 1 := by
    have h3 : Tendsto (fun J : ℕ ↦ (3 : ℝ) ^ J) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hc : ∀ i : Fin d, ∀ᶠ J : ℕ in atTop, 10 ≤ (3 : ℝ) ^ J * (1 / 2 - x i) ∧ 10 ≤ (3 : ℝ) ^ J * (1 / 2 + x i) := by
      intro i
      have h := abs_lt.1 (hx i)
      have a1 := (h3.atTop_mul_const (by linarith : 0 < 1 / 2 - x i)).eventually_ge_atTop 10
      have a2 := (h3.atTop_mul_const (by linarith : 0 < 1 / 2 + x i)).eventually_ge_atTop 10
      filter_upwards [a1, a2] with J h1 h2 using ⟨h1, h2⟩
    filter_upwards [Filter.eventually_all.2 hc] with J hJ
    refine Finset.prod_eq_one fun i _ ↦ ?_
    obtain ⟨h1, h2⟩ := hJ i
    rw [(Real.smoothTransition.eq_one_iff_one_le).2 (by linarith), (Real.smoothTransition.eq_one_iff_one_le).2 (by linarith),
      one_mul]
  exact tendsto_const_nhds.congr' (hev.mono fun J hJ ↦ hJ.symm)

end IntermittentField
