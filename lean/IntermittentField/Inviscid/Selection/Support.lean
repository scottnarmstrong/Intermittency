module

public import IntermittentField.Inviscid.Selection.Chi
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Prelim.Shared.Subdivision
import AnomalousScaling.Prelim.HomogDet.Transport

/-!
# Support, bounds and the index set of the cells `χ_{j,k}` (07:96, Step 3)
-/

public section

open MeasureTheory AnomalousScaling Homogenization Set Filter

namespace IntermittentField

variable {d : ℕ}

/-- `3^{-j} 3^j = 1`. -/
theorem ivselA_zpow_mul (j : ℕ) : (3 : ℝ) ^ (-(j : ℤ)) * 3 ^ j = 1 := by
  rw [zpow_neg, zpow_natCast]
  exact inv_mul_cancel₀ (by positivity)

/-- `3^{-(j+1)} 3^{j+1} = 1`. -/
theorem ivselA_zpow_succ (j : ℕ) : (3 : ℝ) ^ (-((j : ℤ) + 1)) * 3 ^ (j + 1) = 1 := by
  have := ivselA_zpow_mul (j + 1)
  push_cast at this
  exact this

/-- If `χ_{j,k}(x) ≠ 0` then `|3^{j+1}(x_i - z_i)| < 1/3` for all `i`. -/
theorem ivselA_chi_ne_zero {j : ℕ} {k : Fin d → ℕ} {x : Vec d} (h : ivselA_chi j k x ≠ 0) (i : Fin d) :
    |(3 : ℝ) ^ (j + 1) * (x i - ivselA_center j k i)| < 1 / 3 :=
  ivselA_psi_abs_lt (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) i (Finset.mem_univ i))

/-- On `D`, `χ_{j,k} ≠ 0` forces `φ_{j+1} ≠ 0` and `φ_j ≠ 1`. -/
theorem ivselA_chi_ne_zero_phi [NeZero d] {j : ℕ} {k : Fin d → ℕ} {x : Vec d} (hx : ∀ i, |x i| < 1 / 2)
    (h : ivselA_chi j k x ≠ 0) : ivselA_phi (j + 1) x ≠ 0 ∧ ivselA_phi j x ≠ 1 := by
  have h1 : ivselA_phi (j + 1) x - ivselA_phi j x ≠ 0 := left_ne_zero_of_mul h
  have h2 := ivselA_phi_mono hx j
  have h3 := ivselA_phi_nonneg j x
  have h4 := ivselA_phi_le_one (j + 1) x
  constructor
  · intro h0
    apply h1
    rw [h0]
    linarith
  · intro h0
    apply h1
    rw [h0]
    linarith

private theorem ivselA_tsupport_sub {j : ℕ} {k : Fin d → ℕ} :
    tsupport (ivselA_chi j k) ⊆ Set.pi Set.univ fun i ↦ Set.Icc (ivselA_center j k i - ((3 : ℝ) ^ (j + 2))⁻¹)
      (ivselA_center j k i + ((3 : ℝ) ^ (j + 2))⁻¹) := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_set_pi fun i _ ↦ isClosed_Icc)
  intro i _
  have := ivselA_chi_ne_zero (Function.mem_support.1 hx) i
  have hT : (0 : ℝ) < 3 ^ (j + 1) := by positivity
  have h3 : ((3 : ℝ) ^ (j + 2))⁻¹ = (3 * 3 ^ (j + 1))⁻¹ := by rw [pow_succ]; ring_nf
  rw [abs_mul, abs_of_pos hT] at this
  have h4 : |x i - ivselA_center j k i| ≤ ((3 : ℝ) ^ (j + 2))⁻¹ := by
    rw [h3, ← one_div, le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨h5, h6⟩ := abs_le.1 h4
  exact ⟨by linarith, by linarith⟩

/-- `χ_{j,k}` is `C¹`. -/
theorem ivselA_chi_contDiff (j : ℕ) (k : Fin d → ℕ) : ContDiff ℝ 1 (ivselA_chi j k) := by
  obtain ⟨M, -, hM⟩ := ivselA_deriv_bound
  exact (ivselA_chi_bump hM j k).2.1

/-- `χ_{j,k}` has compact support. -/
theorem ivselA_chi_hasCompactSupport (j : ℕ) (k : Fin d → ℕ) : HasCompactSupport (ivselA_chi j k) :=
  IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) isClosed_closure ivselA_tsupport_sub

/-- The support of `χ_{j,k}` lies in the cube of side `3^{-(j+1)}` about the centre. -/
theorem ivselA_chi_tsupport (j : ℕ) (k : Fin d → ℕ) :
    tsupport (ivselA_chi j k) ⊆ cube (ivselA_center j k) (-((j : ℤ) + 1)) := by
  intro x hx
  have := ivselA_tsupport_sub hx
  rw [Root.rootNear_mem_cube_iff]
  intro i
  obtain ⟨h1, h2⟩ := this i (Set.mem_univ i)
  have h3 : ((3 : ℝ) ^ (j + 2))⁻¹ < (3 : ℝ) ^ (-((j : ℤ) + 1)) / 2 := by
    have := ivselA_zpow_succ j
    have h4 : (0 : ℝ) < 3 ^ (-((j : ℤ) + 1)) := by positivity
    have h5 : (0 : ℝ) < 3 ^ (j + 1) := by positivity
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
    rw [pow_succ]
    nlinarith
  rw [abs_lt]
  constructor <;> linarith

private theorem ivselA_euclideanNorm_le {L : ℝ} (hL : 0 ≤ L) {v : Vec d} (h : ∀ i, |v i| ≤ L) :
    euclideanNorm v ≤ d * L := by
  unfold euclideanNorm
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : vecNormSq v ≤ ∑ _i : Fin d, L ^ 2 := by
    unfold vecNormSq vecDot
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [h i, abs_nonneg (v i), sq_abs (v i)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  refine h1.trans ?_
  have : (d : ℝ) ≤ d ^ 2 := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ d := Nat.one_le_cast.2 h0
      nlinarith
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right this (sq_nonneg L)

/-- The test-function size of `χ_{j,k}` at scale `3^{-(j+1)}` is bounded by a constant `C(d)`. -/
theorem ivselA_chi_testSize (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (k : Fin d → ℕ),
    SpontaneousStochasticity.PairingScaling.pairingTestSize (-((j : ℤ) + 1)) (ivselA_chi j k) ≤
      ENNReal.ofReal C := by
  obtain ⟨M, hM0, hM⟩ := ivselA_deriv_bound
  refine ⟨1 + 20 * d ^ 2 * M, by positivity, fun j k ↦ ?_⟩
  obtain ⟨hL, -, h1, h2⟩ := ivselA_chi_bump hM j k
  unfold SpontaneousStochasticity.PairingScaling.pairingTestSize
  have e1 : ∀ x : Vec d, ENNReal.ofReal |ivselA_chi j k x| ≤ ENNReal.ofReal 1 := fun x ↦
    ENNReal.ofReal_le_ofReal (h1 x)
  have e2 : ∀ x : Vec d, ENNReal.ofReal (euclideanNorm (fun i ↦ fderiv ℝ (ivselA_chi j k) x (basisVec i))) ≤
      ENNReal.ofReal (d * (20 * d * M * 3 ^ j)) := fun x ↦
    ENNReal.ofReal_le_ofReal (ivselA_euclideanNorm_le hL (h2 x))
  have e3 : (3 : ℝ) ^ (-((j : ℤ) + 1)) * (d * (20 * d * M * 3 ^ j)) ≤ 20 * d ^ 2 * M := by
    have := ivselA_zpow_succ j
    have h5 : (0 : ℝ) < 3 ^ (-((j : ℤ) + 1)) := by positivity
    have h6 : (3 : ℝ) ^ (-((j : ℤ) + 1)) * 3 ^ j * 3 = 1 := by rw [← this, pow_succ]; ring
    have h7 : 0 ≤ (20 * d ^ 2 * M : ℝ) := by positivity
    nlinarith
  calc _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal ((3 : ℝ) ^ (-((j : ℤ) + 1))) *
        ENNReal.ofReal (d * (20 * d * M * 3 ^ j)) :=
        add_le_add (iSup_le e1) (mul_le_mul_right (iSup_le e2) _)
    _ = ENNReal.ofReal (1 + (3 : ℝ) ^ (-((j : ℤ) + 1)) * (d * (20 * d * M * 3 ^ j))) := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul (p := (3 : ℝ) ^ (-((j : ℤ) + 1))) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

end IntermittentField
