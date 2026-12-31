module

public import IntermittentField.Inviscid.Bridge.Modulus
public import SpontaneousStochasticity.Endpoint.ScaleAlgebra
import IntermittentField.Inviscid.Sobolev.Modulus.Scale
import AnomalousScaling.Prelim.Measurability.Cutoff
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The modulus (10.36) of `χ'𝐤₀` (07:244)

`sections/07-inviscid.tex:244`: "the field `𝐤' ≔ χ'𝐤₀` satisfies [SS, (10.36)] by (e.inv.modulus)".
For `ω` in the regularity event and a `C¹` compactly supported cutoff `η` (e.g. `χ' ∈ 𝓓(V, ℝ)`),
`κ' x = η x • 𝐤₀(x)` on `ℝ^d = EuclideanSpace ℝ (Fin d)` is continuous and bounded, with
`‖κ' x - κ' y‖ ≤ A · endpointModulus γ l` whenever `‖x - y‖ ≤ 2^{-l}`: exactly the hypotheses of
`ivsob_commutator_zero`.

The proof splits `η(x)k(x) - η(y)k(y) = η(x)(k(x) - k(y)) + (η(x) - η(y))k(y)`, applies
`ivbridge_cutoff_modulus` on a ball containing the support of `η`, the entrywise bound
`abs_entry_le_matrixOperatorNorm`, and `ivsob_log_modulus_le_dyadic`.
-/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Homogenization Homogenization.Book.Ch02 SpontaneousStochasticity
  SpontaneousStochasticity.Endpoint
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

/-- **(10.36) for `χ'𝐤₀`**: for `ω` in the regularity event and `η ∈ C¹_c`, the field
`κ' x = η x • 𝐤₀(x)` is continuous, bounded by `B`, and
`‖κ' x - κ' y‖ ≤ A · endpointModulus γ l` whenever `‖x - y‖ ≤ 2^{-l}`. Application:
`ivsob_commutator_zero hγ hγ' κ' hcont A B hA hB hbound hmod u hu χ C hC hχ`. -/
theorem ivsob_cutoff_modulus {d : ℕ} (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M) {η : Vec d → ℝ} (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      let κ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
        fun x ↦ η (WithLp.ofLp x) • coeffField 0 0 ω (WithLp.ofLp x)
      Continuous κ ∧ (∀ x, ‖κ x‖ ≤ B) ∧
      ∀ (l : ℕ) (x y : EuclideanSpace ℝ (Fin d)), ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ l →
        ‖κ x - κ y‖ ≤ A * endpointModulus M.gamma l := by
  have hvn : ∀ x : EuclideanSpace ℝ (Fin d), vecNorm (WithLp.ofLp x) = ‖x‖ := fun x ↦ by
    simp [vecNorm]
  have hvn' : ∀ x y : EuclideanSpace ℝ (Fin d), vecNorm (WithLp.ofLp x - WithLp.ofLp y) = ‖x - y‖ :=
    fun x y ↦ by simp [vecNorm]
  have hγ0 := hγ.1
  set k : EuclideanSpace ℝ (Fin d) → Mat d := fun x ↦ coeffField 0 0 ω (WithLp.ofLp x) with hkdef
  have hk : Continuous k := (continuous_coeffField (d := d) 0 0 ω).comp (PiLp.continuous_ofLp 2 _)
  obtain ⟨B0, hB0⟩ := hηc.exists_bound_of_continuous hη.continuous
  obtain ⟨Lη, hLη⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hηc hη one_ne_zero
  obtain ⟨R₀, hR₀⟩ := hηc.isCompact.exists_bound_of_continuousOn
    (f := fun z : Vec d ↦ vecNorm z) ((PiLp.continuous_toLp 2 _).norm.continuousOn)
  set R := max R₀ 0 + 2 with hR
  have hR1 : 1 ≤ R := by have := le_max_right R₀ 0; linarith
  have hsupp (x : EuclideanSpace ℝ (Fin d)) (hx : η (WithLp.ofLp x) ≠ 0) : ‖x‖ ≤ R - 2 := by
    have := hR₀ _ (subset_tsupport η (Function.mem_support.2 hx))
    rw [Real.norm_eq_abs, abs_of_nonneg (vecNorm_nonneg _), hvn] at this
    linarith [le_max_left R₀ 0]
  obtain ⟨Kb, hKb⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
    (f := fun x ↦ ∑ i : Fin d, ∑ j : Fin d, |k x i j|)
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (hk.matrix_elem i j).abs).continuousOn
  have hentry {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) (i j : Fin d) : |k x i j| ≤ Kb := by
    have h1 := hKb x (by simpa using hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    exact le_trans (le_trans (Finset.single_le_sum (f := fun j ↦ |k x i j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun i ↦ ∑ j : Fin d, |k x i j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))) h1
  have hB00 : 0 ≤ B0 := (norm_nonneg _).trans (hB0 0)
  have hK0 : 0 ≤ Kb := (norm_nonneg _).trans (hKb 0 (by simp; linarith))
  obtain ⟨C, hC, hmod⟩ := ivbridge_cutoff_modulus M hγ hω R hR1
  set c : ℝ := 1 + 1 / M.gamma with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hLη0 : 0 ≤ (Lη : ℝ) := Lη.coe_nonneg
  refine ⟨B0 * C * c + Lη * Kb, B0 * Kb, by positivity, by positivity, ?_⟩
  intro κ
  have hκ : ∀ z i j, κ z i j = η (WithLp.ofLp z) * k z i j := fun _ _ _ ↦ rfl
  refine ⟨continuous_matrix fun i j ↦ ?_, fun x ↦ ?_, fun l x y hxy ↦ ?_⟩
  · simp only [hκ]
    exact (hη.continuous.comp (PiLp.continuous_ofLp 2 _)).mul (hk.matrix_elem i j)
  · refine (Matrix.norm_le_iff (by positivity)).2 fun i j ↦ ?_
    rw [hκ, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hx : η (WithLp.ofLp x) = 0
    · simp [hx]; positivity
    · exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (hB0 _)) (hentry (by linarith [hsupp x hx]) i j)
        (abs_nonneg _) hB00
  · have hem : (2 : ℝ)⁻¹ ^ l ≤ endpointModulus M.gamma l := by
      have h1 : (2 : ℝ)⁻¹ ^ l = (2 : ℝ) ^ (-(l : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
      have h2 : (2 : ℝ) ^ (-(l : ℝ)) ≤ (2 : ℝ) ^ (-M.gamma * (l : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [hγ.2, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
      have h3 : 1 ≤ Real.sqrt (1 + (l : ℝ)) := by
        rw [Real.one_le_sqrt]; linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
      unfold endpointModulus
      calc _ ≤ (2 : ℝ) ^ (-M.gamma * (l : ℝ)) := h1 ▸ h2
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h3
    have hem0 : 0 ≤ endpointModulus M.gamma l := by unfold endpointModulus; positivity
    have hA0 : 0 ≤ B0 * C * c + Lη * Kb := by positivity
    refine (Matrix.norm_le_iff (by positivity)).2 fun i j ↦ ?_
    rw [Matrix.sub_apply, hκ, hκ]
    rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hpos
    · have : x = y := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
      subst this; simp only [sub_self, norm_zero]; positivity
    have hr1 : ‖x - y‖ ≤ 1 := hxy.trans (pow_le_one₀ (by norm_num) (by norm_num))
    by_cases hz : η (WithLp.ofLp x) = 0 ∧ η (WithLp.ofLp y) = 0
    · simp [hz.1, hz.2]; positivity
    have t1 : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by simpa using norm_add_le y (x - y)
    have t2 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      simpa [norm_sub_rev x y] using norm_add_le x (y - x)
    have hnear : ‖x‖ ≤ R ∧ ‖y‖ ≤ R := by
      rcases not_and_or.1 hz with h | h
      · have := hsupp x h; constructor <;> linarith
      · have := hsupp y h; constructor <;> linarith
    have hm := hmod 0 (WithLp.ofLp x) (WithLp.ofLp y) (by rw [hvn]; exact hnear.1)
      (by rw [hvn]; exact hnear.2) (by rw [hvn']; exact hpos) (by rw [hvn']; exact hr1)
    simp only [hvn'] at hm
    have hent : |k x i j - k y i j| ≤ C * (c * endpointModulus M.gamma l) :=
      calc _ ≤ _ := (abs_entry_le_matrixOperatorNorm _ i j).trans hm
        _ = C * (‖x - y‖ ^ M.gamma * Real.sqrt (1 + |Real.log ‖x - y‖|)) := by ring
        _ ≤ C * (c * endpointModulus M.gamma l) := mul_le_mul_of_nonneg_left
          (ivsob_log_modulus_le_dyadic hγ0 l hpos hxy) hC
    have hη1 : |η (WithLp.ofLp x) - η (WithLp.ofLp y)| ≤ Lη * ‖x - y‖ := by
      have := hLη.dist_le_mul (WithLp.ofLp x) (WithLp.ofLp y)
      rw [Real.dist_eq] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ hLη0)
      rw [dist_eq_norm, ← hvn']
      exact ShellField.norm_vec_le_vecNorm _
    have hky := hentry hnear.2 i j
    have hηx : |η (WithLp.ofLp x)| ≤ B0 := (Real.norm_eq_abs _).symm.trans_le (hB0 _)
    rw [Real.norm_eq_abs]
    calc |η (WithLp.ofLp x) * k x i j - η (WithLp.ofLp y) * k y i j|
        = |η (WithLp.ofLp x) * (k x i j - k y i j) +
            (η (WithLp.ofLp x) - η (WithLp.ofLp y)) * k y i j| := by congr 1; ring
      _ ≤ |η (WithLp.ofLp x)| * |k x i j - k y i j| +
            |η (WithLp.ofLp x) - η (WithLp.ofLp y)| * |k y i j| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ B0 * (C * (c * endpointModulus M.gamma l)) + (Lη * endpointModulus M.gamma l) * Kb :=
          add_le_add (mul_le_mul hηx hent (abs_nonneg _) hB00)
            (mul_le_mul (hη1.trans (mul_le_mul_of_nonneg_left (hxy.trans hem) hLη0)) hky
              (abs_nonneg _) (by positivity))
      _ = _ := by ring

end IntermittentField
