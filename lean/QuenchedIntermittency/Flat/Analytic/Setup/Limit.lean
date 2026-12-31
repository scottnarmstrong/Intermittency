module

public import QuenchedIntermittency.Flat.Analytic.Setup.Operators
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Sequences

/-! # The limit operator `𝓡_0` (`07-flat.tex`, Proposition 9.2, Step 2)

A sequence of bounded linear maps `𝓡_k : X^d → X`, `X = h^{0,1/2}(D̄)`, whose values `𝓡_k g` lie in
a `C^{0,α}(D̄)`-ball (`α > 1/2`) of radius proportional to `‖g‖`, has a subsequence converging
pointwise in `X` to a bounded linear `𝓡_0`, which satisfies the same bounds
(`qiflatA_exists_subseq_limit`): the balls are compact in `X` (`qiholder_isCompact_little`), `X^d`
is separable (a diagonal argument as a sequentially compact countable product), and the limit
operator is bounded by the Banach–Steinhaus theorem. -/

public noncomputable section

open Filter Topology TopologicalSpace

namespace QuenchedIntermittency.Flat

variable {d : ℕ} {α : ℝ}

/-- An element of `h^{0,1/2}(D̄)` with `|u| ≤ M` and `|u x - u y| ≤ L dist x y ^ α`, `α ≥ 1/2`,
has norm at most `M + L`. -/
theorem qiflatA_norm_le_of_bounds (hα : 1 / 2 ≤ α) (u : qiLittleHolder d) {M L : ℝ}
    (hM0 : 0 ≤ M) (hL0 : 0 ≤ L) (hM : ∀ x, |u x| ≤ M)
    (hL : ∀ x y, |u x - u y| ≤ L * dist x y ^ α) : ‖u‖ ≤ M + L := by
  change ‖u.1‖ ≤ _
  rw [qiholder_norm_eq]
  exact add_le_add ((BoundedContinuousFunction.norm_le hM0).2 hM)
    (qiholder_seminorm_le hL0 (qiholder_cube_holder_mono (by norm_num) hα hL0 hL))

/-- The bounds `|𝓡 g| ≤ C ‖g‖`, `[𝓡 g]_α ≤ C ‖g‖` give `‖𝓡 g‖_X ≤ 2 C ‖g‖`. -/
theorem qiflatA_norm_apply_le (hα : 1 / 2 ≤ α) {C : ℝ} (hC : 0 ≤ C)
    {R : (Fin d → qiLittleHolder d) → qiLittleHolder d} {g : Fin d → qiLittleHolder d}
    (hM : ∀ x, |R g x| ≤ C * ‖g‖) (hL : ∀ x y, |R g x - R g y| ≤ C * ‖g‖ * dist x y ^ α) :
    ‖R g‖ ≤ 2 * C * ‖g‖ := by
  have := qiflatA_norm_le_of_bounds hα (R g) (mul_nonneg hC (norm_nonneg g))
    (mul_nonneg hC (norm_nonneg g)) hM hL
  linarith

/-- The operator norm of `𝓡` is at most `2 C`. -/
theorem qiflatA_opNorm_le (hα : 1 / 2 ≤ α) {C : ℝ} (hC : 0 ≤ C)
    (R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d)
    (hM : ∀ g x, |R g x| ≤ C * ‖g‖) (hL : ∀ g x y, |R g x - R g y| ≤ C * ‖g‖ * dist x y ^ α) :
    ‖R‖ ≤ 2 * C :=
  R.opNorm_le_bound (by positivity) fun g ↦ qiflatA_norm_apply_le hα hC (hM g) (hL g)

/-- `‖T_R(h)‖ ≤ 2 C (d + d²) ‖h‖` under the bounds of `qiflatA_opNorm_le` (`C_T = 2 C (d + d²)`). -/
theorem qiflatA_norm_T_le_of_bounds (hα : 1 / 2 ≤ α) {C : ℝ} (hC : 0 ≤ C)
    (R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d)
    (hM : ∀ g x, |R g x| ≤ C * ‖g‖) (hL : ∀ g x y, |R g x - R g y| ≤ C * ‖g‖ * dist x y ^ α)
    (h : SkewC2 d) : ‖qiflatA_T R h‖ ≤ 2 * C * (d + d * d) * ‖h‖ :=
  (qiflatA_norm_T_le R h).trans
    ((mul_le_mul_of_nonneg_right (qiflatA_opNorm_le hα hC R hM hL) (by positivity)).trans
      (mul_assoc _ _ _).symm.le)

/-- A linear map `X^d → X` with the bounds of `qiflatA_opNorm_le` is a continuous linear map. -/
@[expose] def qiflatA_mkCLM (hα : 1 / 2 ≤ α) {C : ℝ} (hC : 0 ≤ C)
    (R : (Fin d → qiLittleHolder d) →ₗ[ℝ] qiLittleHolder d)
    (hM : ∀ g x, |R g x| ≤ C * ‖g‖) (hL : ∀ g x y, |R g x - R g y| ≤ C * ‖g‖ * dist x y ^ α) :
    (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d :=
  R.mkContinuous (2 * C) fun g ↦ qiflatA_norm_apply_le hα hC (hM g) (hL g)


/-- **Step 2 of Proposition 9.2.** A sequence `𝓡_k : X^d →L X` with
`|𝓡_k g| ≤ C ‖g‖` and `|𝓡_k g x - 𝓡_k g y| ≤ C ‖g‖ dist x y ^ α`, `α > 1/2`, has a subsequence
converging pointwise in `X` to a bounded linear map `𝓡_0` satisfying the same bounds. -/
theorem qiflatA_exists_subseq_limit (hα : 1 / 2 < α) {C : ℝ} (hC : 0 ≤ C)
    (R : ℕ → (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d)
    (hM : ∀ k g x, |R k g x| ≤ C * ‖g‖)
    (hL : ∀ k g x y, |R k g x - R k g y| ≤ C * ‖g‖ * dist x y ^ α) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R₀ : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d,
      (∀ g, Tendsto (fun k ↦ R (φ k) g) atTop (𝓝 (R₀ g))) ∧ (∀ g x, |R₀ g x| ≤ C * ‖g‖) ∧
      ∀ g x y, |R₀ g x - R₀ g y| ≤ C * ‖g‖ * dist x y ^ α := by
  have hn : ∀ k g, ‖R k g‖ ≤ 2 * C * ‖g‖ := fun k g ↦
    qiflatA_norm_apply_le hα.le hC (hM k g) (hL k g)
  let D := denseSeq (Fin d → qiLittleHolder d)
  let K : ℕ → Set (qiLittleHolder d) := fun n ↦
    {u | (∀ x, |u x| ≤ C * ‖D n‖) ∧ ∀ x y, |u x - u y| ≤ C * ‖D n‖ * dist x y ^ α}
  have hK : ∀ n, IsCompact (K n) := fun n ↦ qiholder_isCompact_little hα _ _
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_univ_pi hK).tendsto_subseq
    (x := fun k n ↦ R k (D n)) fun k n _ ↦ ⟨hM k _, hL k _⟩
  have hD : ∀ n, Tendsto (fun k ↦ R (φ k) (D n)) atTop (𝓝 (a n)) := fun n ↦
    tendsto_pi_nhds.1 hlim n
  have hcauchy : ∀ g, CauchySeq fun k ↦ R (φ k) g := fun g ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨n, hn1⟩ := (denseRange_denseSeq (Fin d → qiLittleHolder d)).exists_dist_lt g
      (show 0 < ε / (8 * (C + 1)) by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hD n).cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    have e : ∀ m, dist (R (φ m) g) (R (φ m) (D n)) ≤ 2 * C * (ε / (8 * (C + 1))) := fun m ↦ by
      rw [dist_eq_norm, ← map_sub]
      refine (hn _ _).trans ?_
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hn1.le (by positivity)
    have h3 : 2 * C * (ε / (8 * (C + 1))) < ε / 4 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    calc dist (R (φ k) g) (R (φ l) g)
        ≤ dist (R (φ k) g) (R (φ k) (D n)) + dist (R (φ k) (D n)) (R (φ l) (D n)) +
          dist (R (φ l) (D n)) (R (φ l) g) := dist_triangle4 _ _ _ _
      _ < ε := by
        have := hN k hk l hl
        rw [dist_comm (R (φ l) (D n))]
        linarith [e k, e l]
  choose f hf using fun g ↦ cauchySeq_tendsto_of_complete (hcauchy g)
  have hT : Tendsto (fun k g ↦ R (φ k) g) atTop (𝓝 f) := tendsto_pi_nhds.2 hf
  have hev : ∀ x : qiholder_Dbar d, Continuous fun u : qiLittleHolder d ↦ u x := fun x ↦
    ((continuous_eval_const x).comp (qiholder_toBCF (K := qiholder_Dbar d)
      (α := 1 / 2)).continuous).comp continuous_subtype_val
  have ht : ∀ g x, Tendsto (fun k ↦ R (φ k) g x) atTop (𝓝 (f g x)) := fun g x ↦
    ((hev x).tendsto _).comp (hf g)
  refine ⟨φ, hφ, continuousLinearMapOfTendsto (fun k ↦ R (φ k)) hT, hf, fun g x ↦ ?_, fun g x y ↦ ?_⟩
  · exact le_of_tendsto ((ht g x).abs) (Eventually.of_forall fun k ↦ hM _ g x)
  · exact le_of_tendsto (((ht g x).sub (ht g y)).abs)
      (Eventually.of_forall fun k ↦ hL _ g x y)

end QuenchedIntermittency.Flat
