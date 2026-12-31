module

public import QuenchedIntermittency.Flat.Holder.Space
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Sequences

/-! # Interpolation and compactness in `C^{0,α}(K)` (`07-flat.tex`,
Proposition 9.2, Step 2)

On a compact metric space `K` the set of functions with `|u| ≤ M` and `|u x - u y| ≤ L dist x y ^ α`
is compact in `C(K)` for `α > 0`, and in `C^{0,β}(K)` for every `β < α`, by Arzelà–Ascoli and the
interpolation `[u]_β ≤ (2‖u‖_∞)^{1 - β/α} L^{β/α}`. -/

public section

open Filter Topology
open scoped BoundedContinuousFunction

namespace QuenchedIntermittency.Flat

variable {K : Type*} [MetricSpace K] {α β : ℝ}

/-- Interpolation: `[u]_β ≤ (2‖u‖_∞)^{1 - β/α} L^{β/α}` if `|u x - u y| ≤ L dist x y ^ α`. -/
theorem qiholder_seminorm_le_interp (hβ : 0 ≤ β) (hβα : β ≤ α) (hα : 0 < α)
    (u : qiHolderSpace K β) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x y, |u x - u y| ≤ L * dist x y ^ α) :
    qiholder_seminorm u ≤ (2 * ‖qiholder_toBCF u‖) ^ (1 - β / α) * L ^ (β / α) := by
  have h1 : β / α ≤ 1 := (div_le_one hα).2 hβα
  have h2 : 0 ≤ β / α := div_nonneg hβ hα.le
  refine qiholder_seminorm_le (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg hL0 _)) fun x y ↦ ?_
  have hsup : |u x - u y| ≤ 2 * ‖qiholder_toBCF u‖ := by
    have hx := (qiholder_toBCF u).norm_coe_le_norm x
    have hy := (qiholder_toBCF u).norm_coe_le_norm y
    rw [Real.norm_eq_abs] at hx hy
    linarith [abs_sub (u x) (u y)]
  have e : |u x - u y| = |u x - u y| ^ (1 - β / α) * |u x - u y| ^ (β / α) := by
    rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (sub_nonneg.2 h1) h2, sub_add_cancel,
      Real.rpow_one]
  calc |u x - u y|
      = |u x - u y| ^ (1 - β / α) * |u x - u y| ^ (β / α) := e
    _ ≤ (2 * ‖qiholder_toBCF u‖) ^ (1 - β / α) * (L * dist x y ^ α) ^ (β / α) :=
        mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hsup (sub_nonneg.2 h1))
          (Real.rpow_le_rpow (abs_nonneg _) (hL x y) h2) (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (by positivity) _)
    _ = (2 * ‖qiholder_toBCF u‖) ^ (1 - β / α) * L ^ (β / α) * dist x y ^ β := by
        rw [Real.mul_rpow hL0 (Real.rpow_nonneg dist_nonneg _), ← Real.rpow_mul dist_nonneg,
          mul_div_cancel₀ _ hα.ne', mul_assoc]

variable [CompactSpace K]

/-- Arzelà–Ascoli: bounded sets of `C^{0,α}(K)`, `α > 0`, are compact in `C(K)`. -/
theorem qiholder_isCompact_bcf (hα : 0 < α) (M L : ℝ) :
    IsCompact {f : K →ᵇ ℝ | (∀ x, |f x| ≤ M) ∧ ∀ x y, |f x - f y| ≤ L * dist x y ^ α} := by
  refine BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (-M) M) isCompact_Icc _ ?_ ?_ ?_
  · simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun x ↦ isClosed_le (continuous_eval_const x).abs continuous_const).inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_le
        ((continuous_eval_const x).sub (continuous_eval_const y)).abs continuous_const)
  · exact fun f x hf ↦ abs_le.1 (hf.1 x)
  · refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ L * r ^ α) ?_ _
      fun x y f ↦ f.2.2 x y
    have h := ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto).const_mul L
    simpa [Real.zero_rpow hα.ne'] using h

/-- Bounded sets of `C^{0,α}(K)` are compact in `C^{0,β}(K)` for `0 ≤ β < α`. -/
theorem qiholder_isCompact (hβ : 0 ≤ β) (hβα : β < α) (M L : ℝ) :
    IsCompact {u : qiHolderSpace K β |
      (∀ x, |u x| ≤ M) ∧ ∀ x y, |u x - u y| ≤ L * dist x y ^ α} := by
  have hα : 0 < α := hβ.trans_lt hβα
  refine IsSeqCompact.isCompact fun u hu ↦ ?_
  obtain ⟨f, hf, φ, hφ, hlim⟩ := (qiholder_isCompact_bcf (K := K) hα M L).isSeqCompact
    (x := fun n ↦ qiholder_toBCF (u n)) fun n ↦ hu n
  have hfβ : ∀ x y, |f x - f y| ≤
      max L 0 * Metric.diam (Set.univ : Set K) ^ (α - β) * dist x y ^ β := by
    intro x y
    have hd : dist x y ≤ Metric.diam (Set.univ : Set K) :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ y)
    have e : dist x y ^ α = dist x y ^ (α - β) * dist x y ^ β := by
      rw [← Real.rpow_add_of_nonneg dist_nonneg (sub_nonneg.2 hβα.le) hβ, sub_add_cancel]
    calc |f x - f y| ≤ L * dist x y ^ α := hf.2 x y
      _ ≤ max L 0 * dist x y ^ α :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _)
      _ = max L 0 * (dist x y ^ (α - β) * dist x y ^ β) := by rw [e]
      _ ≤ max L 0 * (Metric.diam (Set.univ : Set K) ^ (α - β) * dist x y ^ β) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow dist_nonneg hd (sub_nonneg.2 hβα.le))
            (Real.rpow_nonneg dist_nonneg _)) (le_max_right _ _)
      _ = _ := (mul_assoc _ _ _).symm
  refine ⟨qiholder_ofBCF f hfβ, hf, φ, hφ, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have h0 : Tendsto (fun n ↦ ‖qiholder_toBCF (u (φ n)) - f‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hlim
  have hθ : 0 < 1 - β / α := sub_pos.2 ((div_lt_one hα).2 hβα)
  have h1 : Tendsto (fun n ↦ ‖qiholder_toBCF (u (φ n)) - f‖ +
      (2 * ‖qiholder_toBCF (u (φ n)) - f‖) ^ (1 - β / α) * (2 * max L 0) ^ (β / α))
      atTop (𝓝 0) := by
    have h2 := ((h0.const_mul 2).rpow_const (Or.inr hθ.le)).mul_const ((2 * max L 0) ^ (β / α))
    rw [mul_zero, Real.zero_rpow hθ.ne', zero_mul] at h2
    simpa using h0.add h2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h1
  have e : qiholder_toBCF (u (φ n) - qiholder_ofBCF f hfβ) = qiholder_toBCF (u (φ n)) - f := by
    rw [map_sub, qiholder_toBCF_ofBCF]
  change ‖u (φ n) - qiholder_ofBCF f hfβ‖ ≤ _
  rw [qiholder_norm_eq, ← e]
  refine add_le_add le_rfl (qiholder_seminorm_le_interp hβ hβα.le hα _ (by positivity)
    fun x y ↦ ?_)
  have hu' := (hu (φ n)).2 x y
  have hf' := hf.2 x y
  have hm : L * dist x y ^ α ≤ max L 0 * dist x y ^ α :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _)
  rw [e]
  change |(u (φ n) x - f x) - (u (φ n) y - f y)| ≤ _
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  linarith

end QuenchedIntermittency.Flat
