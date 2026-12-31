module

public import AnomalousScaling.Fresh.Shell.Matrix
import QuenchedIntermittency.Separation.Direction.Dual
import AnomalousScaling.Fresh.Cov.CubeMoments

/-! # The deterministic pairings of the one-shell matrix (`08-separation.tex:46-50`)

For a shell field `j`, a bounded open `U`, a measurable `S ⊆ U` and `i, m`, the pairing of
`1_S e_i` with `∇F(U, 0, j e_m; I)` is `∫_S Ψ_U(x)_{im}`; and the pairing of any `h ∈ L²(U; ℝ^d)` with it
is `∫_U ∑_k j_{km} (T h)_k`, `T h = ∇F(U, 0, h; I)`. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form AnomalousScaling AnomalousScaling.Fresh
open Algsuperdiff.Frozen.Assumptions
open scoped RealInnerProductSpace

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d] {U : Set (Vec d)}

/-- The field `1_S e_i` as an element of `L²(U; ℝ^d)`. -/
theorem qidir_exists_indicator_field (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    {S : Set (Vec d)} (hS : MeasurableSet S) (hSU : S ⊆ U) (i : Fin d) :
    ∃ h : HilbertVectorL2 U, ∀ (j : ShellField d) (m : Fin d),
      ⟪h, oneShellGrad hU j (Pi.single m 1)⟫ = ∫ x in S, oneShellMatrix hU j x i m := by
  classical
  let ψ : Vec d → Vec d := fun x ↦ Pi.single i (S.indicator (fun _ ↦ (1 : ℝ)) x)
  have hψ : MemVectorL2 U ψ := by
    have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
    refine MemLp.of_bound ?_ 1 (.of_forall fun x ↦ ?_)
    · refine Measurable.aestronglyMeasurable (measurable_pi_iff.2 fun k ↦ ?_)
      by_cases hk : k = i
      · subst hk
        have hind : Measurable (S.indicator (fun _ : Vec d ↦ (1 : ℝ))) := measurable_const.indicator hS
        simpa [ψ] using hind
      · simp [ψ, hk]
    · refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2 fun k ↦ ?_
      by_cases hk : k = i
      · subst hk
        by_cases hx : x ∈ S <;> simp [ψ, hx]
      · simp [ψ, hk]
  refine ⟨toHilbertVectorL2OfVecField hψ, fun j m ↦ ?_⟩
  rw [L2.inner_def, ← Set.inter_eq_right.2 hSU, ← setIntegral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toHilbertVectorL2OfVecField hψ, oneShellMatrix_mulVec_ae hU j (Pi.single m 1)]
    with x h1 h2
  rw [h1, HilbertVec.inner_def, hilbertifyVecField, HilbertVec.toVec_ofVec, ← h2, vecDot]
  rw [Finset.sum_eq_single i]
  · have : matVecMul (oneShellMatrix hU j x) (Pi.single m 1) i = oneShellMatrix hU j x i m := by
      change (oneShellMatrix hU j x).mulVec (Pi.single m 1) i = _
      rw [Matrix.mulVec_single_one]
      rfl
    rw [this]
    by_cases hx : x ∈ S <;> simp [ψ, hx]
  · intro k _ hk
    simp [ψ, hk]
  · simp

/-- The pairing of `h ∈ L²(U; ℝ^d)` with `∇F(U, 0, j e_m; I)` as an integral of the shell. -/
theorem qidir_inner_oneShellGrad (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (T : HilbertVectorL2 U →L[ℝ] HilbertVectorL2 U)
    (hT : ∀ f h : HilbertVectorL2 U, ⟪h, T f⟫ = ⟪f, T h⟫)
    (hTj : ∀ (j : ShellField d) (ξ : Vec d), oneShellGrad hU j ξ = T (oneShellForcing hU.2.1 j ξ))
    (h : HilbertVectorL2 U) (j : ShellField d) (m : Fin d) :
    ⟪h, oneShellGrad hU j (Pi.single m 1)⟫ =
      ∫ x in U, ∑ k, (T h x).toVec k * j x k m := by
  rw [hTj, hT, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_oneShellForcing hU.2.1 j (Pi.single m 1)] with x hx
  rw [hx, HilbertVec.inner_def, HilbertVec.toVec_ofVec, vecDot]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (j x).mulVec (Pi.single m 1) k * _ = _
  rw [Matrix.mulVec_single_one, mul_comm]
  rfl

end QuenchedIntermittency.Separation
