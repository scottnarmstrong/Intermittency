module

public import QuenchedIntermittency.Flat.Analytic.Fredholm.Operators
import QuenchedIntermittency.Flat.Analytic.Setup.Limit
import QuenchedIntermittency.Flat.Analytic.Main.Convergence

/-! # The limit response in the little Hölder space

The limit Fredholm response in Proposition 9.2 is analytic with values in the
finite product of little Hölder spaces. A common Hölder bound on the solution
operators gives collective compactness and convergence of the responses.
-/

public section

open Filter Topology

namespace QuenchedIntermittency.Flat

variable {d : ℕ} {α C : ℝ}

/-- The Fredholm response to the unperturbed profile in each coordinate is jointly
real-analytic as a map into the finite product of little Hölder spaces. -/
theorem qiflatC_isRealAnalytic_response
    (hα : 1 / 2 < α) (hC : 0 ≤ C)
    (R₀ : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d)
    (hL₀ : ∀ g x y, |R₀ g x - R₀ g y| ≤ C * ‖g‖ * dist x y ^ α)
    (hfixed : ∀ h z, qiflatA_T R₀ h z = z → z = 0)
    (u₀ : Fin d → qiLittleHolder d) :
    IsRealAnalytic fun (h : SkewC2 d) a ↦ Ring.inverse (1 - qiflatA_T R₀ h) (u₀ a) := by
  classical
  intro b₀
  choose U hU P hP using fun a : Fin d ↦
    qiflatB_isRealAnalytic_inverse hα R₀ hC hL₀ hfixed (u₀ a) b₀
  refine ⟨⋂ a, U a, Filter.iInter_mem.2 hU, FormalMultilinearSeries.pi P, ?_⟩
  intro b hb
  have H (a : Fin d) := hP a b (Set.mem_iInter.1 hb a)
  refine ⟨?_, Pi.hasSum.2 fun a ↦ (H a).2⟩
  have hs : Summable (fun k ↦ ∑ a, ‖P a k (fun _ ↦ b - b₀)‖) :=
    summable_sum fun a _ ↦ (H a).1
  apply hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro k
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun a _ ↦ norm_nonneg _)).2 fun a ↦ ?_
  exact Finset.single_le_sum (f := fun a ↦ ‖P a k (fun _ ↦ b - b₀)‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)

/-- Step 5's convergence in (X) for the inhomogeneous equations of the response.
The Hölder estimates for the (R_k) yield one compact set containing all
(T_k(h))-images of the unit ball. -/
theorem qiflatC_tendsto_response
    (hα : 1 / 2 < α) (hC : 0 ≤ C)
    {R : ℕ → (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d}
    {R₀ : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d}
    (hM : ∀ k g x, |R k g x| ≤ C * ‖g‖)
    (hL : ∀ k g x y, |R k g x - R k g y| ≤ C * ‖g‖ * dist x y ^ α)
    (hR : ∀ g, Tendsto (fun k ↦ R k g) atTop (𝓝 (R₀ g)))
    (h : SkewC2 d) (hfixed : ∀ z, qiflatA_T R₀ h z = z → z = 0)
    (hunit : IsUnit (1 - qiflatA_T R₀ h))
    {w u : ℕ → qiLittleHolder d} {u₀ : qiLittleHolder d} (hu : Tendsto u atTop (𝓝 u₀))
    (hw : ∀ k, w k - qiflatA_T (R k) h (w k) = u k) :
    Tendsto w atTop (𝓝 (Ring.inverse (1 - qiflatA_T R₀ h) u₀)) := by
  let L : ℝ := C * ((d + d * d) * ‖h‖)
  refine qiflatC_tendsto_of_collective_compactness (qiholder_isCompact_little hα L L)
    ?_ (fun k ↦ qiflatA_norm_T_le_of_bounds hα.le hC _ (hM k) (hL k) h)
    (qiflatA_tendsto_T hR h) hfixed hu hw (qiflatB_inverse_sub_apply hunit u₀)
  intro k z hz
  have hg : C * ‖qiflatA_mulDiv d h z‖ ≤ L :=
    mul_le_mul_of_nonneg_left ((qiflatA_norm_mulDiv_le h z).trans
      (mul_le_of_le_one_right (by positivity) hz)) hC
  change (∀ x, |qiflatA_T (R k) h z x| ≤ L) ∧
    ∀ x y, |qiflatA_T (R k) h z x - qiflatA_T (R k) h z y| ≤ L * dist x y ^ α
  simp only [qiflatA_T_apply]
  exact ⟨fun x ↦ (hM k _ x).trans hg, fun x y ↦ (hL k _ x y).trans
    (mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg dist_nonneg _))⟩

end QuenchedIntermittency.Flat
