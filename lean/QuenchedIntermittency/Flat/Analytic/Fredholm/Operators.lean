module

public import QuenchedIntermittency.Flat.Analytic.Fredholm.Inverse
public import QuenchedIntermittency.Flat.Analytic.Setup.Operators
public import QuenchedIntermittency.Flat.Analytic.Real.OfAnalytic

/-! # Step 4 of Proposition 9.2 for the operators `T_R(h)` on `X = h^{0,1/2}(D̄)`

Source: `sections/07-flat.tex:69–70`. Let `R : X^d →L X` map the unit ball into a `C^{0,α}`-ball,
`α > 1/2` (`T_0(h)` of Step 2). If `T_R(h) z = z` forces `z = 0` for every `h ∈ 𝓑` (Step 3), then
`I - T_R(h)` is invertible for every `h` (`qiflatB_isUnit_one_sub_T`), and for every `u ∈ X` the map
`h ↦ (I - T_R(h))⁻¹ u` is `IsRealAnalytic` on `𝓑` (`qiflatB_isRealAnalytic_inverse`). The same lemmas
serve `T_k(h)` in Step 5. -/

public section

namespace QuenchedIntermittency.Flat

variable {d : ℕ} {α : ℝ}

/-- `I - T_R(h)` is a unit of `𝓛(X)` as soon as `T_R(h)` has no nonzero fixed point (Fredholm). -/
theorem qiflatB_isUnit_one_sub_T (hα : 1 / 2 < α)
    (R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d) {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ g x y, |R g x - R g y| ≤ C * ‖g‖ * dist x y ^ α) (h : SkewC2 d)
    (hz : ∀ z, qiflatA_T R h z = z → z = 0) : IsUnit (1 - qiflatA_T R h) := by
  have hc := qiflatA_isCompactOperator_T hα R hC hR h
  generalize qiflatA_T R h = T at *
  exact qiflatB_isUnit_one_sub hc hz

/-- **Step 4 of Proposition 9.2.** If `z = T_R(h) z` forces `z = 0` for every `h ∈ 𝓑`, then
`h ↦ (I - T_R(h))⁻¹ u` is real-analytic on `𝓑` (`IsRealAnalytic`), for every `u ∈ X`. -/
theorem qiflatB_isRealAnalytic_inverse (hα : 1 / 2 < α)
    (R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d) {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ g x y, |R g x - R g y| ≤ C * ‖g‖ * dist x y ^ α)
    (hz : ∀ h z, qiflatA_T R h z = z → z = 0) (u : qiLittleHolder d) :
    IsRealAnalytic fun h : SkewC2 d ↦ Ring.inverse (1 - qiflatA_T R h) u :=
  by
  have hu : ∀ h, IsUnit (1 - qiflatA_T R h) := fun h ↦
    qiflatB_isUnit_one_sub_T hα R hC hR h (hz h)
  have hF : AnalyticOnNhd ℝ (fun h : SkewC2 d ↦ (1 : qiLittleHolder d →L[ℝ] qiLittleHolder d) -
      qiflatA_T R h) Set.univ := fun h₀ _ ↦
    analyticAt_const.sub (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := SkewC2 d)
      (F := qiLittleHolder d →L[ℝ] qiLittleHolder d) (qiflatA_T R) h₀)
  exact qianalytic_of_analyticOnNhd (qiflatB_analyticOnNhd_solution _ hF hu u)


end QuenchedIntermittency.Flat
