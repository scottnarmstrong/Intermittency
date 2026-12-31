module

public import MatrixChaos.Comparisons.CRVLimit.Kernel
public import MatrixChaos.Frozen.Defs.CRV13Thm1
import MatrixChaos.Comparisons.CRVLimit.Ball
import MatrixChaos.Comparisons.CRVLimit.SecondMoment
import MatrixChaos.Comparisons.CRVTwoPoint.Limit
import MatrixChaos.Comparisons.CRVTwoPoint.Main

/-! # Theorem 5.3 of *Matrix multiplicative chaos* ([CRV13, Theorem 1], second-moment part)

`E[tr(μ^ε(A)²)] = ∬_{A × A} F(K_ε(0), K_ε(x - y)) dx dy` converges to `∬_{A × A} Ψ(K(x - y)) dx dy`
by dominated convergence: off the diagonal `K_ε(x - y) = K(x - y)` for small `ε` and
`K_ε(0) → ∞`, and the integrand is at most `C (|x - y| ∧ 1)^{-g_*}`, uniformly in `ε`. With the
asymptotics for small balls this proves `External.CRV13Thm1`. The proof does not use the law of the
eigenvalues, unlike the one of [CRV13]. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace MatrixChaos.Comparisons

universe u

variable {d : ℕ} {θ gstar L : ℝ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
  {Keps : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

private theorem tendsto_Keps_zero (h : IsCRVData θ gstar L K Keps) :
    Tendsto (fun ε => Keps ε 0) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun ε : ℝ => gstar * (-Real.log ε + (Real.log L + 1))) (𝓝[>] 0) atTop :=
    ((tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_add
      tendsto_const_nhds).const_mul_atTop h.gstar_pos
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT h.L_pos] with ε hε
  rw [h.Keps_zero ε hε, Real.log_div h.L_pos.ne' hε.1.ne']
  ring

/-- **Convergence of the second moments** of `μ^ε(A)`, for bounded `A`. -/
theorem tendsto_lintegral_trace_crvMass_sq (hd : 2 ≤ d) (h : IsCRVData θ gstar L K Keps)
    (hg : gstar < d) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xε : ℝ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ ε ∈ Ioo 0 L, IsCRVField P (Xε ε) θ (Keps ε)) :
    Tendsto (fun ε => ∫⁻ ω, ENNReal.ofReal ((crvMass P (Xε ε) A ω ^ 2).trace) ∂P)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (crvLimitMoment θ K A))) := by
  have hθ := h.theta_mem
  have hvol : volume A ≠ ⊤ := hA.measure_lt_top.ne
  have hs := tendsto_Keps_zero h
  obtain ⟨C, hC, hF⟩ := exists_crvTwoPoint_le hd hθ
  obtain ⟨D, -, hD⟩ := exists_exp_crvK_le h
  have hL := Ioo_mem_nhdsGT h.L_pos
  have hmain : Tendsto (fun ε => ∫ p in A ×ˢ A, crvTwoPoint d θ (Keps ε 0) (Keps ε (p.1 - p.2)))
      (𝓝[>] 0) (𝓝 (crvLimitMoment θ K A)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p => C * (D * (min ‖p.1 - p.2‖ 1) ^ (-gstar))) ?_ ?_
      ((integrableOn_crvBound hd hg hA D).const_mul C) ?_
    · filter_upwards [hL] with ε hε
      exact (lintegral_trace_crvMass_sq (hX ε hε) hd hθ hvol).1.aestronglyMeasurable
    · filter_upwards [hL, hs.eventually_ge_atTop 1] with ε hε hs1
      filter_upwards [ae_sub_ne_zero (by omega) A] with p hp
      have hle : |Keps ε (p.1 - p.2)| ≤ Keps ε 0 :=
        ((hX ε hε).isCRVPair p.1 p.2).abs_le (by omega)
      rw [Real.norm_of_nonneg (crvTwoPoint_nonneg hd hθ hle)]
      exact (hF _ _ hs1 hle).trans
        (mul_le_mul_of_nonneg_left ((hD _ hp).2 ε hε hle) hC.le)
    · filter_upwards [ae_sub_ne_zero (by omega) A] with p hp
      refine ((tendsto_crvTwoPoint hd hθ (K (p.1 - p.2))).comp hs).congr' ?_
      filter_upwards [hL, Ioo_mem_nhdsGT (norm_pos_iff.2 hp)] with ε hε hε'
      rw [Function.comp_apply, h.Keps_eq ε hε _ hε'.2]
  refine (ENNReal.tendsto_ofReal hmain).congr' ?_
  filter_upwards [hL] with ε hε
  exact (lintegral_trace_crvMass_sq (hX ε hε) hd hθ hvol).2.symm

/-- **Theorem 5.3 of *Matrix multiplicative chaos*** ([CRV13, Theorem 1 and §3.3], second-moment
part), proved. -/
theorem crv13Thm1 : External.CRV13Thm1.{u} := by
  intro d hd θ gstar L K Keps h hg
  refine ⟨fun A => (crvLimitMoment θ K A).toNNReal, fun A hA _ Ω _ P _ Xε hX =>
    tendsto_lintegral_trace_crvMass_sq hd h hg hA hX, ?_⟩
  simp only [Real.coe_toNNReal _ (crvLimitMoment_nonneg (by omega : 0 < d) θ K _)]
  exact crvLimitMoment_ball_isEquivalent hd h hg

end MatrixChaos.Comparisons
