module

public import AnomalousScaling.Frozen.Defs.solutionGrad
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Integration by parts for `H¹₀` against smooth functions that need not vanish on the boundary

For `u ∈ H¹₀(U)` (the closure of smooth compactly supported functions), `U` open and bounded, and `Ψ` smooth on the
whole space, `∫_U ∂_i u Ψ = -∫_U u ∂_iΨ`: true for the approximants by integration by parts in `ℝ^d`, and both sides
are continuous in the `H¹` norm.
-/

public section

open MeasureTheory Homogenization Filter Topology

namespace IntermittentField

variable {d : ℕ}

theorem ivcells_tendsto_integral_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : ℕ → Ω → ℝ}
    {g Ψ : Ω → ℝ} (hF : ∀ n, MemLp (F n) 2 μ) (hg : MemLp g 2 μ) (hΨ : MemLp Ψ 2 μ)
    (h : Tendsto (fun n ↦ eLpNorm (F n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, F n x * Ψ x ∂μ) atTop (𝓝 (∫ x, g x * Ψ x ∂μ)) := by
  refine tendsto_integral_of_L1' (fun x ↦ g x * Ψ x)
    (Eventually.of_forall fun n ↦ (hF n).integrable_mul hΨ) ?_
  have hb : ∀ n, eLpNorm ((fun x ↦ F n x * Ψ x) - fun x ↦ g x * Ψ x) 1 μ ≤
      eLpNorm (F n - g) 2 μ * eLpNorm Ψ 2 μ := fun n ↦ by
    have : ((fun x ↦ F n x * Ψ x) - fun x ↦ g x * Ψ x) = (F n - g) • Ψ := by
      ext x; simp [sub_mul]
    rw [this]
    exact eLpNorm_smul_le_mul_eLpNorm ((hF n).aestronglyMeasurable.sub hg.aestronglyMeasurable)
      hΨ.aestronglyMeasurable
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n ↦ zero_le) hb
  simpa using ENNReal.Tendsto.mul_const h (Or.inr hΨ.eLpNorm_lt_top.ne)

theorem ivcells_memLp_of_continuous {U : Set (Vec d)} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {Ψ : Vec d → ℝ} (hΨ : Continuous Ψ) : MemLp Ψ 2 (volume.restrict U) := by
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hΨ.continuousOn
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  exact MemLp.of_bound hΨ.aestronglyMeasurable C
    ((ae_restrict_iff' hU.measurableSet).2 (Eventually.of_forall fun x hx ↦ hC x (subset_closure hx)))

/-- `∫_U ∂_i u Ψ = -∫_U u ∂_iΨ` for `u ∈ H¹₀(U)` and `Ψ` smooth on `ℝ^d`. -/
theorem ivcells_weak {U : Set (Vec d)} (hU : IsOpen U) (hb : Bornology.IsBounded U) (u : H10Function U)
    (i : Fin d) {Ψ : Vec d → ℝ} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) :
    ∫ x in U, u.grad x i * Ψ x = -∫ x in U, u.toFun x * fderiv ℝ Ψ x (basisVec i) := by
  have hΨc : Continuous Ψ := hΨ.continuous
  have hΨ' : Continuous fun x ↦ fderiv ℝ Ψ x (basisVec i) := (hΨ.continuous_fderiv (by simp)).clm_apply
    continuous_const
  have hφ : ∀ n, HasCompactSupport (u.approx n) := u.approx_hasCompactSupport
  have hφc : ∀ n, Continuous (u.approx n) := fun n ↦ (u.approx_smooth n).continuous
  have hφ' : ∀ n, Continuous fun x ↦ fderiv ℝ (u.approx n) x (basisVec i) := fun n ↦
    ((u.approx_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ'c : ∀ n, HasCompactSupport fun x ↦ fderiv ℝ (u.approx n) x (basisVec i) := fun n ↦
    (hφ n).fderiv_apply ℝ _
  have h1 := ivcells_tendsto_integral_mul (μ := volume.restrict U)
    (F := fun n x ↦ fderiv ℝ (u.approx n) x (basisVec i)) (g := fun x ↦ u.grad x i) (Ψ := Ψ)
    (fun n ↦ ((hφ' n).memLp_of_hasCompactSupport (hφ'c n)).restrict U) (u.gradMemL2 i)
    (ivcells_memLp_of_continuous hU hb hΨc) (u.tendsto_approx_grad i)
  have h2 := ivcells_tendsto_integral_mul (μ := volume.restrict U) (F := u.approx) (g := u.toFun)
    (Ψ := fun x ↦ fderiv ℝ Ψ x (basisVec i))
    (fun n ↦ ((hφc n).memLp_of_hasCompactSupport (hφ n)).restrict U) u.memL2
    (ivcells_memLp_of_continuous hU hb hΨ') u.tendsto_approx
  have h3 : ∀ n, ∫ x in U, fderiv ℝ (u.approx n) x (basisVec i) * Ψ x =
      -∫ x in U, u.approx n x * fderiv ℝ Ψ x (basisVec i) := fun n ↦ by
    have hz : ∀ x ∉ U, u.approx n x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (u.approx_support_subset n h)
    have hz' : ∀ x ∉ U, fderiv ℝ (u.approx n) x (basisVec i) = 0 := fun x hx ↦ by
      rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (u.approx_support_subset n h)]; rfl
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [hz' x hx, zero_mul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [hz x hx, zero_mul]),
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
        ((hφ' n).mul hΨc |>.integrable_of_hasCompactSupport (hφ'c n).mul_right)
        ((hφc n).mul hΨ' |>.integrable_of_hasCompactSupport (hφ n).mul_right)
        ((hφc n).mul hΨc |>.integrable_of_hasCompactSupport (hφ n).mul_right)
        (fun x _ ↦ ((u.approx_smooth n).differentiable (by simp)) x)
        (fun x _ ↦ (hΨ.differentiable (by simp)) x), neg_neg]
  simp only [h3] at h1
  exact (tendsto_nhds_unique h1 h2.neg) |> fun h ↦ by linarith

end IntermittentField
