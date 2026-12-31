module

public import QuenchedIntermittency.Flat.Analytic.Setup.Operators
public import QuenchedIntermittency.Flat.Banach.Closed
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import QuenchedIntermittency.Flat.Analytic.Fredholm.Inverse

/-! # The divergence quotient of the top-shell response

The quotient in the Gaussian-component proof (`07-flat.tex:146`) uses the kernel of the existing
little-Hölder divergence map. The response operators descend by the universal property of the normed
quotient.
-/

public noncomputable section

namespace QuenchedIntermittency.Flat

/-- The subspace of skew perturbations with zero divergence on the closed cube. -/
abbrev divergenceKernel (d : ℕ) : Submodule ℝ (SkewC2 d) :=
  LinearMap.ker (qiflatA_div d).toLinearMap

instance (d : ℕ) : IsClosed (divergenceKernel d : Set (SkewC2 d)) :=
  isClosed_eq (qiflatA_div d).continuous continuous_const

/-- The Banach space of skew perturbations modulo the kernel of divergence. -/
abbrev DivergenceQuotient (d : ℕ) := SkewC2 d ⧸ divergenceKernel d

variable {d : ℕ}

private theorem qiflat_T_eq_zero_of_mem_divergenceKernel
    (R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d) {h : SkewC2 d}
    (hh : h ∈ divergenceKernel d) : qiflatA_T R h = 0 := by
  have hd : qiflatA_div d h = 0 := hh
  ext z x
  have hm : qiflatA_mulDiv d h z = 0 := by
    funext j
    rw [qiflatA_mulDiv_apply]
    have hj : qiflatA_div d h j = 0 := congrFun hd j
    rw [hj, map_zero]
    rfl
  rw [qiflatA_T_apply, hm, map_zero]
  rfl

/-- The operator `T_R(h) z = R (z ∇·h)` descended to the divergence quotient. -/
def qiflatQuotientT (R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d) :
    DivergenceQuotient d →L[ℝ] qiLittleHolder d →L[ℝ] qiLittleHolder d :=
  (divergenceKernel d).liftQL (qiflatA_T R) fun _ hh ↦
    LinearMap.mem_ker.2 (qiflat_T_eq_zero_of_mem_divergenceKernel R hh)

@[simp] theorem qiflatQuotientT_mk
    (R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d) (h : SkewC2 d) :
    qiflatQuotientT R ((divergenceKernel d).mkQL h) = qiflatA_T R h := by
  unfold qiflatQuotientT
  exact Submodule.liftQL_apply (divergenceKernel d) (qiflatA_T R) _ _

/-- The norm bound for the descended operator in the quotient norm. -/
theorem qiflatQuotientT_norm_le
    (R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d) (b : DivergenceQuotient d) :
    ‖qiflatQuotientT R b‖ ≤ ‖R‖ * (d + d * d) * ‖b‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let C : ℝ := ‖R‖ * (d + d * d)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨h, rfl, hh⟩ := Submodule.Quotient.norm_mk_lt b (div_pos hε hC1)
  change ‖qiflatQuotientT R ((divergenceKernel d).mkQL h)‖ ≤
    C * ‖(Submodule.Quotient.mk h : DivergenceQuotient d)‖ + ε
  rw [qiflatQuotientT_mk]
  calc
    ‖qiflatA_T R h‖ ≤ C * ‖h‖ := by simpa only [C, mul_assoc] using qiflatA_norm_T_le R h
    _ ≤ C * (‖(Submodule.Quotient.mk h : DivergenceQuotient d)‖ + ε / (C + 1)) :=
      mul_le_mul_of_nonneg_left hh.le hC
    _ ≤ _ := by
      rw [mul_add]
      gcongr
      calc
        C * (ε / (C + 1)) ≤ (C + 1) * (ε / (C + 1)) := by gcongr; exact le_add_of_nonneg_right zero_le_one
        _ = ε := by field_simp

/-- The Fredholm response on the divergence quotient is analytic by Banach-algebra
inversion, and agrees with the original inverse response on every representative. -/
theorem qiflat_analytic_quotient_response
    (R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d)
    (hu : ∀ h : SkewC2 d, IsUnit (1 - qiflatA_T R h))
    (u : Fin d → qiLittleHolder d) :
    let Φ := fun b : DivergenceQuotient d ↦
      WithLp.toLp 1 (fun i ↦ Ring.inverse (1 - qiflatQuotientT R b) (u i))
    AnalyticOnNhd ℝ Φ Set.univ ∧ ∀ (h : SkewC2 d) i,
      Φ ((divergenceKernel d).mkQL h) i = Ring.inverse (1 - qiflatA_T R h) (u i) := by
  intro Φ
  have hF : AnalyticOnNhd ℝ (fun b : DivergenceQuotient d ↦
      (1 : qiLittleHolder d →L[ℝ] qiLittleHolder d) - qiflatQuotientT R b) Set.univ := by
    intro b _
    exact analyticAt_const.sub (ContinuousLinearMap.analyticAt (𝕜 := ℝ)
      (E := DivergenceQuotient d) (F := qiLittleHolder d →L[ℝ] qiLittleHolder d)
      (qiflatQuotientT R) b)
  have hunit (b : DivergenceQuotient d) : IsUnit (1 - qiflatQuotientT R b) := by
    obtain ⟨h, rfl⟩ := (divergenceKernel d).mkQ_surjective b
    change IsUnit (1 - qiflatQuotientT R ((divergenceKernel d).mkQL h))
    rw [qiflatQuotientT_mk]
    exact hu h
  have hΦ := analyticOnNhd_pi_iff.mpr fun i ↦ qiflatB_analyticOnNhd_solution _ hF hunit (u i)
  refine ⟨fun b hb ↦ ?_, fun h i ↦ ?_⟩
  · exact ((PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin d ↦ qiLittleHolder d)).symm.analyticAt _).comp
      (hΦ b hb)
  · change Ring.inverse (1 - qiflatQuotientT R ((divergenceKernel d).mkQL h)) (u i) = _
    rw [qiflatQuotientT_mk]

end QuenchedIntermittency.Flat
