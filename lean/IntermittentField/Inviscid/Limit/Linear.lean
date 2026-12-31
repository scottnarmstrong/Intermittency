module

public import IntermittentField.Frozen.Defs.IsInviscidLimit
import AnomalousScaling.Model.BlockLinear.Linearity

/-!
# Linearity of the inviscid limit in the slope

`ξ ↦ u^ν_m[ξ]` is linear (AZ `eq_solution_iff` through `solutionZeroTrace_smul_add`), hence so is the set of slopes
for which an inviscid limit exists, and the limits themselves (07:111, Step 6, "linearity in `ξ`").
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions DivergenceFormProcess.Form
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `u^ν_m[ξ](ω)`: the positive-viscosity solution as it appears in `IsInviscidLimit` and `inviscid_selection`. -/
@[expose] noncomputable def ivlim_sol (m : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) (ν : {v : ℝ // 0 < v}) :
    Vec d → ℝ :=
  TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField ν.1 m ω)
    (coeffField_isUniformlyElliptic ν.2 m ω (cube_isDomain 0 m).2.1) ξ 0

/-- `IsInviscidLimit` written with `ivlim_sol`. -/
theorem ivlim_isInviscidLimit_iff {m : ℤ} {ξ : Vec d} {ω : ℤ → ShellField d} {u : Vec d → ℝ} :
    IsInviscidLimit m ξ ω u ↔ Continuous u ∧ (∀ x, x ∉ cube 0 m → u x = vecDot ξ x) ∧
      Tendsto (fun ν : {v : ℝ // 0 < v} ↦ eLpNorm (fun x ↦ ivlim_sol m ξ ω ν x - u x) ⊤
        (volume.restrict (cube 0 m))) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := Iff.rfl

private theorem ivlim_sol_comb_aux (m : ℤ) (a : CoeffField d) (ha : IsUniformlyElliptic (cube (0 : Vec d) m) a)
    (c c' : ℝ) (ξ η : Vec d) :
    TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) a ha (c • ξ + c' • η) 0 =ᵐ[volume.restrict (cube 0 m)]
      fun x ↦ c * TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) a ha ξ 0 x +
        c' * TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) a ha η 0 x := by
  have hD := cube_isDomain (0 : Vec d) m
  have hzero : solutionZeroTrace (cube 0 m) hD a ha 0 0 = 0 := by
    have h := Model.solutionZeroTrace_smul_add hD ha 1 0 0 0 0
    simp only [one_smul, add_zero] at h
    exact left_eq_add.1 h
  have hsm (t : ℝ) (e : Vec d) : solutionZeroTrace (cube 0 m) hD a ha (t • e) 0 =
      t • solutionZeroTrace (cube 0 m) hD a ha e 0 := by
    have h := Model.solutionZeroTrace_smul_add hD ha t e 0 0 0
    simp only [add_zero, smul_zero, hzero] at h
    exact h
  have hlin : solutionZeroTrace (cube 0 m) hD a ha (c • ξ + c' • η) 0 =
      c • solutionZeroTrace (cube 0 m) hD a ha ξ 0 + c' • solutionZeroTrace (cube 0 m) hD a ha η 0 := by
    have h := Model.solutionZeroTrace_smul_add hD ha c ξ (c' • η) 0 0
    simp only [smul_zero, add_zero] at h
    rw [h, hsm]
  unfold TwoLevel.solutionFun
  rw [hlin, map_add, map_smul, map_smul]
  filter_upwards [Lp.coeFn_add (c • ZeroTraceSobolev.toL2 (solutionZeroTrace (cube 0 m) hD a ha ξ 0))
    (c' • ZeroTraceSobolev.toL2 (solutionZeroTrace (cube 0 m) hD a ha η 0)),
    Lp.coeFn_smul c (ZeroTraceSobolev.toL2 (solutionZeroTrace (cube 0 m) hD a ha ξ 0)),
    Lp.coeFn_smul c' (ZeroTraceSobolev.toL2 (solutionZeroTrace (cube 0 m) hD a ha η 0))] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, vecDot_add_left,
    vecDot_smul_left, vecDot_smul_left]
  ring

/-- The solution with zero forcing is a.e. linear in the slope. -/
theorem ivlim_sol_comb (m : ℤ) (ω : ℤ → ShellField d) (ν : {v : ℝ // 0 < v}) (c c' : ℝ) (ξ η : Vec d) :
    ivlim_sol m (c • ξ + c' • η) ω ν =ᵐ[volume.restrict (cube 0 m)]
      fun x ↦ c * ivlim_sol m ξ ω ν x + c' * ivlim_sol m η ω ν x :=
  ivlim_sol_comb_aux m _ _ c c' ξ η

/-- Linear combinations of inviscid limits are the inviscid limits of the combined slopes. -/
theorem ivlim_isInviscidLimit_comb {m : ℤ} {ω : ℤ → ShellField d} {c c' : ℝ} {ξ η : Vec d} {u v : Vec d → ℝ}
    (hu : IsInviscidLimit m ξ ω u) (hv : IsInviscidLimit m η ω v) :
    IsInviscidLimit m (c • ξ + c' • η) ω (fun x ↦ c * u x + c' * v x) := by
  obtain ⟨hu1, hu2, hu3⟩ := ivlim_isInviscidLimit_iff.1 hu
  obtain ⟨hv1, hv2, hv3⟩ := ivlim_isInviscidLimit_iff.1 hv
  refine ivlim_isInviscidLimit_iff.2 ⟨(continuous_const.mul hu1).add (continuous_const.mul hv1), fun x hx ↦ ?_, ?_⟩
  · show c * u x + c' * v x = _
    rw [hu2 x hx, hv2 x hx, vecDot_add_left, vecDot_smul_left, vecDot_smul_left]
  · have hb := (ENNReal.Tendsto.const_mul hu3 (Or.inr (ENNReal.ofReal_ne_top (r := |c|)))).add
      (ENNReal.Tendsto.const_mul hv3 (Or.inr (ENNReal.ofReal_ne_top (r := |c'|))))
    rw [mul_zero, mul_zero, add_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun ν ↦ ?_)
    have h1 : eLpNorm (fun x ↦ ivlim_sol m (c • ξ + c' • η) ω ν x - (c * u x + c' * v x)) ⊤
        (volume.restrict (cube 0 m)) = eLpNorm (c • (fun x ↦ ivlim_sol m ξ ω ν x - u x) +
        c' • (fun x ↦ ivlim_sol m η ω ν x - v x)) ⊤ (volume.restrict (cube 0 m)) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ivlim_sol_comb m ω ν c c' ξ η] with x hx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hx]; ring
    rw [h1]
    refine (eLpNorm_add_le le_top).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
    · rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]

/-- The slope `0` has the inviscid limit `0`. -/
theorem ivlim_isInviscidLimit_zero (m : ℤ) (ω : ℤ → ShellField d) : IsInviscidLimit m 0 ω 0 := by
  refine ivlim_isInviscidLimit_iff.2 ⟨continuous_const, fun x _ ↦ by simp [vecDot], ?_⟩
  refine tendsto_const_nhds.congr fun ν ↦ ?_
  have h := ivlim_sol_comb m ω ν 0 0 0 0
  simp only [zero_smul, add_zero, zero_mul] at h
  rw [eq_comm]
  refine (eLpNorm_congr_ae (g := 0) ?_).trans (by simp)
  filter_upwards [h] with x hx
  simp [hx]

/-- If the inviscid limit exists for every basis slope (with a property `Q` closed under linear combinations),
it exists for every slope (with `Q`). -/
theorem ivlim_exists_of_basis {m : ℤ} {ω : ℤ → ShellField d} {Q : (Vec d → ℝ) → Prop} (hQ0 : Q 0)
    (hQ : ∀ (c c' : ℝ) (u v : Vec d → ℝ), Q u → Q v → Q (fun x ↦ c * u x + c' * v x))
    (h : ∀ a : Fin d, ∃ u, IsInviscidLimit m (Pi.single a 1) ω u ∧ Q u) (ξ : Vec d) :
    ∃ u, IsInviscidLimit m ξ ω u ∧ Q u := by
  have key (s : Finset (Fin d)) :
      ∃ u, IsInviscidLimit m (∑ a ∈ s, ξ a • (Pi.single a 1 : Vec d)) ω u ∧ Q u := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simpa using ivlim_isInviscidLimit_zero m ω, hQ0⟩
    | insert a s ha ih =>
      obtain ⟨u, hu, hQu⟩ := h a
      obtain ⟨v, hv, hQv⟩ := ih
      rw [Finset.sum_insert ha, ← one_smul ℝ (∑ a ∈ s, ξ a • (Pi.single a 1 : Vec d))]
      exact ⟨_, ivlim_isInviscidLimit_comb hu hv, hQ _ _ u v hQu hQv⟩
  obtain ⟨u, hu, hQu⟩ := key Finset.univ
  have : ξ = ∑ a, ξ a • (Pi.single a 1 : Vec d) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  exact ⟨u, this ▸ hu, hQu⟩

end IntermittentField
