module

public import IntermittentField.Frozen.Defs.gradMatrix
public import IntermittentField.Inviscid.Measure.Trace
import IntermittentField.Inviscid.Balance.Flux.Cauchy
import IntermittentField.Inviscid.PreA.Affine

/-!
# The polarized energy measures `q^ν_ξ` at positive viscosity (Step 3 of Theorem 3.1(d))

`ivmeasB_q M ν ω ξ = (ν/σ̄_0(ν)) |∇u^ν_0[ξ]|² dx` on `D`; for `ξ = e_a + ε e_b`, `ε² = 1`, it is dominated by
`4 τ^ν` (`ivmeasB_q_le`). Polarization: `(ν/σ̄_0(ν)) ∫_D g (JᵗJ)_{ab} = (∫ g dq_{e_a+e_b} - ∫ g dq_{e_a-e_b})/4`
(`ivmeasB_polar`), and `(ν/σ̄_0(ν)) ∫_D g JᵗJ` is positive semidefinite for `g ≥ 0` (`ivmeasB_quad_nonneg`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Metric Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

section

variable {d : ℕ} [NeZero d]

/-- The density `(ν/σ̄_0(ν)) |∇u^ν_0[ξ]|²` of `q^ν_ξ`. -/
@[expose] noncomputable def ivmeasB_f (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (ξ y : Vec d) : ℝ :=
  ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * vecNormSq (ivbalGrad ν ω ξ y)

/-- The energy measure `q^ν_ξ` of the slope `ξ`. -/
@[expose] noncomputable def ivmeasB_q (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (ξ : Vec d) : Measure (Vec d) :=
  (volume.restrict (ball (0 : Vec d) (1 / 2))).withDensity fun y ↦ ENNReal.ofReal (ivmeasB_f M ν ω ξ y)

theorem ivmeasB_f_nonneg (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ y : Vec d) :
    0 ≤ ivmeasB_f M ν ω ξ y :=
  mul_nonneg (div_nonneg ν.2.le (Annealed.sigmaBar _ _).2.le) (by unfold vecNormSq vecDot; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)

theorem ivmeasB_integrableOn (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) :
    IntegrableOn (ivmeasB_f M ν ω ξ) (ball (0 : Vec d) (1 / 2)) := by
  rw [← ivmeasA_cube_zero]
  exact (ivpre_energy M ν ω ξ).1.const_mul (ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)

/-- Integrals against `q^ν_ξ` are integrals of the density. -/
theorem ivmeasB_integral_q (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d)
    (g : Vec d → ℝ) : ∫ x, g x ∂ivmeasB_q M ν ω ξ = ∫ x in ball (0 : Vec d) (1 / 2), ivmeasB_f M ν ω ξ x * g x := by
  unfold ivmeasB_q
  rw [integral_withDensity_eq_integral_toReal_smul₀ (ivmeasB_integrableOn M ν ω ξ).aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp [ENNReal.toReal_ofReal (ivmeasB_f_nonneg M ν ω ξ x)])

/-- A continuous function is integrable against `q^ν_ξ` when `q^ν_ξ` is finite and carried by `D̄`. -/
theorem ivmeasB_integrable_q (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d)
    {g : Vec d → ℝ} (hg : Continuous g) :
    Integrable (fun x ↦ ivmeasB_f M ν ω ξ x * g x) (volume.restrict (ball (0 : Vec d) (1 / 2))) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) (1 / 2)).exists_bound_of_continuousOn hg.continuousOn
  exact (ivmeasB_integrableOn M ν ω ξ).mul_bdd (c := C) hg.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun x hx ↦ hC x (ball_subset_closedBall hx)))

omit [NeZero d] in
private theorem ivmeasB_vecNormSq_le {u v : Vec d} {ε : ℝ} (hε : ε ^ 2 = 1) :
    vecNormSq (u + ε • v) ≤ 2 * (vecNormSq u + vecNormSq v) := by
  unfold vecNormSq vecDot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  nlinarith [sq_nonneg (u i - ε * v i), sq_nonneg (v i), hε]

/-- `∇u^ν_0[e_a + ε e_b] = ∇u^ν_0[e_a] + ε ∇u^ν_0[e_b]` a.e. on `D`. -/
theorem ivmeasB_grad_comb (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (a b : Fin d) (ε : ℝ) :
    ivbalGrad ν ω (Pi.single a 1 + ε • Pi.single b 1) =ᵐ[volume.restrict (ball (0 : Vec d) (1 / 2))]
      fun y ↦ ivbalGrad ν ω (Pi.single a 1) y + ε • ivbalGrad ν ω (Pi.single b 1) y := by
  have := ivbal_grad_comb ν ω 1 ε (Pi.single a 1 : Vec d) (Pi.single b 1)
  rw [one_smul, ivmeasA_cube_zero] at this
  simpa using this

/-- **Domination**: `q^ν_{e_a + ε e_b} ≤ 4 τ^ν` for `ε² = 1`. -/
theorem ivmeasB_q_le (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (a b : Fin d)
    {ε : ℝ} (hε : ε ^ 2 = 1) :
    ivmeasB_q M ν ω (Pi.single a 1 + ε • Pi.single b 1) ≤ (4 : ℝ≥0∞) • ivmeasA_trace M ν ω := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  unfold ivmeasB_q ivmeasA_trace
  rw [withDensity_apply _ hs, Measure.smul_apply, withDensity_apply _ hs, smul_eq_mul,
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [ivmeasB_grad_comb ν ω a b ε] with y hy
  have hc : 0 ≤ ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 :=
    div_nonneg ν.2.le (Annealed.sigmaBar _ _).2.le
  set c := ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0
  have hn (k : Fin d) : 0 ≤ vecNormSq (ivbalGrad ν ω (Pi.single k 1) y) := by
    unfold vecNormSq vecDot; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hS (k : Fin d) : vecNormSq (ivbalGrad ν ω (Pi.single k 1) y) ≤
      ∑ j, vecNormSq (ivbalGrad ν ω (Pi.single j 1) y) :=
    Finset.single_le_sum (f := fun j ↦ vecNormSq (ivbalGrad ν ω (Pi.single j 1) y))
      (fun j _ ↦ hn j) (Finset.mem_univ k)
  have h1 : ivmeasB_f M ν ω (Pi.single a 1 + ε • Pi.single b 1) y ≤
      4 * ∑ j, c * vecNormSq (ivbalGrad ν ω (Pi.single j 1) y) := by
    unfold ivmeasB_f
    rw [hy, ← Finset.mul_sum]
    have := ivmeasB_vecNormSq_le (u := ivbalGrad ν ω (Pi.single a 1) y)
      (v := ivbalGrad ν ω (Pi.single b 1) y) hε
    nlinarith [mul_le_mul_of_nonneg_left (this.trans (by linarith [hS a, hS b] :
      2 * (vecNormSq (ivbalGrad ν ω (Pi.single a 1) y) + vecNormSq (ivbalGrad ν ω (Pi.single b 1) y)) ≤
        4 * ∑ j, vecNormSq (ivbalGrad ν ω (Pi.single j 1) y))) hc]
  calc ENNReal.ofReal (ivmeasB_f M ν ω (Pi.single a 1 + ε • Pi.single b 1) y)
      ≤ ENNReal.ofReal (4 * ∑ j, c * vecNormSq (ivbalGrad ν ω (Pi.single j 1) y)) :=
        ENNReal.ofReal_le_ofReal h1
    _ = 4 * ivmeasA_dens M ν ω y := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg hc (hn j)]
        rw [show ENNReal.ofReal 4 = 4 by norm_num]
        rfl

end

section

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem ivmeasB_vecNormSq_sub (u v : Vec d) :
    vecNormSq (u + v) - vecNormSq (u + (-1 : ℝ) • v) = 4 * vecDot u v := by
  unfold vecNormSq vecDot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The `(a, b)` entry of `JᵗJ` at `y` is the dot product of the gradients `∇u[e_a] · ∇u[e_b]`. -/
theorem ivmeasB_entry (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (a b : Fin d) (y : Vec d) :
    ((gradMatrix ν.2 0 ω y).transpose * gradMatrix ν.2 0 ω y) a b =
      vecDot (ivbalGrad ν ω (Pi.single a 1) y) (ivbalGrad ν ω (Pi.single b 1) y) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, vecDot]
  rfl

/-- a.e. on `D`, `f_{e_a+e_b} - f_{e_a-e_b} = 4 (ν/σ̄) (JᵗJ)_{ab}`. -/
theorem ivmeasB_f_sub (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (a b : Fin d) :
    ∀ᵐ y ∂volume.restrict (ball (0 : Vec d) (1 / 2)),
      ivmeasB_f M ν ω (Pi.single a 1 + (1 : ℝ) • Pi.single b 1) y -
        ivmeasB_f M ν ω (Pi.single a 1 + (-1 : ℝ) • Pi.single b 1) y =
      4 * (ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 *
        ((gradMatrix ν.2 0 ω y).transpose * gradMatrix ν.2 0 ω y) a b) := by
  filter_upwards [ivmeasB_grad_comb ν ω a b 1, ivmeasB_grad_comb ν ω a b (-1)] with y h1 h2
  unfold ivmeasB_f
  rw [← mul_sub, h1, h2, one_smul, ivmeasB_vecNormSq_sub, ivmeasB_entry]
  ring

/-- `g (JᵗJ)_{ab}` is integrable on `D`. -/
theorem ivmeasB_integrable_entry (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (a b : Fin d) {g : Vec d → ℝ} (hg : Continuous g) :
    Integrable (fun y ↦ (ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) *
      (g y * ((gradMatrix ν.2 0 ω y).transpose * gradMatrix ν.2 0 ω y) a b))
      (volume.restrict (ball (0 : Vec d) (1 / 2))) := by
  have := ((ivmeasB_integrable_q M ν ω (Pi.single a 1 + (1 : ℝ) • Pi.single b 1) hg).sub
    (ivmeasB_integrable_q M ν ω (Pi.single a 1 + (-1 : ℝ) • Pi.single b 1) hg)).div_const 4
  refine this.congr ?_
  filter_upwards [ivmeasB_f_sub M ν ω a b] with y hy
  simp only [Pi.sub_apply]
  rw [← sub_mul, hy]
  ring

/-- **Polarization at positive viscosity.** -/
theorem ivmeasB_polar (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (a b : Fin d)
    {g : Vec d → ℝ} (hg : Continuous g) :
    (ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) *
        ∫ x in cube 0 0, g x * ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b =
      ((∫ x, g x ∂ivmeasB_q M ν ω (Pi.single a 1 + (1 : ℝ) • Pi.single b 1)) -
        ∫ x, g x ∂ivmeasB_q M ν ω (Pi.single a 1 + (-1 : ℝ) • Pi.single b 1)) / 4 := by
  rw [ivmeasB_integral_q, ivmeasB_integral_q, ← integral_sub (ivmeasB_integrable_q M ν ω _ hg)
    (ivmeasB_integrable_q M ν ω _ hg), ← integral_div, ← integral_const_mul, ivmeasA_cube_zero]
  refine integral_congr_ae ?_
  filter_upwards [ivmeasB_f_sub M ν ω a b] with y hy
  rw [← sub_mul, hy]
  ring

omit [NeZero d] in
private theorem ivmeasB_psd_pointwise (J : Mat d) (ξ : Vec d) :
    0 ≤ ∑ a, ∑ b, ξ a * ξ b * (J.transpose * J) a b := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self J).dotProduct_mulVec_nonneg ξ
  simp only [Matrix.mulVec, dotProduct, star_trivial, Finset.mul_sum, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h.trans_eq (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring)

/-- The quadratic form of `(ν/σ̄_0(ν)) ∫_D g JᵗJ` is nonnegative for `g ≥ 0`. -/
theorem ivmeasB_quad_nonneg (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    {g : Vec d → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) (ξ : Vec d) :
    0 ≤ ∑ a, ∑ b, ξ a * ξ b * ((ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) *
      ∫ x in cube 0 0, g x * ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b) := by
  have hc : 0 ≤ ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 :=
    div_nonneg ν.2.le (Annealed.sigmaBar _ _).2.le
  set c := ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0
  have hint (a b : Fin d) : Integrable (fun y ↦ ξ a * ξ b * (c * (g y *
      ((gradMatrix ν.2 0 ω y).transpose * gradMatrix ν.2 0 ω y) a b)))
      (volume.restrict (ball (0 : Vec d) (1 / 2))) :=
    (ivmeasB_integrable_entry M ν ω a b hg).const_mul _
  have e : ∑ a, ∑ b, ξ a * ξ b * (c * ∫ x in cube 0 0, g x *
      ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b) =
      ∫ y in ball (0 : Vec d) (1 / 2), ∑ a, ∑ b, ξ a * ξ b * (c * (g y *
        ((gradMatrix ν.2 0 ω y).transpose * gradMatrix ν.2 0 ω y) a b)) := by
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ hint a b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, ivmeasA_cube_zero]
  rw [e]
  refine integral_nonneg fun y ↦ ?_
  have := mul_nonneg (mul_nonneg hc (hg0 y)) (ivmeasB_psd_pointwise (gradMatrix ν.2 0 ω y) ξ)
  rw [Finset.mul_sum] at this
  convert this using 2 with a _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

end

end IntermittentField
