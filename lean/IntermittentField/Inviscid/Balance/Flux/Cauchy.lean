module

public import IntermittentField.Inviscid.Balance.Flux.Defs
public import IntermittentField.Inviscid.Balance.Flux.Pairing
import IntermittentField.Inviscid.Balance.Lp.Diff
import IntermittentField.Inviscid.Balance.Flux.Norm
import IntermittentField.Inviscid.Negative.Path.Sub
import IntermittentField.Inviscid.Negative.Reg.Carrier
import AnomalousScaling.Model.BlockLinear.Linearity

/-!
# Bounds and summable increments of `1_D ∇(u^{ν_n} - ℓ_ξ)` in `H^{-s₀}` on `Ω₂` (Lemma 7.3)

`sections/07-inviscid.tex:206-217`. For `ω ∈ Ω₂` (`ivbalEvent`) and every slope `ξ` there are `t_n ≥ 0` with
`Σ t_n < ∞` and `‖1_D ∂_i(w^{ν_n}_ξ - w^{ν_{n+1}}_ξ)‖_{H^{-s₀}} ≤ t_n` (`ivbal_increments`). `ivbal_negative_bound` is
the uniform bound `sup_n ‖1_D ∂_i w^{ν_n}[e_a]‖_{H^{-s₀}} < ∞`. For the coordinate vectors both use
`ivbal_diff_bounds` (`(e.inv.negative)`, `(e.inv.cauchy)`) and the series of `Ω₂`; the general case follows from the
a.e. linearity of `ξ ↦ ∇u^ν_0[ξ]` (`ivbal_grad_comb`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

local notation "D" => cube (0 : Vec d) 0

private theorem ivbal_grad_comb_aux (a : CoeffField d) (ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a)
    (c c' : ℝ) (ξ η : Vec d) :
    solutionGrad (cube 0 0) (cube_isDomain 0 0) a ha (c • ξ + c' • η) 0 =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun x ↦ c • solutionGrad (cube 0 0) (cube_isDomain 0 0) a ha ξ 0 x +
        c' • solutionGrad (cube 0 0) (cube_isDomain 0 0) a ha η 0 x := by
  have hD := cube_isDomain (0 : Vec d) 0
  have hzero : solutionZeroTrace (cube 0 0) hD a ha 0 0 = 0 := by
    have h := Model.solutionZeroTrace_smul_add hD ha 1 0 0 0 0
    simp only [one_smul, add_zero] at h
    exact left_eq_add.1 h
  have hsm (t : ℝ) (e : Vec d) : solutionZeroTrace (cube 0 0) hD a ha (t • e) 0 =
      t • solutionZeroTrace (cube 0 0) hD a ha e 0 := by
    have h := Model.solutionZeroTrace_smul_add hD ha t e 0 0 0
    simp only [add_zero, smul_zero, hzero] at h
    exact h
  have hlin : solutionZeroTrace (cube 0 0) hD a ha (c • ξ + c' • η) 0 =
      c • solutionZeroTrace (cube 0 0) hD a ha ξ 0 + c' • solutionZeroTrace (cube 0 0) hD a ha η 0 := by
    have h := Model.solutionZeroTrace_smul_add hD ha c ξ (c' • η) 0 0
    simp only [smul_zero, add_zero] at h
    rw [h, hsm]
  unfold solutionGrad
  rw [hlin]
  simp only [map_add, map_smul]
  filter_upwards [Lp.coeFn_add (c • hilbertVectorL2ToVectorL2 (DivergenceFormProcess.Form.ZeroTraceSobolev.gradient
      (solutionZeroTrace (cube 0 0) hD a ha ξ 0))) (c' • hilbertVectorL2ToVectorL2
      (DivergenceFormProcess.Form.ZeroTraceSobolev.gradient (solutionZeroTrace (cube 0 0) hD a ha η 0))),
    Lp.coeFn_smul c (hilbertVectorL2ToVectorL2 (DivergenceFormProcess.Form.ZeroTraceSobolev.gradient
      (solutionZeroTrace (cube 0 0) hD a ha ξ 0))),
    Lp.coeFn_smul c' (hilbertVectorL2ToVectorL2 (DivergenceFormProcess.Form.ZeroTraceSobolev.gradient
      (solutionZeroTrace (cube 0 0) hD a ha η 0)))] with x h1 h2 h3
  simp only [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_add]
  abel

/-- `ξ ↦ ∇u^ν_0[ξ]` is a.e. linear on `D`. -/
theorem ivbal_grad_comb (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (c c' : ℝ) (ξ η : Vec d) :
    ivbalGrad ν ω (c • ξ + c' • η) =ᵐ[volume.restrict D]
      fun x ↦ c • ivbalGrad ν ω ξ x + c' • ivbalGrad ν ω η x :=
  ivbal_grad_comb_aux _ _ c c' ξ η

/-- `𝟙_D ∂_i (u^{ν_n}_0[ξ] - ℓ_ξ)`, the `i`-th component of `𝟙_D (J^{ν_n}_0 - Id) ξ`. -/
@[expose] noncomputable def ivbalF (σ₀ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) (n : ℕ)
    (i : Fin d) : Vec d → ℝ :=
  Set.indicator D fun x ↦ ivbalGrad (ivbalNu σ₀ n) ω ξ x i - ξ i

/-- `ivbalF` is a.e. linear in the slope. -/
theorem ivbalF_comb (σ₀ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (c c' : ℝ) (ξ η : Vec d) (n : ℕ)
    (i : Fin d) : ivbalF σ₀ ω (c • ξ + c' • η) n i =ᵐ[volume]
      fun x ↦ c * ivbalF σ₀ ω ξ n i x + c' * ivbalF σ₀ ω η n i x := by
  have h : (fun x ↦ ivbalGrad (ivbalNu σ₀ n) ω (c • ξ + c' • η) x i - (c • ξ + c' • η) i) =ᵐ[volume.restrict D]
      fun x ↦ c * (ivbalGrad (ivbalNu σ₀ n) ω ξ x i - ξ i) + c' * (ivbalGrad (ivbalNu σ₀ n) ω η x i - η i) := by
    filter_upwards [ivbal_grad_comb (ivbalNu σ₀ n) ω c c' ξ η] with x hx
    rw [hx]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ((ae_eq_restrict_iff_indicator_ae_eq (cube_isDomain (0 : Vec d) 0).1.measurableSet).1 h).trans
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ D <;> simp [ivbalF, Set.indicator_of_mem, hx]

/-- The increments of `ivbalF` are summable in `H^{-s}`, and those of `𝟙_D u^{ν_n}` in `H^{1-s}`. -/
private def ivbalSumm (s : ℝ) (σ₀ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) : Prop :=
  ∃ t τ : ℕ → ℝ, Summable t ∧ Summable τ ∧ (∀ n i, HasSobolevNormLE (-s)
    (fun x ↦ ivbalF σ₀ ω ξ n i x - ivbalF σ₀ ω ξ (n + 1) i x) (t n)) ∧
    ∀ n, HasSobolevNormLE (1 - s) (Set.indicator D fun x ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x -
      ivlim_sol 0 ξ ω (ivbalNu σ₀ (n + 1)) x) (τ n)

private theorem ivbalSumm_comb {s : ℝ} {σ₀ : {v : ℝ // 0 < v}} {ω : ℤ → ShellField d} {ξ η : Vec d}
    (hξ : ivbalSumm s σ₀ ω ξ) (hη : ivbalSumm s σ₀ ω η) (c c' : ℝ) : ivbalSumm s σ₀ ω (c • ξ + c' • η) := by
  obtain ⟨t, τ, ht, hτ, hdt, hlt⟩ := hξ
  obtain ⟨t', τ', ht', hτ', hdt', hlt'⟩ := hη
  refine ⟨fun n ↦ |c| * t n + |c'| * t' n, fun n ↦ |c| * τ n + |c'| * τ' n,
    (ht.mul_left _).add (ht'.mul_left _), (hτ.mul_left _).add (hτ'.mul_left _), fun n i ↦ ?_, fun n ↦ ?_⟩
  · refine ivflux_hasSobolevNormLE_congr (ivreg_hasSobolevNormLE_lin c c' (hdt n i) (hdt' n i)) ?_
    filter_upwards [ivbalF_comb σ₀ ω c c' ξ η n i, ivbalF_comb σ₀ ω c c' ξ η (n + 1) i] with x h1 h2
    rw [h1, h2]
    ring
  · refine ivflux_hasSobolevNormLE_congr (ivreg_hasSobolevNormLE_lin c c' (hlt n) (hlt' n)) ?_
    have h1 := ivlim_sol_comb 0 ω (ivbalNu σ₀ n) c c' ξ η
    have h2 := ivlim_sol_comb 0 ω (ivbalNu σ₀ (n + 1)) c c' ξ η
    have hP : ∀ᵐ x ∂volume.restrict D, ivlim_sol 0 (c • ξ + c' • η) ω (ivbalNu σ₀ n) x =
        c * ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x + c' * ivlim_sol 0 η ω (ivbalNu σ₀ n) x ∧
        ivlim_sol 0 (c • ξ + c' • η) ω (ivbalNu σ₀ (n + 1)) x =
        c * ivlim_sol 0 ξ ω (ivbalNu σ₀ (n + 1)) x + c' * ivlim_sol 0 η ω (ivbalNu σ₀ (n + 1)) x := by
      filter_upwards [h1, h2] with x a b
      exact ⟨a, b⟩
    filter_upwards [(ae_restrict_iff' (cube_isDomain (0 : Vec d) 0).1.measurableSet).1 hP] with x hx
    by_cases hxD : x ∈ D
    · obtain ⟨hx1, hx2⟩ := hx hxD
      simp only [Set.indicator_of_mem hxD, hx1, hx2]
      ring
    · simp [Set.indicator_of_notMem hxD]

/-- On `Ω₂` the bounds `ivbalT` of (e.inv.cauchy) along `ν_n` are summable for the coordinate slopes. -/
private theorem ivbal_summable_T (M : ABKModel d) (σ₀ : {v : ℝ // 0 < v}) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbalEvent M σ₀) (a : Fin d) {C : ℝ} (hC : 0 ≤ C) :
    Summable fun n ↦ ivbalT M C (ivbalNu σ₀ n) (ivbalNu σ₀ (n + 1)) ω (Pi.single a 1) := by
  have hv : 0 ≤ vecNorm (Pi.single a 1 : Vec d) := by unfold vecNorm; positivity
  refine ((ENNReal.summable_toReal (hω.2.2.2.1 a)).mul_left ((C * vecNorm (Pi.single a 1 : Vec d)) ^
    (1 - ivbalTheta M.gamma) * (2 * Real.pi) ^ ivbalTheta M.gamma)).congr fun k ↦ ?_
  have hA := add_nonneg (ivbalRoot_nonneg M (ivbalExp M) (ivbalNu σ₀ k) ω)
    (ivbalRoot_nonneg M (ivbalExp M) (ivbalNu σ₀ (k + 1)) ω)
  have hAmp : (ivbalAmp M σ₀ k ω).toReal = ivbalRoot M (ivbalExp M) (ivbalNu σ₀ k) ω +
      ivbalRoot M (ivbalExp M) (ivbalNu σ₀ (k + 1)) ω := ENNReal.toReal_ofReal hA
  have hΔ : ivbalDiff (ivbalNu σ₀ k) (ivbalNu σ₀ (k + 1)) ω (Pi.single a 1) = ivbalDelta σ₀ a k ω := rfl
  simp only [ivbalT, ivbalTerm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, hAmp, hΔ]
  rw [mul_comm (_ + _) (vecNorm _), ← mul_assoc C, Real.mul_rpow (mul_nonneg hC hv) hA,
    Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]
  ring

/-- **`sup_n ‖1_D ∂_i w^{ν_n}[e_a]‖_{H^{-s₀}} < ∞` on `Ω₂`** (07:206-217), `s₀ = 3γ/4`: `(e.inv.negative)`
at `n = 0` and the summable increments of `(e.inv.cauchy)`. -/
theorem ivbal_negative_bound (M : ABKModel d) (hγ : 0 < M.gamma) (hγ1 : M.gamma ≤ 1)
    (σ₀ : {v : ℝ // 0 < v}) {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (a : Fin d) :
    ∃ B : ℝ, ∀ (n : ℕ) (i : Fin d), HasSobolevNormLE (-(3 * M.gamma / 4))
      (Set.indicator D fun x ↦ solutionGrad (cube 0 0) (cube_isDomain 0 0)
        (coeffField (ivbalNu σ₀ n).1 0 ω)
        (coeffField_isUniformlyElliptic (ivbalNu σ₀ n).2 0 ω (cube_isDomain 0 0).2.1)
        (Pi.single a 1) 0 x i - (Pi.single a 1 : Vec d) i) B := by
  obtain ⟨C0, C1, C2, -, hC1, -, hb⟩ := ivbal_diff_bounds M ⟨hγ, hγ1⟩
  have h n := hb (ivbalNu σ₀ n) (ivbalNu σ₀ (n + 1)) ω (Pi.single a 1) (hω.2.1 n) (hω.2.1 (n + 1))
  set t : ℕ → ℝ := fun n ↦ ivbalT M C1 (ivbalNu σ₀ n) (ivbalNu σ₀ (n + 1)) ω (Pi.single a 1) with ht
  have hts : Summable t := ivbal_summable_T M σ₀ hω a hC1
  set A : ℝ := C0 * (ivbalRoot M (ivbalExp M) (ivbalNu σ₀ 0) ω * vecNorm (Pi.single a 1 : Vec d)) +
    vecNorm (Pi.single a 1 : Vec d) * C2 with hA
  have hind : ∀ n i, HasSobolevNormLE (-(3 * M.gamma / 4))
      (Set.indicator D fun x ↦ ivbalGrad (ivbalNu σ₀ n) ω (Pi.single a 1) x i)
      (A + ∑ k ∈ Finset.range n, t k) := by
    intro n i
    induction n with
    | zero => simpa using (h 0).2.2 i
    | succ n ih =>
      have e : (Set.indicator D fun x ↦ ivbalGrad (ivbalNu σ₀ (n + 1)) ω (Pi.single a 1) x i) =
          (Set.indicator D fun x ↦ ivbalGrad (ivbalNu σ₀ n) ω (Pi.single a 1) x i) -
            Set.indicator D fun x ↦ ivbalGrad (ivbalNu σ₀ n) ω (Pi.single a 1) x i -
              ivbalGrad (ivbalNu σ₀ (n + 1)) ω (Pi.single a 1) x i := by
        funext x
        by_cases hx : x ∈ D <;> simp [hx]
      rw [e, Finset.sum_range_succ, ← add_assoc]
      exact ivneg_hasSobolevNormLE_sub ih ((h n).1 i)
  obtain ⟨C3, hC3⟩ := ivflux_hasSobolevNormLE_of_memLp (s := -(3 * M.gamma / 4)) (by linarith)
    (memLp_indicator_const 2 (cube_isDomain (0 : Vec d) 0).1.measurableSet (1 : ℝ)
      (Or.inr (cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top.ne))
  refine ⟨A + (∑' k, t k) + |C3|, fun n i ↦ ?_⟩
  have hξ : |(Pi.single a 1 : Vec d) i| ≤ 1 := by
    rcases eq_or_ne i a with rfl | hia <;> simp [*]
  refine ivflux_hasSobolevNormLE_congr (ivreg_hasSobolevNormLE_le
    (ivreg_hasSobolevNormLE_lin (1 : ℝ) (-(Pi.single a 1 : Vec d) i) (hind n i) hC3) ?_)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · rw [abs_one, one_mul, abs_neg]
    refine add_le_add (add_le_add le_rfl (hts.sum_le_tsum _ fun k _ ↦ ?_)) ?_
    · exact ivbalT_nonneg M hC1 _ _ ω _
    · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans
        (mul_le_of_le_one_left (abs_nonneg _) hξ)
  · by_cases hx : x ∈ D <;> simp [ivbalGrad, hx, sub_eq_add_neg]

/-- Coordinate slopes: `(e.inv.cauchy)` and the series of `Ω₂`. -/
private theorem ivbal_increments_basis (M : ABKModel d) (hγ : 0 < M.gamma) (hγ1 : M.gamma ≤ 1)
    (σ₀ : {v : ℝ // 0 < v}) {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (a : Fin d) :
    ivbalSumm (3 * M.gamma / 4) σ₀ ω (Pi.single a 1) := by
  obtain ⟨C0, C1, C2, -, hC1, -, hb⟩ := ivbal_diff_bounds M ⟨hγ, hγ1⟩
  have h n := hb (ivbalNu σ₀ n) (ivbalNu σ₀ (n + 1)) ω (Pi.single a 1) (hω.2.1 n) (hω.2.1 (n + 1))
  have hts := ivbal_summable_T M σ₀ hω a hC1
  -- summability of the `L^∞` distances
  set θ := ivbalTheta M.gamma with hθ
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hR1 k : 1 ≤ ivbalRoot M (ivbalExp M) (ivbalNu σ₀ k) ω := by
    have hK1 : (1 : ℝ) ≤ (ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ k) ω).toReal := by
      have : (1 : ℝ≥0∞) ≤ ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ k) ω := by
        unfold ivcoarse_K
        exact le_self_add
      simpa using ENNReal.toReal_mono (hω.2.1 k) this
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 hK1) (ivpre_one_le_R M _ ω)
  have hΔs : Summable fun k ↦ (ivbalDelta σ₀ a k ω).toReal := by
    have hp : Summable fun k ↦ (ivbalDelta σ₀ a k ω).toReal ^ θ := by
      refine (ENNReal.summable_toReal (hω.2.2.2.1 a)).of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
      have h1 : 1 ≤ (ivbalAmp M σ₀ k ω).toReal := by
        have hAmp : (ivbalAmp M σ₀ k ω).toReal = ivbalRoot M (ivbalExp M) (ivbalNu σ₀ k) ω +
            ivbalRoot M (ivbalExp M) (ivbalNu σ₀ (k + 1)) ω :=
          ENNReal.toReal_ofReal (add_nonneg (ivbalRoot_nonneg M _ _ ω) (ivbalRoot_nonneg M _ _ ω))
        rw [hAmp]; linarith [hR1 k, hR1 (k + 1)]
      simp only [ivbalTerm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← hθ]
      exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow h1 (by linarith))
    refine Summable.of_norm_bounded_eventually_nat hp ?_
    filter_upwards [hp.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)] with k hk
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    calc (ivbalDelta σ₀ a k ω).toReal = ((ivbalDelta σ₀ a k ω).toReal ^ θ) ^ θ⁻¹ :=
          (Real.rpow_rpow_inv ENNReal.toReal_nonneg hθ0.ne').symm
      _ ≤ (ivbalDelta σ₀ a k ω).toReal ^ θ := by
          calc _ ≤ ((ivbalDelta σ₀ a k ω).toReal ^ θ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge' (by positivity) hk.le zero_le_one
                  (by rw [one_le_inv₀ hθ0]; exact hθ1.le)
            _ = _ := Real.rpow_one _
  refine ⟨_, _, hts, hΔs.add (hts.mul_left (Real.sqrt d)), fun n i ↦ ?_, fun n ↦ (h n).2.1⟩
  refine ivflux_hasSobolevNormLE_congr ((h n).1 i) (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ D <;> simp [ivbalF, hx]

/-- **Summable increments** (07:211-215): on `Ω₂`, for every slope `ξ`, the increments of
`𝟙_D ∂_i w^{ν_n}_ξ` are bounded in `H^{-s₀}` and those of `𝟙_D u^{ν_n}_ξ` in `H^{1-s₀}`
(`(e.inv.lift)`) by summable sequences. -/
theorem ivbal_increments (M : ABKModel d) (hγ : 0 < M.gamma) (hγ1 : M.gamma ≤ 1)
    (σ₀ : {v : ℝ // 0 < v}) {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (ξ : Vec d) :
    ∃ t τ : ℕ → ℝ, Summable t ∧ Summable τ ∧ (∀ n i, HasSobolevNormLE (-(3 * M.gamma / 4))
      (fun x ↦ ivbalF σ₀ ω ξ n i x - ivbalF σ₀ ω ξ (n + 1) i x) (t n)) ∧
      ∀ n, HasSobolevNormLE (1 - 3 * M.gamma / 4) (Set.indicator D fun x ↦ ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x -
        ivlim_sol 0 ξ ω (ivbalNu σ₀ (n + 1)) x) (τ n) := by
  exact ivbal_basis_induction (P := ivbalSumm (3 * M.gamma / 4) σ₀ ω) (fun c c' _ _ h h' ↦ ivbalSumm_comb h h' c c')
    (ivbal_increments_basis M hγ hγ1 σ₀ hω) ξ

end IntermittentField
