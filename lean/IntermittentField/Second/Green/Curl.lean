module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import SpontaneousStochasticity.Newton.Radial

/-! # The Newtonian kernel is curl free

`sections/10-second.tex:69` (Lemma 13.2(i), the Newtonian part). The kernel `x ↦ |x|^{-d} x` (the gradient of
the fundamental solution, up to the area of the sphere) has vanishing distributional curl:
`∫ |x|^{-d} (x_i ∂_jψ - x_j ∂_iψ) dx = 0` for `ψ ∈ C¹_c`. The proof differentiates `∫ (ψ∘R_t - ψ) |x|^{-d}` at
`t = 0`, where `R_t` is the rotation by `t` in the plane of the coordinates `i`, `j`: the integral vanishes
for every `t` since `R_t` preserves the Lebesgue measure and the weight.
-/

open MeasureTheory SpontaneousStochasticity.Newton

public section

namespace IntermittentField

variable {d : ℕ}

/-- rotation by angle `t` in the plane of coordinates `i`, `j`. -/
private noncomputable def sgRotLin (i j : Fin d) (t : ℝ) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := x + (Real.cos t - 1) • (x i • EuclideanSpace.single i (1:ℝ) + x j • EuclideanSpace.single j (1:ℝ)) +
    Real.sin t • (x i • EuclideanSpace.single j (1:ℝ) - x j • EuclideanSpace.single i (1:ℝ))
  map_add' x y := by simp only [PiLp.add_apply]; module
  map_smul' c x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module

private theorem sgRotLin_apply (i j : Fin d) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    sgRotLin i j t x l = x l + (Real.cos t - 1) * ((if l = i then x i else 0) + (if l = j then x j else 0)) +
      Real.sin t * ((if l = j then x i else 0) - (if l = i then x j else 0)) := by
  simp [sgRotLin, PiLp.single_apply]
  split_ifs <;> ring


private theorem sgRotLin_norm (i j : Fin d) (hij : i ≠ j) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖sgRotLin i j t x‖ = ‖x‖ := by
  have h : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 = ∑ l, y l ^ 2 := fun y => by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have key : ∑ l, (sgRotLin i j t x l) ^ 2 = ∑ l, x l ^ 2 := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_add_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hij]
    · simp only [sgRotLin_apply, ite_true, hij, hij.symm, ite_false]
      have := Real.sin_sq_add_cos_sq t
      linear_combination (x i ^ 2 + x j ^ 2) * this
    · intro l _ hl
      simp [sgRotLin_apply, hl.1, hl.2]
  have h2 : ‖sgRotLin i j t x‖ ^ 2 = ‖x‖ ^ 2 := by rw [h, h, key]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2


/-- The rotation as a linear isometry equivalence of `E`. -/
private noncomputable def sgRot (i j : Fin d) (hij : i ≠ j) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (LinearIsometry.mk (sgRotLin i j t) (sgRotLin_norm i j hij t)).toLinearIsometryEquiv rfl


open Metric Set in
private theorem sgcurl_integrable (hd : 0 < d) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable φ)
    {L ρ : ℝ} (hL : 0 ≤ L) (hb : ∀ x, ‖φ x‖ ≤ L * ‖x‖) (hs : ∀ x, ρ < ‖x‖ → φ x = 0) :
    Integrable (fun x => φ x * (‖x‖ ^ d)⁻¹) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) => φ x * (‖x‖ ^ d)⁻¹) :=
    hm.mul (measurable_norm.pow_const d).inv
  refine (integrableOn_iff_integrable_of_support_subset (s := ball (0 : EuclideanSpace ℝ (Fin d)) (|ρ| + 1)) ?_).mp ?_
  · intro x hx
    refine mem_ball_zero_iff.mpr ?_
    by_contra hn
    refine hx ?_
    simp [hs x (by linarith [le_abs_self ρ, not_lt.1 hn])]
  · have hi := newton_radial_integrable (R := |ρ| + 1) hd (s := 0) zero_lt_one
    simp only [sub_zero] at hi
    refine (hi.const_mul L).mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_inv, norm_pow, norm_norm]
    by_cases hx : x = 0
    · subst hx
      simp only [norm_zero]
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · omega
      · rw [zero_pow h0.ne']
        simp only [inv_zero, mul_zero]
        exact mul_nonneg hL (Real.rpow_nonneg le_rfl _)
    · have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      have : ‖x‖ ^ (1 - (d : ℝ)) = ‖x‖ * (‖x‖ ^ d)⁻¹ := by
        rw [Real.rpow_sub hx', Real.rpow_one, Real.rpow_natCast, div_eq_mul_inv]
      rw [this, ← mul_assoc, mul_comm L]
      exact mul_le_mul_of_nonneg_right (by simpa [mul_comm] using hb x) (inv_nonneg.2 (pow_nonneg hx'.le _))


open Filter Topology in
/-- For a radial weight, the integral of `(ψ ∘ R - ψ) G` vanishes. -/
private theorem sgcurl_rot_integral_zero (hd : 0 < d) (i j : Fin d) (hij : i ≠ j) (t : ℝ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ x, (ψ (sgRotLin i j t x) - ψ x) * (‖x‖ ^ d)⁻¹ = 0 := by
  obtain ⟨L, hL⟩ := hψ.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨ρ, hρ0, hρ⟩ := hc.isBounded.exists_pos_norm_lt
  have hρ' : ∀ x : EuclideanSpace ℝ (Fin d), ρ < ‖x‖ → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hm => absurd (hρ x hm) (not_lt.2 hx.le))
  let R := sgRot i j hij t
  have hRn : ∀ x, ‖R x‖ = ‖x‖ := R.norm_map
  have hRx : ∀ x, R x = sgRotLin i j t x := fun _ => rfl
  simp only [← hRx]
  have hψc := hψ.continuous
  have hint : Integrable (fun x => (ψ (R x) - ψ x) * (‖x‖ ^ d)⁻¹) := by
    refine sgcurl_integrable hd ((hψc.comp R.continuous).sub hψc).measurable (L := 2 * L) (ρ := ρ)
      (by positivity) (fun x => ?_) (fun x hx => ?_)
    · calc ‖ψ (R x) - ψ x‖ ≤ L * dist (R x) x := by
            rw [← dist_eq_norm]; exact hL.dist_le_mul _ _
        _ ≤ L * (‖R x‖ + ‖x‖) := by
            gcongr; exact dist_le_norm_add_norm _ _
        _ = 2 * L * ‖x‖ := by rw [hRn]; ring
    · rw [hρ' x hx, hρ' (R x) (by rwa [hRn]), sub_self]
  set g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x =>
    if 1 / ((n : ℝ) + 1) ≤ ‖x‖ then (‖x‖ ^ d)⁻¹ else 0 with hg
  have hgR : ∀ n x, g n (R x) = g n x := fun n x => by simp [hg, hRn]
  have hgb : ∀ n x, ‖g n x‖ ≤ ((n : ℝ) + 1) ^ d := fun n x => by
    simp only [hg]
    split_ifs with h
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [norm_inv, norm_pow, norm_norm]
      have h1 : (1 / ((n : ℝ) + 1)) ^ d ≤ ‖x‖ ^ d := pow_le_pow_left₀ hpos.le h d
      have h2 := inv_anti₀ (by positivity) h1
      simpa [one_div, inv_pow] using h2
    · rw [norm_zero]; positivity
  have hgm : ∀ n, Measurable (g n) := fun n =>
    Measurable.ite (measurableSet_le measurable_const measurable_norm)
      (measurable_norm.pow_const d).inv measurable_const
  have hψi : Integrable ψ := hψc.integrable_of_hasCompactSupport hc
  have hψRi : Integrable (fun x => ψ (R x)) :=
    (R.measurePreserving.integrable_comp_emb R.toHomeomorph.measurableEmbedding).2 hψi
  have hz : ∀ n : ℕ, ∫ x, (if 1 / ((n : ℝ) + 1) ≤ ‖x‖ then (ψ (R x) - ψ x) * (‖x‖ ^ d)⁻¹ else 0) = 0 := by
    intro n
    have e1 : ∀ x, (if 1 / ((n : ℝ) + 1) ≤ ‖x‖ then (ψ (R x) - ψ x) * (‖x‖ ^ d)⁻¹ else 0) =
        ψ (R x) * g n x - ψ x * g n x := fun x => by
      simp only [hg]; split_ifs <;> ring
    simp_rw [e1]
    rw [integral_sub (hψRi.mul_bdd (hgm n).aestronglyMeasurable (Filter.Eventually.of_forall (hgb n)))
      (hψi.mul_bdd (hgm n).aestronglyMeasurable (Filter.Eventually.of_forall (hgb n))), sub_eq_zero]
    have := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding (fun y => ψ y * g n y)
    simpa [hgR] using this
  have hlim : Tendsto (fun n : ℕ => ∫ x, (if 1 / ((n : ℝ) + 1) ≤ ‖x‖ then (ψ (R x) - ψ x) * (‖x‖ ^ d)⁻¹ else 0))
      atTop (𝓝 (∫ x, (ψ (R x) - ψ x) * (‖x‖ ^ d)⁻¹)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hint.norm (fun n => ?_) ?_
    · exact (Measurable.ite (measurableSet_le measurable_const measurable_norm)
        (((hψc.comp R.continuous).sub hψc).measurable.mul (measurable_norm.pow_const d).inv)
        measurable_const).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    · refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x = 0
      · subst hx
        simp [R, map_zero]
      · have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hpos)] with n hn
        simp only [hn.le, ↓reduceIte]
  exact tendsto_nhds_unique hlim (by simp only [hz]; exact tendsto_const_nhds)


private theorem sgRotLin_def (i j : Fin d) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sgRotLin i j t x = x + (Real.cos t - 1) • (x i • EuclideanSpace.single i (1:ℝ) + x j • EuclideanSpace.single j (1:ℝ)) +
    Real.sin t • (x i • EuclideanSpace.single j (1:ℝ) - x j • EuclideanSpace.single i (1:ℝ)) := rfl

private theorem sgcurl_vec_norm (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) (c₁ c₂ : ℝ) (h1 : |c₁| ≤ 1) (h2 : |c₂| ≤ 1) :
    ‖c₁ • (x i • EuclideanSpace.single i (1:ℝ) + x j • EuclideanSpace.single j (1:ℝ)) +
      c₂ • (x i • EuclideanSpace.single j (1:ℝ) - x j • EuclideanSpace.single i (1:ℝ))‖ ≤ 4 * ‖x‖ := by
  have hi : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
  have hj : ‖x j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j
  have e1 : ∀ (k : Fin d), ‖EuclideanSpace.single k (1:ℝ)‖ = 1 := fun k => by simp
  calc _ ≤ ‖c₁ • (x i • EuclideanSpace.single i (1:ℝ) + x j • EuclideanSpace.single j (1:ℝ))‖ +
      ‖c₂ • (x i • EuclideanSpace.single j (1:ℝ) - x j • EuclideanSpace.single i (1:ℝ))‖ := norm_add_le _ _
    _ ≤ (‖x i‖ + ‖x j‖) + (‖x i‖ + ‖x j‖) := by
        gcongr
        · rw [norm_smul]
          calc _ ≤ 1 * ‖x i • EuclideanSpace.single i (1:ℝ) + x j • EuclideanSpace.single j (1:ℝ)‖ := by
                gcongr; simpa using h1
            _ ≤ _ := by
                rw [one_mul]
                refine (norm_add_le _ _).trans ?_
                simp [norm_smul, e1]
        · rw [norm_smul]
          calc _ ≤ 1 * ‖x i • EuclideanSpace.single j (1:ℝ) - x j • EuclideanSpace.single i (1:ℝ)‖ := by
                gcongr; simpa using h2
            _ ≤ _ := by
                rw [one_mul]
                refine (norm_sub_le _ _).trans ?_
                simp [norm_smul, e1]
    _ ≤ 4 * ‖x‖ := by linarith


private noncomputable def sgA (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x i • EuclideanSpace.single i (1:ℝ) + x j • EuclideanSpace.single j (1:ℝ)

private noncomputable def sgB (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x i • EuclideanSpace.single j (1:ℝ) - x j • EuclideanSpace.single i (1:ℝ)

private theorem sgA_cont (i j : Fin d) : Continuous (sgA i j : EuclideanSpace ℝ (Fin d) → _) := by
  unfold sgA; fun_prop

private theorem sgB_cont (i j : Fin d) : Continuous (sgB i j : EuclideanSpace ℝ (Fin d) → _) := by
  unfold sgB; fun_prop

private theorem sgRotLin_hasDerivAt (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun t => sgRotLin i j t x) ((-Real.sin t) • sgA i j x + Real.cos t • sgB i j x) t := by
  have := (((hasDerivAt_const t x).add (((Real.hasDerivAt_cos t).sub_const 1).smul_const (sgA i j x))).add
      ((Real.hasDerivAt_sin t).smul_const (sgB i j x)))
  have h2 : (fun t => sgRotLin i j t x) = ((fun _ => x) + fun y => (Real.cos y - 1) • sgA i j x) + fun y => Real.sin y • sgB i j x := by
    funext y; rfl
  rw [h2]
  simpa using this

private theorem sgcurl_bound (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖(-Real.sin t) • sgA i j x + Real.cos t • sgB i j x‖ ≤ 4 * ‖x‖ :=
  sgcurl_vec_norm i j x (-Real.sin t) (Real.cos t) (by simpa using Real.abs_sin_le_one t)
    (Real.abs_cos_le_one t)


open Filter Topology in
/-- The Newtonian kernel is curl free: `∫ |x|^{-d} (x_i ∂_jψ - x_j ∂_iψ) = 0` for `ψ ∈ C¹_c`. -/
theorem sgcurl_kernel (hd : 0 < d) (i j : Fin d) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ x, (‖x‖ ^ d)⁻¹ * (x i * fderiv ℝ ψ x (EuclideanSpace.single j (1:ℝ)) -
      x j * fderiv ℝ ψ x (EuclideanSpace.single i (1:ℝ))) = 0 := by
  by_cases hij : i = j
  · subst hij; simp only [sub_self, mul_zero, integral_zero]
  have hψc := hψ.continuous
  have hcont : ∀ t, Continuous (sgRotLin i j t) := fun t => (sgRot i j hij t).continuous
  have hF0 : ∀ t, ∫ x, (ψ (sgRotLin i j t x) - ψ x) * (‖x‖ ^ d)⁻¹ = 0 := fun t =>
    sgcurl_rot_integral_zero hd i j hij t hψ hc
  obtain ⟨M, hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv one_ne_zero)
  obtain ⟨ρ, hρ0, hρ⟩ := hc.isBounded.exists_pos_norm_lt
  have hfd0 : ∀ y : EuclideanSpace ℝ (Fin d), ρ < ‖y‖ → fderiv ℝ ψ y = 0 := fun y hy =>
    fderiv_of_notMem_tsupport ℝ (fun hm => absurd (hρ y hm) (not_lt.2 hy.le))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hbd : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      (if ‖x‖ ≤ ρ then 4 * M * ‖x‖ else 0) * (‖x‖ ^ d)⁻¹) := by
    refine sgcurl_integrable hd (Measurable.ite (measurableSet_le measurable_norm measurable_const)
      (measurable_const.mul measurable_norm) measurable_const) (L := 4 * M) (ρ := ρ) (by positivity)
      (fun x => ?_) (fun x hx => by simp [not_le.2 hx])
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
    · rw [norm_zero]; positivity
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t x => (ψ (sgRotLin i j t x) - ψ x) * (‖x‖ ^ d)⁻¹)
    (F' := fun t x => fderiv ℝ ψ (sgRotLin i j t x) ((-Real.sin t) • sgA i j x + Real.cos t • sgB i j x) *
      (‖x‖ ^ d)⁻¹)
    (x₀ := 0) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => ?_) ?_ ?_ ?_ hbd ?_
  · have h1 : (fun t => ∫ x, (ψ (sgRotLin i j t x) - ψ x) * (‖x‖ ^ d)⁻¹) = fun _ => 0 := funext hF0
    rw [h1] at hder
    have h2 := hder.2.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
    rw [← h2]
    congr 1; funext x
    have e0 : sgRotLin i j 0 x = x := by simp [sgRotLin_def]
    simp only [e0, Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, zero_add, one_smul, sgB, map_sub, map_smul,
      smul_eq_mul]
    ring
  · exact (((hψc.comp (hcont t)).sub hψc).measurable.mul (measurable_norm.pow_const d).inv).aestronglyMeasurable
  · simp [sgRotLin_def]
  · have h1 : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
        fderiv ℝ ψ (sgRotLin i j 0 x) ((-Real.sin 0) • sgA i j x + Real.cos 0 • sgB i j x) :=
      ((hψ.continuous_fderiv one_ne_zero).comp (hcont 0)).clm_apply
        (by have := sgA_cont i j; have := sgB_cont i j; fun_prop)
    exact (h1.measurable.mul (measurable_norm.pow_const d).inv).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x t _ => ?_
    have hn : ‖sgRotLin i j t x‖ = ‖x‖ := (sgRot i j hij t).norm_map x
    by_cases hx : ‖x‖ ≤ ρ
    · simp only [hx, ↓reduceIte]; rw [norm_mul, norm_inv, norm_pow, norm_norm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc _ ≤ ‖fderiv ℝ ψ (sgRotLin i j t x)‖ * ‖(-Real.sin t) • sgA i j x + Real.cos t • sgB i j x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * (4 * ‖x‖) := mul_le_mul (hM _) (sgcurl_bound i j x t) (norm_nonneg _) hM0
        _ = _ := by ring
    · simp only [hx, ↓reduceIte, hfd0 _ (by rw [hn]; exact not_le.1 hx)]; simp
  · refine Filter.Eventually.of_forall fun x t _ => ?_
    have h1 := ((hψ.differentiable one_ne_zero (sgRotLin i j t x)).hasFDerivAt).comp_hasDerivAt t
      (sgRotLin_hasDerivAt i j x t)
    exact (h1.sub_const (ψ x)).mul_const _

end IntermittentField