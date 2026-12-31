module

public import QuenchedIntermittency.Flat.Holder.Compact
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.ProperSpace
public import QuenchedIntermittency.Frozen.Defs.Flat_instCoeFunSubtypeQiHolderSpaceElemForallFinRealQiholder_DbarHDivOfNatMemSubmoduleQiLittleHolderForall
public import QuenchedIntermittency.Frozen.Defs.Flat_instCompleteSpaceSubtypeQiHolderSpaceElemForallFinRealQiholder_DbarHDivOfNatMemSubmoduleQiLittleHolder

/-! # The little Hölder space `h^{0,1/2}(D̄)` (`07-flat.tex`, before Proposition 9.2)

`qiLittleHolder d` is the closure `X` of `C^∞(D̄)` in `C^{0,1/2}(D̄)`, `D̄ = [-1/2, 1/2]^d`, with
the norm `‖u‖_∞ + [u]_{1/2}`; the metric of `D̄` is the sup metric of `Fin d → ℝ`. It is a separable
Banach algebra. Every `α`-Hölder function with `α > 1/2` belongs to it (clamp to the cube, mollify
and interpolate), and bounded sets of `C^{0,α}(D̄)`, `α > 1/2`, are compact in it. -/

public noncomputable section

open Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff Convolution

namespace QuenchedIntermittency.Flat

variable {d : ℕ} {α : ℝ}

/-- On the cube an `α`-Hölder bound gives the `β`-Hölder bound with the same constant, `β ≤ α`. -/
theorem qiholder_cube_holder_mono {β L : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) (hL0 : 0 ≤ L)
    {f : qiholder_Dbar d → ℝ} (hL : ∀ x y, |f x - f y| ≤ L * dist x y ^ α) (x y : qiholder_Dbar d) :
    |f x - f y| ≤ L * dist x y ^ β := by
  have hx : dist (x : Fin d → ℝ) 0 ≤ 1 / 2 := x.2
  have hy : dist (y : Fin d → ℝ) 0 ≤ 1 / 2 := y.2
  have h1 : dist x y ≤ 1 := by
    rw [Subtype.dist_eq]
    linarith [dist_triangle_right (x : Fin d → ℝ) y 0]
  exact (hL x y).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h1 hβ hβα) hL0)

private theorem qiholder_abs_integral_bump_le (φ : ContDiffBump (0 : Fin d → ℝ))
    {g : (Fin d → ℝ) → ℝ} {C : ℝ} (h : ∀ t, ‖t‖ < φ.rOut → |g t| ≤ C) :
    |∫ t, φ.normed volume t * g t| ≤ C := by
  have hi : Integrable (fun t ↦ φ.normed volume t * C) volume := φ.integrable_normed.mul_const C
  have hb : ∀ t, ‖φ.normed volume t * g t‖ ≤ φ.normed volume t * C := by
    intro t
    rw [norm_mul, Real.norm_of_nonneg (φ.nonneg_normed t), Real.norm_eq_abs]
    by_cases ht : φ.normed volume t = 0
    · simp [ht]
    have : t ∈ Metric.ball (0 : Fin d → ℝ) φ.rOut := by
      rw [← φ.support_normed_eq (μ := volume)]; exact ht
    exact mul_le_mul_of_nonneg_left (h t (mem_ball_zero_iff.1 this)) (φ.nonneg_normed t)
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall hb)).trans_eq ?_
  rw [integral_mul_const, φ.integral_normed, one_mul]

/-- A function of `C^{0,α}(D̄)`, `α > 1/2`, belongs to `h^{0,1/2}(D̄)`. -/
theorem qiholder_mem_little (hα : 1 / 2 < α) (u : qiHolderSpace (qiholder_Dbar d) (1 / 2)) {L : ℝ}
    (hL : ∀ x y, |u x - u y| ≤ L * dist x y ^ α) : u ∈ qiholder_little d := by
  have hα0 : 0 < α := by linarith
  have hL' : ∀ x y, |u x - u y| ≤ max L 0 * dist x y ^ α := fun x y ↦
    (hL x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg dist_nonneg _))
  have hL0 : 0 ≤ max L 0 := le_max_right _ _
  generalize max L 0 = L at hL' hL0
  -- extension to `ℝ^d` by clamping every coordinate to `[-1/2, 1/2]`
  have hI : (-(1 / 2) : ℝ) ≤ 1 / 2 := by norm_num
  have hmem : ∀ z : Fin d → ℝ, (fun i ↦ (Set.projIcc _ _ hI (z i) : ℝ)) ∈
      Metric.closedBall (0 : Fin d → ℝ) (1 / 2) := fun z ↦ by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    exact fun i ↦ abs_le.2 (Set.projIcc _ _ hI (z i)).2
  let π : (Fin d → ℝ) → qiholder_Dbar d := fun z ↦ ⟨_, hmem z⟩
  have hπ : ∀ z w, dist (π z) (π w) ≤ dist z w := fun z w ↦ by
    refine (dist_pi_le_iff dist_nonneg).2 fun i ↦ ?_
    have h := (LipschitzWith.projIcc hI).dist_le_mul (z i) (w i)
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq] at h
    exact h.trans (dist_le_pi_dist z w i)
  have hπx : ∀ x : qiholder_Dbar d, π x = x := fun x ↦ by
    refine Subtype.ext (funext fun i ↦ ?_)
    have hx : |(x : Fin d → ℝ) i| ≤ 1 / 2 :=
      (norm_le_pi_norm (x : Fin d → ℝ) i).trans (mem_closedBall_zero_iff.1 x.2)
    exact congrArg Subtype.val (Set.projIcc_of_mem hI (abs_le.1 hx))
  let F : (Fin d → ℝ) → ℝ := fun z ↦ u (π z)
  have hF : ∀ z w, |F z - F w| ≤ L * dist z w ^ α := fun z w ↦
    (hL' _ _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (hπ z w) hα0.le) hL0)
  have hFc : Continuous F := (qiholder_toBCF u).continuous.comp
    ((LipschitzWith.of_dist_le_mul (K := 1) fun z w ↦ by
      rw [NNReal.coe_one, one_mul]; exact hπ z w).continuous)
  -- mollification
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n ↦ by positivity
  let φ : ℕ → ContDiffBump (0 : Fin d → ℝ) := fun n ↦
    ⟨ε n / 2, ε n, half_pos (hε n), half_lt_self (hε n)⟩
  let G : ℕ → (Fin d → ℝ) → ℝ := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
  have hG : ∀ n x, G n x = ∫ t, (φ n).normed volume t * F (x - t) := fun n x ↦ rfl
  have hGs : ∀ n, ContDiff ℝ ∞ (G n) := fun n ↦
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      hFc.locallyIntegrable
  have hint : ∀ n x, Integrable (fun t ↦ (φ n).normed volume t * F (x - t)) volume := fun n x ↦
    ((φ n).continuous_normed.mul (hFc.comp (continuous_const.sub continuous_id)))
      |>.integrable_of_hasCompactSupport ((φ n).hasCompactSupport_normed.mul_right)
  have hGh : ∀ n x y, |G n x - G n y| ≤ L * dist x y ^ α := fun n x y ↦ by
    rw [hG, hG, ← integral_sub (hint n x) (hint n y)]
    simp_rw [← mul_sub]
    refine qiholder_abs_integral_bump_le _ fun t _ ↦ ?_
    simpa only [dist_sub_right] using hF (x - t) (y - t)
  have hGF : ∀ n x, |G n x - F x| ≤ L * ε n ^ α := fun n x ↦ by
    have e : G n x - F x = ∫ t, (φ n).normed volume t * (F (x - t) - F x) := by
      simp_rw [mul_sub]
      rw [integral_sub (hint n x) ((φ n).integrable_normed.mul_const _), integral_mul_const,
        (φ n).integral_normed, one_mul, hG]
    rw [e]
    refine qiholder_abs_integral_bump_le _ fun t ht ↦ (hF _ _).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg ?_ hα0.le) hL0)
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact ht.le
  -- the restrictions of the mollifications converge to `u` in `C^{0,1/2}`
  have hv : ∀ n (x y : qiholder_Dbar d), |G n x - G n y| ≤ L * dist x y ^ (1 / 2 : ℝ) :=
    fun n ↦ qiholder_cube_holder_mono (by norm_num) hα.le hL0 fun x y ↦ hGh n x y
  let v : ℕ → qiHolderSpace (qiholder_Dbar d) (1 / 2) := fun n ↦
    qiholder_ofBCF (BoundedContinuousFunction.mkOfCompact
      ⟨fun x : qiholder_Dbar d ↦ G n x, (hGs n).continuous.comp continuous_subtype_val⟩) (hv n)
  have hvm : ∀ n, v n ∈ qiholder_smooth d := fun n ↦ ⟨G n, hGs n, fun _ ↦ rfl⟩
  have hsup : ∀ n, ‖qiholder_toBCF (v n - u)‖ ≤ L * ε n ^ α := fun n ↦ by
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hL0 (Real.rpow_nonneg (hε n).le _))).2
      fun x ↦ ?_
    have h := hGF n x
    simp only [F, hπx] at h
    exact h
  have hsemi : ∀ n, qiholder_seminorm (v n - u) ≤
      (2 * ‖qiholder_toBCF (v n - u)‖) ^ (1 - (1 / 2) / α) * (2 * L) ^ ((1 / 2) / α) := fun n ↦ by
    refine qiholder_seminorm_le_interp (by norm_num) hα.le hα0 _ (by positivity) fun x y ↦ ?_
    change |(G n x - u x) - (G n y - u y)| ≤ _
    rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ?_
    rw [two_mul, add_mul]
    exact add_le_add (hGh n x y) (hL' x y)
  have h0 : Tendsto (fun n ↦ ‖qiholder_toBCF (v n - u)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hsup ?_
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const
      (Or.inr hα0.le)).const_mul L
    rwa [Real.zero_rpow hα0.ne', mul_zero] at h
  have hθ : 0 < 1 - (1 / 2) / α := sub_pos.2 ((div_lt_one hα0).2 hα)
  have hlim : Tendsto v atTop (𝓝 u) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun n ↦ ‖qiholder_toBCF (v n - u)‖ +
        (2 * ‖qiholder_toBCF (v n - u)‖) ^ (1 - (1 / 2) / α) * (2 * L) ^ ((1 / 2) / α))
      (fun n ↦ ?_) ?_)
    · rw [qiholder_norm_eq]
      exact add_le_add le_rfl (hsemi n)
    · have h := ((h0.const_mul 2).rpow_const (Or.inr hθ.le)).mul_const ((2 * L) ^ ((1 / 2) / α))
      rw [mul_zero, Real.zero_rpow hθ.ne', zero_mul] at h
      simpa using h0.add h
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hvm)

/-- The element of `h^{0,1/2}(D̄)` given by a bounded `α`-Hölder function, `α > 1/2`. -/
@[expose] def qiholder_mkLittle (hα : 1 / 2 < α) (f : qiholder_Dbar d → ℝ) {M L : ℝ}
    (hM : ∀ x, |f x| ≤ M) (hL0 : 0 ≤ L) (hL : ∀ x y, |f x - f y| ≤ L * dist x y ^ α) :
    qiLittleHolder d :=
  ⟨qiholder_mk (by norm_num : (0 : ℝ) < 1 / 2) f hM
      (qiholder_cube_holder_mono (by norm_num) hα.le hL0 hL),
    qiholder_mem_little hα _ hL⟩


theorem qiholder_norm_mkLittle_le (hα : 1 / 2 < α) (f : qiholder_Dbar d → ℝ) {M L : ℝ}
    (hM : ∀ x, |f x| ≤ M) (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |f x - f y| ≤ L * dist x y ^ α) :
    ‖qiholder_mkLittle hα f hM hL0 hL‖ ≤ M + L :=
  qiholder_norm_mk_le (by norm_num : (0 : ℝ) < 1 / 2) f hM
    (qiholder_cube_holder_mono (by norm_num) hα.le hL0 hL) hM0 hL0

private theorem qiholder_exists_lipschitz {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : qiholder_Dbar d, |f x - f y| ≤ C * dist x y ^ (1 : ℝ) := by
  obtain ⟨C, hC⟩ := hf.contDiffOn.exists_lipschitzOnWith (s := qiholder_Dbar d) one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨C, C.2, fun x y ↦ ?_⟩
  rw [Real.rpow_one, ← Real.dist_eq, Subtype.dist_eq]
  exact hC.dist_le_mul _ x.2 _ y.2


/-- `h^{0,1/2}(D̄)` is closed under multiplication. -/
theorem qiholder_mul_mem_little {u v : qiHolderSpace (qiholder_Dbar d) (1 / 2)}
    (hu : u ∈ qiholder_little d) (hv : v ∈ qiholder_little d) :
    qiholder_mul u v ∈ qiholder_little d := by
  refine map_mem_closure₂ (f := fun a b ↦ qiholder_mul a b)
    (qiholder_mul (K := qiholder_Dbar d) (α := 1 / 2)).continuous₂ hu hv ?_
  rintro a ⟨f, hf, ha⟩ b ⟨g, hg, hb⟩
  exact ⟨f * g, hf.mul hg, fun x ↦ by simp [ha x, hb x]⟩

private def qiholder_littleMulLeft (u : qiLittleHolder d) :
    qiLittleHolder d →L[ℝ] qiLittleHolder d :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨qiholder_mul u.1 v.1, qiholder_mul_mem_little u.2 v.2⟩
      map_add' := fun b c ↦ Subtype.ext (map_add (qiholder_mul u.1) b.1 c.1)
      map_smul' := fun r c ↦ Subtype.ext (map_smul (qiholder_mul u.1) r c.1) }
    ‖u‖ fun v ↦ qiholder_norm_mul_le u.1 v.1

private theorem qiholder_coe_littleMulLeft (u v : qiLittleHolder d) :
    (qiholder_littleMulLeft u v).1 = qiholder_mul u.1 v.1 := (rfl)

/-- Multiplication on `h^{0,1/2}(D̄)`, a continuous bilinear map with `‖u v‖ ≤ ‖u‖ ‖v‖`. -/
def qiholder_littleMul : qiLittleHolder d →L[ℝ] qiLittleHolder d →L[ℝ] qiLittleHolder d :=
  LinearMap.mkContinuous
    { toFun := qiholder_littleMulLeft (d := d)
      map_add' := fun a b ↦ ContinuousLinearMap.ext fun c ↦ Subtype.ext <| by
        rw [add_apply, Submodule.coe_add, qiholder_coe_littleMulLeft, qiholder_coe_littleMulLeft,
          qiholder_coe_littleMulLeft, Submodule.coe_add, map_add, add_apply]
      map_smul' := fun r a ↦ ContinuousLinearMap.ext fun c ↦ Subtype.ext <| by
        rw [RingHom.id_apply, smul_apply, Submodule.coe_smul, qiholder_coe_littleMulLeft,
          qiholder_coe_littleMulLeft, Submodule.coe_smul, map_smul, smul_apply] }
    1 fun u ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u)
        fun v ↦ qiholder_norm_mul_le u.1 v.1

@[simp] theorem qiholder_littleMul_apply (u v : qiLittleHolder d) (x : qiholder_Dbar d) :
    qiholder_littleMul u v x = u x * v x := by
  change qiholder_toBCF (qiholder_littleMulLeft u v).1 x = u x * v x
  rw [qiholder_coe_littleMulLeft, qiholder_mul_apply]

theorem qiholder_norm_littleMul_le (u v : qiLittleHolder d) :
    ‖qiholder_littleMul u v‖ ≤ ‖u‖ * ‖v‖ :=
  qiholder_norm_mul_le u.1 v.1

/-- `h^{0,1/2}(D̄)` is separable: it lies in the closure of a countable union of the compact sets
of bounded Lipschitz functions. -/
instance : SeparableSpace (qiLittleHolder d) := by
  let S : ℕ → Set (qiHolderSpace (qiholder_Dbar d) (1 / 2)) := fun n ↦
    {u | (∀ x, |u x| ≤ n) ∧ ∀ x y, |u x - u y| ≤ n * dist x y ^ (1 : ℝ)}
  have hS : IsSeparable (closure (⋃ n, S n)) :=
    (IsSeparable.iUnion fun n : ℕ ↦
      (qiholder_isCompact (K := qiholder_Dbar d) (α := 1) (β := 1 / 2) (by norm_num)
        (by norm_num) (n : ℝ) (n : ℝ)).isSeparable).closure
  have hsub : (qiholder_smooth d : Set (qiHolderSpace (qiholder_Dbar d) (1 / 2))) ⊆ ⋃ n, S n := by
    rintro u ⟨f, hf, hu⟩
    obtain ⟨C, -, hC⟩ := qiholder_exists_lipschitz (hf.of_le (by exact_mod_cast le_top))
    obtain ⟨n, hn⟩ := exists_nat_ge (max ‖u‖ C)
    refine Set.mem_iUnion.2 ⟨n, fun x ↦ (qiholder_abs_le u x).trans ((le_max_left _ _).trans hn),
      fun x y ↦ ?_⟩
    rw [hu x, hu y]
    exact (hC x y).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hn)
      (Real.rpow_nonneg dist_nonneg _))
  exact (hS.mono (closure_mono hsub)).separableSpace

/-- Bounded sets of `C^{0,α}(D̄)`, `α > 1/2`, are compact in `h^{0,1/2}(D̄)`. -/
theorem qiholder_isCompact_little (hα : 1 / 2 < α) (M L : ℝ) :
    IsCompact {u : qiLittleHolder d |
      (∀ x, |u x| ≤ M) ∧ ∀ x y, |u x - u y| ≤ L * dist x y ^ α} :=
  (qiholder_smooth d).isClosed_topologicalClosure.isClosedEmbedding_subtypeVal.isCompact_preimage
    (qiholder_isCompact (K := qiholder_Dbar d) (β := 1 / 2) (by norm_num) hα M L)

/-- An operator into `h^{0,1/2}(D̄)` that maps the unit ball into a bounded set of the Hölder
seminorm of exponent `α > 1/2` is compact. -/
theorem qiholder_isCompactOperator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] qiLittleHolder d) (hα : 1 / 2 < α) {C : ℝ}
    (h : ∀ z, ‖z‖ ≤ 1 → ∀ x y, |T z x - T z y| ≤ C * dist x y ^ α) : IsCompactOperator T := by
  refine ⟨_, qiholder_isCompact_little (d := d) hα ‖T‖ C,
    mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) fun z hz ↦ ?_⟩
  have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  refine ⟨fun x ↦ (qiholder_abs_le (T z).1 x).trans ?_, h z hz'⟩
  exact (T.le_opNorm z).trans (mul_le_of_le_one_right (norm_nonneg _) hz')

end QuenchedIntermittency.Flat
