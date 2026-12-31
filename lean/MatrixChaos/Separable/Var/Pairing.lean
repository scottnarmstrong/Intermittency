module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.chat
public import Mathlib.Probability.Moments.Variance
import MatrixChaos.Separable.Var.Mixed
import MatrixChaos.Separable.Var.SpatialL2
import MatrixChaos.Triadic.Mart.Spatial
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import MatrixChaos.Frozen.identDistrib_leftBrownian
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Brownian.Api.Separable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The spatial projection onto the separable Gaussian noise

The pointwise noise samples define a continuous map from space into probability
(L^2). Its Bochner integral against the test field is the linear projection
used in the variance comparison. This construction needs only the supplied
joint version of the chaos.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal InnerProductSpace

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}

omit [IsProbabilityMeasure P] in
private theorem test_memLp {U : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hU : ∀ i j, MemLp (fun ω => U ω i j) 2 P) (a e : Fin d → ℝ) :
    MemLp (fun ω => a ⬝ᵥ (U ω *ᵥ e)) 2 P := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact memLp_finsetSum _ fun i _ =>
    memLp_finsetSum _ fun j _ => ((hU i j).mul_const (e j)).const_mul (a i)

omit [IsProbabilityMeasure P] in
private theorem test_cross_moment {U V : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hU : ∀ i j, MemLp (fun ω => U ω i j) 2 P)
    (hV : ∀ k l, MemLp (fun ω => V ω k l) 2 P)
    {c : ℝ} (h : ∀ i j k l, (∫ ω, U ω i j * V ω k l ∂P) = c * chat d i j k l)
    (a b e : Fin d → ℝ) :
    (∫ ω, (a ⬝ᵥ (U ω *ᵥ e)) * (b ⬝ᵥ (V ω *ᵥ e)) ∂P) =
      c * (a ⬝ᵥ (Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l) *ᵥ b)) := by
  let k₁ (i j k l : Fin d) (ω : Ω) :=
    (a i * e j * (b k * e l)) * (U ω i j * V ω k l)
  have hi i j k l : Integrable (k₁ i j k l) P :=
    ((hU i j).integrable_mul (hV k l)).const_mul _
  have he (ω : Ω) : (a ⬝ᵥ (U ω *ᵥ e)) * (b ⬝ᵥ (V ω *ᵥ e)) =
      ∑ i, ∑ j, ∑ k, ∑ l, k₁ i j k l ω := by
    simp only [dotProduct, mulVec]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum Finset.univ (fun j => U ω i j * e j) (a i), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum Finset.univ (fun l => V ω k l * e l) (b k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [k₁]
    ring
  simp_rw [he, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ =>
      integrable_finsetSum _ (fun l _ => hi i j k l))))]
  have hl (i j k : Fin d) :
      (∫ ω, ∑ l, k₁ i j k l ω ∂P) = ∑ l, a i * e j * (b k * e l) * (c * chat d i j k l) := by
    rw [integral_finsetSum _ (fun l _ => hi i j k l)]
    simp only [k₁, integral_const_mul, h]
  have hk (i j : Fin d) :
      (∫ ω, ∑ k, ∑ l, k₁ i j k l ω ∂P) =
        ∑ k, ∑ l, a i * e j * (b k * e l) * (c * chat d i j k l) := by
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hi i j k l))]
    simp only [hl]
  have hj (i : Fin d) :
      (∫ ω, ∑ j, ∑ k, ∑ l, k₁ i j k l ω ∂P) =
        ∑ j, ∑ k, ∑ l, a i * e j * (b k * e l) * (c * chat d i j k l) := by
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ =>
      integrable_finsetSum _ (fun l _ => hi i j k l)))]
    simp only [hk]
  simp only [hj]
  simp only [dotProduct, mulVec, of_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem noise_kernel_continuous_right (hk : SatisfiesK1 k₀)
    (t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x => kernelK k₀ t x y) := by
  obtain ⟨C, hC⟩ := hk.2.1
  apply continuous_iff_continuousAt.mpr
  intro x
  simp only [ContinuousAt, kernelK, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  refine tendsto_integral_filter_of_norm_le_const
    (.of_forall fun z => (hk.1.comp (Real.continuous_exp.smul continuous_const)).aestronglyMeasurable)
    ⟨C, .of_forall fun z => .of_forall fun s => hC (Real.exp s • (z - y))⟩
    (.of_forall fun s => (show Continuous (fun z => k₀ (Real.exp s • (z - y))) from
      hk.1.comp (by fun_prop)).continuousAt.tendsto)

omit [IsProbabilityMeasure P] in
private theorem noise_test_continuous (hk : SatisfiesK1 k₀) (hk1 : k₀ 0 = 1)
    (t : ℝ≥0) {v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} (hv : Continuous v)
    (A : Matrix (Fin d) (Fin d) ℝ) {F : EuclideanSpace ℝ (Fin d) → Lp ℝ 2 P}
    (hF : ∀ x y, ⟪F x, F y⟫_ℝ = kernelK k₀ t x y * (v x ⬝ᵥ (A *ᵥ v y))) :
    Continuous F := by
  have hd (x : EuclideanSpace ℝ (Fin d)) : kernelK k₀ t x x = t := by simp [kernelK, hk1]
  have hd' (x : EuclideanSpace ℝ (Fin d)) : ‖F x‖ ^ 2 = (t : ℝ) * (v x ⬝ᵥ (A *ᵥ v x)) := by
    rw [← real_inner_self_eq_norm_sq, hF, hd]
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_iff_dist_tendsto_zero.mpr
  let g x := (t : ℝ) * (v x ⬝ᵥ (A *ᵥ v x)) -
    2 * (kernelK k₀ t x y * (v x ⬝ᵥ (A *ᵥ v y))) + ‖F y‖ ^ 2
  have hcont : Continuous g := by
    have := noise_kernel_continuous_right hk t y
    dsimp only [g, dotProduct, mulVec]
    fun_prop
  have he x : (dist (F x) (F y)) ^ 2 = g x := by
    rw [dist_eq_norm, norm_sub_sq_real, hd' x, hF]
  have hy : g y = 0 := by rw [← he, dist_self, zero_pow two_ne_zero]
  have ht := (Real.continuous_sqrt.comp hcont).continuousAt (x := y)
  rw [ContinuousAt, Function.comp_apply, hy, Real.sqrt_zero] at ht
  refine ht.congr fun x => ?_
  rw [Function.comp_apply, ← he, Real.sqrt_sq (dist_nonneg)]

private theorem chaos_entry_memLp_prod (hd : 2 ≤ d) (hk : SatisfiesK1 k₀) (hk1 : k₀ 0 = 1)
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') (t : ℝ≥0) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (i j : Fin d) :
    MemLp (fun p : Ω × EuclideanSpace ℝ (Fin d) => E' t p.1 p.2 i j) 2 (P.prod μ) := by
  have hme : Measurable fun A : Matrix (Fin d) (Fin d) ℝ => A i j :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hmain (x : EuclideanSpace ℝ (Fin d)) := (sepChaos_spec hX β t x).1.1 i j
  have hsec (x : EuclideanSpace ℝ (Fin d)) :
      (fun ω => E' t ω x i j) =ᵐ[P] fun ω => sepChaos hX β t x ω i j :=
    (hE'.2 t x).mono fun ω hω => congr_fun (congr_fun hω i) j
  refine memLp_two_prod_of_integral_sq_le (hme.comp (hE'.1 t))
    (fun x => (hmain x).ae_eq (hsec x).symm) (C := ∫ ω, (sepChaos hX β t 0 ω i j) ^ 2 ∂P)
    (fun x => ?_)
  rw [integral_congr_ae ((hsec x).mono fun ω hω => congrArg (· ^ 2) hω)]
  obtain ⟨G, hG⟩ := sepChaos_eq_leftBrownian hd (by norm_num) (by norm_num)
    (by norm_num) hk hk1 hX β x
  obtain ⟨G₀, hG₀⟩ := sepChaos_eq_leftBrownian hd (by norm_num) (by norm_num)
    (by norm_num) hk hk1 hX β 0
  rw [hG t, hG₀ t]
  have hL := (identDistrib_leftBrownian G G₀ β (fun _ : Fin 1 => t)).comp
    (measurable_pi_apply (0 : Fin 1))
  exact (hL.comp (hme.pow_const 2)).integral_eq.le

/-- The spatial chaos pairing is square integrable. At positive times, its
variance dominates the spatial covariance of the linear Euler term. -/
theorem sep_variance_kernelK (hd : 2 ≤ d) (hk : SatisfiesK1 k₀) (hk1 : k₀ 0 = 1)
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') (t : ℝ≥0) (e : Fin d → ℝ)
    {v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} (hv : Continuous v) (hvc : HasCompactSupport v) :
    MemLp (fun ω => ∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)) 2 P ∧
    (0 < t →
      β ^ 2 * (∫ x, ∫ y, kernelK k₀ t x y *
        (v x ⬝ᵥ (Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l) *ᵥ v y))) ≤
        variance (fun ω => ∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)) P) := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (tsupport v)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (hvc.measure_lt_top (μ := volume)).ne
  let u (p : Ω × EuclideanSpace ℝ (Fin d)) := v p.2 ⬝ᵥ (E' t p.1 p.2 *ᵥ e)
  have huM : Measurable u := by
    simp only [u, dotProduct, mulVec]
    exact Finset.measurable_sum _ fun i _ =>
      (((continuous_apply i).comp hv).measurable.comp measurable_snd).mul
        (Finset.measurable_sum _ fun j _ =>
          ((((measurable_pi_apply j).comp (measurable_pi_apply i)).comp (hE'.1 t)).mul_const (e j)))
  have hu : MemLp u 2 (P.prod μ) := by
    simp only [u, dotProduct, mulVec]
    refine memLp_finsetSum _ fun i _ => ?_
    have hcv : Continuous fun x => v x i := (continuous_apply i).comp hv
    have hsv : HasCompactSupport fun x => v x i := hvc.comp_left (g := fun w : Fin d → ℝ => w i) (Pi.zero_apply i)
    obtain ⟨C, hC⟩ := hsv.exists_bound_of_continuous hcv
    have hvi : MemLp (fun p : Ω × EuclideanSpace ℝ (Fin d) => v p.2 i) ∞ (P.prod μ) :=
      MemLp.of_bound (hcv.measurable.comp measurable_snd).aestronglyMeasurable C
        (.of_forall fun p => hC p.2)
    exact hvi.fun_mul (memLp_finsetSum _ fun j _ =>
      (chaos_entry_memLp_prod hd hk hk1 hX hE' t i j).mul_const (e j))
  have hvolume (ω : Ω) : (∫ x, u (ω, x) ∂μ) = ∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [u, image_eq_zero_of_notMem_tsupport hx]
  have hμ : MemLp (fun ω => ∫ x, u (ω, x) ∂μ) 2 P := Triadic.memLp_two_integral_spatial huM hu
  refine ⟨by simpa only [hvolume] using hμ, fun ht => ?_⟩
  let A := Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l)
  have hX₂ (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : MemLp (fun ω => X t ω x i j) 2 P :=
    ((hX.isSlBrownian_apply hk1 x).cov t).1 i j |>.1
  have hE₂ (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : MemLp (fun ω => E' t ω x i j) 2 P :=
    ((sepChaos_spec hX β t x).1.1 i j).ae_eq
      ((hE'.2 t x).symm.mono fun ω hω => congr_fun (congr_fun hω i) j)
  let F (x : EuclideanSpace ℝ (Fin d)) : Lp ℝ 2 P :=
    (test_memLp (hX₂ x) (v x) e).toLp (fun ω => v x ⬝ᵥ (X t ω x *ᵥ e))
  have hF (x y : EuclideanSpace ℝ (Fin d)) :
      ⟪F x, F y⟫_ℝ = kernelK k₀ t x y * (v x ⬝ᵥ (A *ᵥ v y)) := by
    dsimp only [F]
    rw [inner_toLp_real]
    exact test_cross_moment (hX₂ x) (hX₂ y) (fun i j k l => by
      rw [hX.cov, min_self, mul_comm]; rfl) (v x) (v y) e
  have hFc : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact hvc
    intro x hx
    by_contra hn
    have hz : v x = 0 := image_eq_zero_of_notMem_tsupport hn
    apply hx
    simp [F, hz]
  have hFi : Integrable F μ := (noise_test_continuous hk hk1 t hv A hF).integrable_of_hasCompactSupport hFc
  have hzero (x : EuclideanSpace ℝ (Fin d)) : ∫ ω, F x ω ∂P = 0 := by
    rw [integral_congr_ae (test_memLp (hX₂ x) (v x) e).coeFn_toLp]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      (((hX₂ x i j).integrable one_le_two).mul_const (e j)).const_mul (v x i)))]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ =>
      (((hX₂ x i j).integrable one_le_two).mul_const (e j)).const_mul (v x i))]
    simp only [integral_const_mul, integral_mul_const, hX.centred, zero_mul, mul_zero,
      Finset.sum_const_zero]
  have hmix (x y : EuclideanSpace ℝ (Fin d)) :
      ⟪(test_memLp (hE₂ x) (v x) e).toLp (fun ω => u (ω, x)), F y⟫_ℝ =
        β * ⟪F x, F y⟫_ℝ := by
    rw [hF]
    dsimp only [u, F]
    rw [inner_toLp_real, ← mul_assoc]
    exact test_cross_moment (hE₂ x) (hX₂ y) (fun i j k l => by
      have hae : (fun ω => E' t ω x i j * X t ω y k l) =ᵐ[P]
          fun ω => sepChaos hX β t x ω i j * X t ω y k l :=
        (hE'.2 t x).mono fun ω hw =>
          congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j * X t ω y k l) hw
      rw [integral_congr_ae hae,
        sepChaos_integral_entry_mul_noise hX hk1 β ht x y i j k l]
      change _ = (β * kernelK k₀ t x y) * isoTensor d (1 / 2) (1 / 2) i j k l
      ring) (v x) (v y) e
  have hbound := (variance_ge_spatial_projection huM hu
    (fun x => test_memLp (hE₂ x) (v x) e) hFi β hzero hmix).1
  simp_rw [hF, hvolume] at hbound
  have hy (x : EuclideanSpace ℝ (Fin d)) :
      (∫ y, kernelK k₀ t x y * (v x ⬝ᵥ (A *ᵥ v y)) ∂μ) =
      ∫ y, kernelK k₀ t x y * (v x ⬝ᵥ (A *ᵥ v y)) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  simp_rw [hy] at hbound
  have hx : (∫ x, (∫ y, kernelK k₀ t x y * (v x ⬝ᵥ (A *ᵥ v y))) ∂μ) =
      ∫ x, ∫ y, kernelK k₀ t x y * (v x ⬝ᵥ (A *ᵥ v y)) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← hx]
  exact hbound

end MatrixChaos.Separable
