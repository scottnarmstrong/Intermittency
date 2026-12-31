module

public import IntermittentField.Second.Repr.Kernel
public import IntermittentField.Frozen.Defs.IsShellResponseC1
import IntermittentField.Second.Repr.Represent
import IntermittentField.Second.Green.Main
import IntermittentField.Frozen.IsShellResponseC1_unique
import IntermittentField.Second.Frac.Energy

/-! # Lemma 13.2(ii): the representation of `∂_k u(x)` in the cube

`sections/10-second.tex:63-72`. For `x ∈ D`, `𝖭 = sorepr_kernel k x` there is a Lipschitz function `𝖧`,
harmonic in `D` and equal to `-𝖭` outside `D`, such that `∂_k u(x) = ∫_D (𝖭 + 𝖧) f` for `f = ∇·F`,
`F ∈ C¹(D̄)`, and `u = 𝓡F` (`sorepr_formula`).
Here `𝖧 = -(1-η)𝖭 - 𝓡(∇((1-η)𝖭))`, with a cutoff `η = 1` near `x`. Instead of the mollification at
`x`, the symmetry of `G_D` and the maximum principle of the source, the formula follows from the
representation of `∂_k (η u)(x)` in the whole space and the symmetry of `G_D`. The formula is proved for
every bounded `f` (`sorepr_formula_of_weak`).
-/

public section

open MeasureTheory Homogenization WithLp Metric Filter Set AnomalousScaling SpontaneousStochasticity
  Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped Topology ENNReal NNReal

namespace IntermittentField

variable {d : ℕ}

/-- A product which is smooth wherever the first factor's support meets. -/
private theorem sorepr_contDiff_mul {n : ℕ∞} {a b : Vec d → ℝ}
    (h : ∀ w ∈ tsupport b, ContDiffAt ℝ n a w ∧ ContDiffAt ℝ n b w) :
    ContDiff ℝ n (fun w => a w * b w) :=
  contDiff_iff_contDiffAt.2 fun w => by
    by_cases hw : w ∈ tsupport b
    · exact (h w hw).1.mul (h w hw).2
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with y hy
    simp [hy]

private theorem sorepr_continuous_mul {a b : Vec d → ℝ}
    (h : ∀ w ∈ tsupport b, ContinuousAt a w) (hb : Continuous b) :
    Continuous (fun w => a w * b w) :=
  continuous_of_tsupport fun w hw => (h w (tsupport_mul_subset_right hw)).mul hb.continuousAt

/-- A product is integrable if the second factor is in `C_c` and the first is continuous there. -/
private theorem sorepr_int {a b : Vec d → ℝ} (ha : ∀ w ∈ tsupport b, ContinuousAt a w)
    (hb : Continuous b) (hbc : HasCompactSupport b) : Integrable (fun w => a w * b w) :=
  (sorepr_continuous_mul ha hb).integrable_of_hasCompactSupport hbc.mul_left

private theorem sorepr_lap_zero {u : Vec d → ℝ} {w : Vec d} (h : w ∉ tsupport u) :
    euclideanCoordLaplacian u w = 0 :=
  image_eq_zero_of_notMem_tsupport fun hw =>
    h (tsupport_euclideanCoordLaplacian_subset_tsupport u hw)

private theorem sorepr_lap (u : Vec d → ℝ) (w : Vec d) :
    euclideanCoordLaplacian u w = ∑ i, euclideanCoordDeriv i (euclideanCoordDeriv i u) w := rfl

/-- Green's identity on `ℝ^d` with one compactly supported factor. -/
private theorem sorepr_green {a b : Vec d → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hc : HasCompactSupport b) :
    ∫ w, a w * euclideanCoordLaplacian b w = ∫ w, euclideanCoordLaplacian a w * b w := by
  have ha1 : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (euclideanCoordDeriv i a) := fun i =>
    contDiff_euclideanCoordDeriv ha i
  have hb1 : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (euclideanCoordDeriv i b) := fun i =>
    contDiff_euclideanCoordDeriv hb i
  have hb1c : ∀ i, HasCompactSupport (euclideanCoordDeriv i b) := fun i =>
    hasCompactSupport_euclideanCoordDeriv hc i
  have hI1 : ∀ i, Integrable (fun w => a w * euclideanCoordDeriv i (euclideanCoordDeriv i b) w) :=
    fun i => (ha.continuous.mul (contDiff_euclideanCoordDeriv (hb1 i) i).continuous)
      |>.integrable_of_hasCompactSupport
        (hasCompactSupport_euclideanCoordDeriv (hb1c i) i).mul_left
  have hI2 : ∀ i, Integrable (fun w => euclideanCoordDeriv i (euclideanCoordDeriv i a) w * b w) :=
    fun i => ((contDiff_euclideanCoordDeriv (ha1 i) i).continuous.mul hb.continuous)
      |>.integrable_of_hasCompactSupport hc.mul_left
  have h : ∀ i, ∫ w, a w * euclideanCoordDeriv i (euclideanCoordDeriv i b) w =
      ∫ w, euclideanCoordDeriv i (euclideanCoordDeriv i a) w * b w := by
    intro i
    have h1 := integral_mul_euclideanCoordDeriv_eq_neg_integral_euclideanCoordDeriv_mul
      (hb1 i) ha (hb1c i) i
    have h2 := integral_mul_euclideanCoordDeriv_eq_neg_integral_euclideanCoordDeriv_mul
      hb (ha1 i) hc i
    simp only [mul_comm (euclideanCoordDeriv i b _) (euclideanCoordDeriv i a _),
      mul_comm (euclideanCoordDeriv i (euclideanCoordDeriv i b) _)] at h1
    simp only [mul_comm (b _)] at h2
    rw [h2]
    simp only [mul_comm (euclideanCoordDeriv i b _) (euclideanCoordDeriv i a _)]
    rw [h1, neg_neg]
  simp only [sorepr_lap, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => hI1 i, integral_finsetSum _ fun i _ => hI2 i]
  exact Finset.sum_congr rfl fun i _ => h i

/-- The Leibniz rule for the Laplacian. -/
private theorem sorepr_laplacian_mul {a b : Vec d → ℝ} {w : Vec d} (ha : ContDiffAt ℝ 2 a w)
    (hb : ContDiffAt ℝ 2 b w) :
    euclideanCoordLaplacian (fun y => a y * b y) w = a w * euclideanCoordLaplacian b w +
      2 * (∑ i, euclideanCoordDeriv i a w * euclideanCoordDeriv i b w) +
      b w * euclideanCoordLaplacian a w := by
  have hev : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ a y ∧ DifferentiableAt ℝ b y := by
    filter_upwards [ha.eventually (by simp), hb.eventually (by simp)] with y h1 h2
    exact ⟨h1.differentiableAt two_ne_zero, h2.differentiableAt two_ne_zero⟩
  have hda : ∀ {c : Vec d → ℝ}, ContDiffAt ℝ 2 c w → ∀ i,
      DifferentiableAt ℝ (euclideanCoordDeriv i c) w := fun hc i =>
    ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have h2 : ∀ i, euclideanCoordDeriv i (euclideanCoordDeriv i (fun y => a y * b y)) w =
      a w * euclideanCoordDeriv i (euclideanCoordDeriv i b) w +
        2 * (euclideanCoordDeriv i a w * euclideanCoordDeriv i b w) +
        b w * euclideanCoordDeriv i (euclideanCoordDeriv i a) w := by
    intro i
    have e : euclideanCoordDeriv i (fun y => a y * b y) =ᶠ[𝓝 w]
        fun y => a y * euclideanCoordDeriv i b y + b y * euclideanCoordDeriv i a y := by
      filter_upwards [hev] with y hy
      change fderiv ℝ (fun y => a y * b y) y (basisVec i) = _
      rw [fderiv_fun_mul hy.1 hy.2]
      rfl
    have H := ((ha.differentiableAt two_ne_zero).hasFDerivAt.mul (hda hb i).hasFDerivAt).add
      ((hb.differentiableAt two_ne_zero).hasFDerivAt.mul (hda ha i).hasFDerivAt)
    change fderiv ℝ (euclideanCoordDeriv i (fun y => a y * b y)) w (basisVec i) = _
    rw [(H.congr_of_eventuallyEq e).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change a w * euclideanCoordDeriv i (euclideanCoordDeriv i b) w +
      euclideanCoordDeriv i b w * euclideanCoordDeriv i a w +
      (b w * euclideanCoordDeriv i (euclideanCoordDeriv i a) w +
      euclideanCoordDeriv i a w * euclideanCoordDeriv i b w) = _
    ring
  simp only [sorepr_lap, h2, Finset.sum_add_distrib, Finset.mul_sum]

/-- A function which is `C¹` up to the boundary of `D` and vanishes outside `D` is Lipschitz. -/
private theorem sorepr_lipschitz {g : Vec d → ℝ}
    (hg : ContDiffOn ℝ 1 g (closure (ball (0 : Vec d) (1 / 2))))
    (h0 : ∀ w ∉ ball (0 : Vec d) (1 / 2), g w = 0) : ∃ L : ℝ≥0, LipschitzWith L g := by
  set D := ball (0 : Vec d) (1 / 2) with hD
  have hcl : closure D = closedBall (0 : Vec d) (1 / 2) := closure_ball _ (by norm_num)
  have hud : UniqueDiffOn ℝ (closure D) :=
    uniqueDiffOn_convex (convex_ball _ _).closure
      ⟨0, interior_maximal subset_closure isOpen_ball (mem_ball_self (by norm_num))⟩
  obtain ⟨B, hB⟩ := (hcl ▸ isCompact_closedBall (0 : Vec d) (1 / 2)).exists_bound_of_continuousOn
    (hg.continuousOn_fderivWithin hud le_rfl)
  have hB' : ∀ w ∈ D, ‖fderiv ℝ g w‖₊ ≤ B.toNNReal := fun w hw => by
    rw [← fderivWithin_of_mem_nhds (s := closure D)
      (mem_of_superset (isOpen_ball.mem_nhds hw) subset_closure), ← NNReal.coe_le_coe,
      coe_nnnorm]
    exact (hB w (subset_closure hw)).trans (Real.le_coe_toNNReal B)
  have hlip : LipschitzOnWith B.toNNReal g (closure D) :=
    LipschitzOnWith.closure hg.continuousOn <|
      (convex_ball _ _).lipschitzOnWith_of_nnnorm_fderiv_le (fun w hw =>
        (hg.differentiableOn one_ne_zero).differentiableAt
          (mem_of_superset (isOpen_ball.mem_nhds hw) subset_closure)) hB'
  -- from a point of `D` to a point outside, the segment meets `∂D`
  have hout : ∀ a ∈ D, ∀ b ∉ D, dist (g a) (g b) ≤ B.toNNReal * dist a b := by
    intro a ha b hb
    have hc : Continuous (fun t : ℝ => ‖AffineMap.lineMap (k := ℝ) a b t‖) :=
      AffineMap.lineMap_continuous.norm
    obtain ⟨t, ht, htn⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc.continuousOn
      (show (1 / 2 : ℝ) ∈ Icc _ _ by
        simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
        exact ⟨(mem_ball_zero_iff.1 ha).le, not_lt.1 fun h => hb (mem_ball_zero_iff.2 h)⟩)
    set c := AffineMap.lineMap (k := ℝ) a b t with hcdef
    have hcD : c ∉ D := fun h => (mem_ball_zero_iff.1 h).ne htn
    have hccl : c ∈ closure D := hcl ▸ mem_closedBall_zero_iff.2 htn.le
    rw [h0 b hb, ← h0 c hcD]
    refine (hlip.dist_le_mul a (subset_closure ha) c hccl).trans
      (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))
    rw [hcdef, dist_comm, dist_lineMap_left, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left dist_nonneg ht.2
  refine ⟨B.toNNReal, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  by_cases ha : a ∈ D
  · by_cases hb : b ∈ D
    · exact hlip.dist_le_mul a (subset_closure ha) b (subset_closure hb)
    · exact hout a ha b hb
  · by_cases hb : b ∈ D
    · rw [dist_comm, dist_comm a]
      exact hout b hb a ha
    · rw [h0 a ha, h0 b hb, dist_self]
      positivity

/-- `∫_D g Δψ = -∫_D f ψ` for a representative `g` of the weak solution `u ∈ H¹₀(D)` of `-Δu = f` and
`ψ ∈ C^∞_c(D)`. -/
private theorem sorepr_weak {f g : Vec d → ℝ} {u : H10Function (cube (0 : Vec d) 0)}
    (hu : ∀ φ : H10Function (cube (0 : Vec d) 0),
      ∫ x in cube (0 : Vec d) 0, vecDot (u.grad x) (φ.grad x) =
        ∫ x in cube (0 : Vec d) 0, f x * φ.toFun x)
    (hgu : g =ᵐ[volume.restrict (cube (0 : Vec d) 0)] u.toFun)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ cube (0 : Vec d) 0) :
    ∫ w in cube (0 : Vec d) 0, g w * euclideanCoordLaplacian ψ w =
      -∫ w in cube (0 : Vec d) 0, f w * ψ w := by
  have hDo : IsOpen (cube (0 : Vec d) 0) := by
    rw [sofrac_cube_eq]; exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hψ1 : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (euclideanCoordDeriv i ψ) := fun i =>
    contDiff_euclideanCoordDeriv hψ i
  have hψ2 : ∀ i, MemLp (euclideanCoordDeriv i (euclideanCoordDeriv i ψ)) 2
      (volume.restrict (cube (0 : Vec d) 0)) := fun i =>
    ((contDiff_euclideanCoordDeriv (hψ1 i) i).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_euclideanCoordDeriv
        (hasCompactSupport_euclideanCoordDeriv hc i) i)).restrict _
  have hI : ∀ i, Integrable (fun w => u.toFun w * euclideanCoordDeriv i (euclideanCoordDeriv i ψ) w)
      (volume.restrict (cube (0 : Vec d) 0)) := fun i => u.memL2.integrable_mul (hψ2 i)
  have hJ : ∀ i, Integrable (fun w => u.grad w i * euclideanCoordDeriv i ψ w)
      (volume.restrict (cube (0 : Vec d) 0)) := fun i =>
    (show MemLp (fun w => u.grad w i) 2 (volume.restrict (cube (0 : Vec d) 0)) from
      u.gradMemL2 i).integrable_mul (((hψ1 i).continuous.memLp_of_hasCompactSupport (p := 2)
      (hasCompactSupport_euclideanCoordDeriv hc i)).restrict _)
  have h1 : ∫ w in cube (0 : Vec d) 0, g w * euclideanCoordLaplacian ψ w =
      -∫ w in cube (0 : Vec d) 0, ∑ i, u.grad w i * euclideanCoordDeriv i ψ w := by
    rw [integral_finsetSum _ fun i _ => hJ i, ← Finset.sum_neg_distrib]
    refine Eq.trans (integral_congr_ae (g := fun w =>
      ∑ i, u.toFun w * euclideanCoordDeriv i (euclideanCoordDeriv i ψ) w) ?_) ?_
    · filter_upwards [hgu] with w hw
      rw [hw]
      exact Finset.mul_sum _ _ _
    rw [integral_finsetSum _ fun i _ => hI i]
    exact Finset.sum_congr rfl fun i _ =>
      sgweak_parts u (hψ1 i) (hasCompactSupport_euclideanCoordDeriv hc i) i
  rw [h1]
  congr 1
  exact hu (H10Function.ofContDiff hDo hψ hc hs)

/-- **The representation of `∂_k u(x)` for bounded data.** For `x ∈ D` there is a Lipschitz function `H`,
harmonic in `D` and equal to `-𝖭` outside `D`, depending only on `d`, `k` and `x`, with
`∂_k g(x) = ∫_D (𝖭 + H) f` for every bounded measurable `f` on `D` and the representative `g ∈ C¹(D̄)`,
zero outside `D`, of the weak solution `z ∈ H¹₀(D)` of `-Δz = f`. -/
theorem sorepr_formula_of_weak [NeZero d] (k : Fin d) {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) :
    ∃ H : Vec d → ℝ, (∃ L : ℝ≥0, LipschitzWith L H) ∧
      (∀ w ∉ cube (0 : Vec d) 0, H w = -sorepr_kernel k x w) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) H (cube (0 : Vec d) 0) ∧
      (∀ w ∈ cube (0 : Vec d) 0, euclideanCoordLaplacian H w = 0) ∧
      ∀ f : Vec d → ℝ, AEStronglyMeasurable f (volume.restrict (cube (0 : Vec d) 0)) →
        ∀ B : ℝ, (∀ w ∈ cube (0 : Vec d) 0, |f w| ≤ B) →
        ∀ z : H10Function (cube (0 : Vec d) 0),
        (∀ φ : H10Function (cube (0 : Vec d) 0),
          ∫ w in cube (0 : Vec d) 0, vecDot (z.grad w) (φ.grad w) =
            ∫ w in cube (0 : Vec d) 0, f w * φ.toFun w) →
        ∀ g : Vec d → ℝ, ContDiffOn ℝ 1 g (closure (cube (0 : Vec d) 0)) →
          g =ᵐ[volume.restrict (cube (0 : Vec d) 0)] z.toFun →
          (∀ w ∉ cube (0 : Vec d) 0, g w = 0) →
          fderiv ℝ g x (basisVec k) =
            ∫ w in cube (0 : Vec d) 0, (sorepr_kernel k x w + H w) * f w := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hD : cube (0 : Vec d) 0 = ball (0 : Vec d) (1 / 2) := by
    rw [sofrac_cube_eq]
    ext w
    simp only [openCube, mem_univ_pi, mem_Ioo, Pi.zero_apply, zero_sub, zero_add,
      mem_ball_zero_iff, pi_norm_lt_iff (show (0 : ℝ) < 1 / 2 by norm_num), Real.norm_eq_abs,
      abs_lt]
  set D := cube (0 : Vec d) 0 with hDdef
  have hDo : IsOpen D := hD ▸ isOpen_ball
  have hDm : MeasurableSet D := hDo.measurableSet
  have hxn : ‖x‖ < 1 / 2 := mem_ball_zero_iff.1 (hD ▸ hx)
  -- the cutoff
  let η : ContDiffBump x := ⟨(1 / 2 - ‖x‖) / 4, (1 / 2 - ‖x‖) / 2, by linarith, by linarith⟩
  have hηC : ContDiff ℝ (⊤ : ℕ∞) η := η.contDiff
  have hηD : tsupport η ⊆ D := by
    rw [η.tsupport_eq, hD]
    intro w hw
    have h1 : ‖w - x‖ ≤ (1 / 2 - ‖x‖) / 2 := mem_closedBall_iff_norm.1 hw
    have h2 := norm_le_norm_add_norm_sub' w x
    exact mem_ball_zero_iff.2 (by linarith)
  have hη1 : (η : Vec d → ℝ) =ᶠ[𝓝 x] fun _ => 1 := η.eventuallyEq_one
  set η1 : Fin d → Vec d → ℝ := fun i => euclideanCoordDeriv i η with hη1def
  have hη1C : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (η1 i) := fun i => contDiff_euclideanCoordDeriv hηC i
  have hη1c : ∀ i, HasCompactSupport (η1 i) := fun i =>
    hasCompactSupport_euclideanCoordDeriv η.hasCompactSupport i
  have hη1s : ∀ i, tsupport (η1 i) ⊆ tsupport η := fun i =>
    tsupport_euclideanCoordDeriv_subset_tsupport i _
  have hη1x : ∀ i, ∀ᶠ w in 𝓝 x, η1 i w = 0 := fun i => by
    filter_upwards [hη1.eventuallyEq_nhds] with w hw
    change fderiv ℝ η w (basisVec i) = 0
    rw [hw.fderiv_eq]
    simp
  have hη1ne : ∀ i, ∀ w ∈ tsupport (η1 i), w ≠ x := fun i w hw h =>
    (notMem_tsupport_iff_eventuallyEq.2 (hη1x i)) (h ▸ hw)
  have hlc : Continuous (euclideanCoordLaplacian η) :=
    (contDiff_euclideanCoordLaplacian hηC).continuous
  have hls : tsupport (euclideanCoordLaplacian η) ⊆ tsupport η :=
    tsupport_euclideanCoordLaplacian_subset_tsupport _
  have hlcs : HasCompactSupport (euclideanCoordLaplacian η) :=
    hasCompactSupport_euclideanCoordLaplacian η.hasCompactSupport
  -- the smooth function `M = (1 - η) 𝖭` and the datum `F₀ = ∇M`
  set N := sorepr_kernel k x with hN
  set M : Vec d → ℝ := fun w => (1 - η w) * N w with hM
  have hMC : ContDiff ℝ (⊤ : ℕ∞) M := by
    refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w = x
    · subst hw
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hη1] with y hy
      simp [hM, hy]
    · exact (contDiffAt_const.sub hηC.contDiffAt).mul (sorepr_kernel_contDiffAt k hw)
  set F₀ : Vec d → Vec d := fun w i => euclideanCoordDeriv i M w with hF₀def
  have hF₀C : ContDiff ℝ 1 F₀ := contDiff_pi.2 fun i =>
    (contDiff_euclideanCoordDeriv hMC i).of_le (by norm_cast)
  have hdiv : ∀ w, ∑ i, fderiv ℝ F₀ w (basisVec i) i = euclideanCoordLaplacian M w := by
    intro w
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdi : ∀ j, DifferentiableAt ℝ (fun y => F₀ y j) w := fun j =>
      (contDiff_euclideanCoordDeriv hMC j).differentiable (by simp) w
    rw [fderiv_pi hdi]
    rfl
  have hF₀ : ContDiffOn ℝ 1 F₀ (closure D) := hF₀C.contDiffOn
  have hF₀' := hF₀
  rw [hDdef, sofrac_cube_eq] at hF₀'
  obtain ⟨g₀, hg₀, hg₀0⟩ := sogreen_c1 hF₀
  obtain ⟨hg₀C, hg₀ae, -⟩ := hg₀
  obtain ⟨u₀, h01, -, hu₀⟩ := sogreen_response hF₀'
  have hg₀u : g₀ =ᵐ[volume.restrict (cube (0 : Vec d) 0)] u₀.toFun := hg₀ae.trans h01.symm
  rw [← hDdef] at hg₀C hg₀ae hg₀0
  obtain ⟨L₀, hL₀⟩ := sorepr_lipschitz (hD ▸ hg₀C) (hD ▸ hg₀0)
  set H : Vec d → ℝ := fun w => -M w - g₀ w with hH
  -- `H` is Lipschitz
  have hHlip : ∃ L : ℝ≥0, LipschitzWith L H := by
    have hMd : ∀ i, Continuous (euclideanCoordDeriv i M) := fun i =>
      (contDiff_euclideanCoordDeriv hMC i).continuous
    have hb : ∀ i, ∃ B : ℝ, ∀ w, |euclideanCoordDeriv i M w| ≤ B := by
      intro i
      obtain ⟨B, hB⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn (hMd i).continuousOn
      refine ⟨max B ((SpontaneousStochasticity.Newton.newtonSphereArea d)⁻¹ * (1 + d)), fun w => ?_⟩
      by_cases hw : w ∈ closedBall x 1
      · exact (hB w hw).trans (le_max_left _ _)
      have hw1 : 1 < ‖w - x‖ := not_le.1 fun h => hw (mem_closedBall_iff_norm.2 h)
      have hwη : w ∉ tsupport η := fun h => by
        have h1 : ‖w‖ < 1 / 2 := mem_ball_zero_iff.1 (hD ▸ hηD h)
        have h2 := norm_sub_le w x
        linarith
      have e : M =ᶠ[𝓝 w] N := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hwη] with y hy
        simp [hM, hy]
      refine le_trans (le_of_eq ?_)
        ((sorepr_kernel_deriv_le hd k i hw1.le).trans (le_max_right _ _))
      change |fderiv ℝ M w (basisVec i)| = _
      rw [e.fderiv_eq]
    choose B hB using hb
    have hfd : ∀ w, ‖fderiv ℝ M w‖₊ ≤ (∑ i, B i).toNNReal := by
      intro w
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      refine le_trans ?_ (Real.le_coe_toNNReal _)
      refine ContinuousLinearMap.opNorm_le_bound _
        (Finset.sum_nonneg fun i _ => (abs_nonneg _).trans (hB i w)) fun v => ?_
      have hv : v = ∑ i, v i • basisVec i := by
        ext l; simp [basisVec, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_smul, norm_smul, mul_comm]
      exact mul_le_mul (hB i w) (norm_le_pi_norm v i) (norm_nonneg _)
        ((abs_nonneg _).trans (hB i w))
    exact ⟨_, (lipschitzWith_of_nnnorm_fderiv_le (hMC.differentiable (by simp)) hfd).neg.sub hL₀⟩
  have hHoff : ∀ w ∉ D, H w = -N w := fun w hw => by
    have : η w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (hηD h)
    simp [hH, hM, this, hg₀0 w hw]
  -- `H` is weakly harmonic in `D`, hence harmonic
  have hHc : Continuous H := hHlip.choose_spec.continuous
  have hweak : ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
      ∫ w in D, H w * euclideanCoordLaplacian ψ w = 0 := by
    intro ψ hψ hc hs
    have h0 : ∀ w ∉ D, euclideanCoordLaplacian ψ w = 0 := fun w hw =>
      sorepr_lap_zero fun h => hw (hs h)
    have hψ0 : ∀ w ∉ D, ψ w = 0 := fun w hw =>
      image_eq_zero_of_notMem_tsupport fun h => hw (hs h)
    have hlψ : Continuous (euclideanCoordLaplacian ψ) :=
      (contDiff_euclideanCoordLaplacian hψ).continuous
    have hlψc := hasCompactSupport_euclideanCoordLaplacian hc
    have h1 : ∫ w in D, M w * euclideanCoordLaplacian ψ w =
        ∫ w in D, euclideanCoordLaplacian M w * ψ w := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by rw [h0 w hw, mul_zero],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by rw [hψ0 w hw, mul_zero]]
      exact sorepr_green hMC hψ hc
    have h2 := sorepr_weak hu₀ hg₀u hψ hc hs
    simp only [hdiv] at h2
    have hI1 : Integrable (fun w => M w * euclideanCoordLaplacian ψ w) (volume.restrict D) :=
      (sorepr_int (fun _ _ => hMC.continuous.continuousAt) hlψ hlψc).restrict
    have hI2 : Integrable (fun w => H w * euclideanCoordLaplacian ψ w) (volume.restrict D) :=
      (sorepr_int (fun _ _ => hHc.continuousAt) hlψ hlψc).restrict
    have h3 : ∫ w in D, g₀ w * euclideanCoordLaplacian ψ w =
        -(∫ w in D, M w * euclideanCoordLaplacian ψ w) -
          ∫ w in D, H w * euclideanCoordLaplacian ψ w := by
      rw [← integral_neg, ← integral_sub (f := fun w => -(M w * euclideanCoordLaplacian ψ w))
        hI1.neg hI2]
      exact integral_congr_ae (Eventually.of_forall fun w => by simp only [hH]; ring)
    rw [h3, ← h1] at h2
    linarith
  have hharm : ∀ p ∈ D, ContDiffAt ℝ (⊤ : ℕ∞) H p ∧ euclideanCoordLaplacian H p = 0 := by
    intro p hp
    have hpn : ‖p‖ < 1 / 2 := mem_ball_zero_iff.1 (hD ▸ hp)
    set ε := (1 / 2 - ‖p‖) / 3 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have hin : ∀ q ∈ ball p ε, closedBall q ε ⊆ D := fun q hq y hy => by
      rw [hD, mem_ball_zero_iff]
      have h1 : ‖q - p‖ < ε := mem_ball_iff_norm.1 hq
      have h2 : ‖y - q‖ ≤ ε := mem_closedBall_iff_norm.1 hy
      have h3 := norm_le_norm_add_norm_sub' q p
      have h4 := norm_le_norm_add_norm_sub' y q
      linarith
    have hball : ball p ε ⊆ D := fun q hq => hin q hq (mem_closedBall_self hε0.le)
    obtain ⟨v, hv, hvH⟩ := sgweyl hDo (u := H) (hHc.locallyIntegrable.indicator hDm) hweak hε0
    have heq : EqOn H v (ball p ε) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball hHc.continuousOn
        hv.continuous.continuousOn
      filter_upwards [ae_restrict_of_ae hvH, ae_restrict_mem measurableSet_ball] with q hq hqb
      exact (hq (hin q hqb)).symm
    have hlv : Continuous (euclideanCoordLaplacian v) :=
      (contDiff_euclideanCoordLaplacian hv).continuous
    have hzero : ∀ᵐ q ∂(volume : Measure (Vec d)),
        q ∈ ball p ε → euclideanCoordLaplacian v q = 0 := by
      refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hlv.locallyIntegrable.locallyIntegrableOn _) fun ψ hψ hc hs => ?_
      have h1 := hweak ψ hψ hc (hs.trans hball)
      have h0 : ∀ w ∉ ball p ε, euclideanCoordLaplacian ψ w = 0 := fun w hw =>
        sorepr_lap_zero fun h => hw (hs h)
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
        rw [h0 w fun h => hw (hball h), mul_zero]] at h1
      have h2 : ∫ w, H w * euclideanCoordLaplacian ψ w =
          ∫ w, v w * euclideanCoordLaplacian ψ w := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        by_cases hw : w ∈ ball p ε
        · exact congrArg (· * _) (heq hw)
        · simp only [h0 w hw, mul_zero]
      rw [h2, sorepr_green hv hψ hc] at h1
      simpa only [smul_eq_mul, mul_comm] using h1
    have hz : EqOn (euclideanCoordLaplacian v) (fun _ => 0) (ball p ε) :=
      Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_ball).2 hzero) isOpen_ball
        hlv.continuousOn continuousOn_const
    have hev : H =ᶠ[𝓝 p] v := heq.eventuallyEq_of_mem (ball_mem_nhds p hε0)
    refine ⟨hv.contDiffAt.congr_of_eventuallyEq hev, ?_⟩
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hz (mem_ball_self hε0))
    have h1 : euclideanCoordDeriv i H =ᶠ[𝓝 p] euclideanCoordDeriv i v := by
      filter_upwards [hev.eventuallyEq_nhds] with y hy
      exact congrArg (fun T : Vec d →L[ℝ] ℝ => T (basisVec i)) hy.fderiv_eq
    exact congrArg (fun T : Vec d →L[ℝ] ℝ => T (basisVec i)) h1.fderiv_eq
  refine ⟨H, hHlip, hHoff, fun p hp => (hharm p hp).1.contDiffWithinAt,
    fun p hp => (hharm p hp).2, fun f hfm B hB z hz g hgC hgae hg'0 => ?_⟩
  -- the formula
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x hx)
  have hnhds : ∀ w ∈ D, closure D ∈ 𝓝 w := fun w hw =>
    mem_of_superset (hDo.mem_nhds hw) subset_closure
  have hgat : ∀ w ∈ D, ContDiffAt ℝ 1 g w := fun w hw => hgC.contDiffAt (hnhds w hw)
  have hηf : ∀ w, D.indicator f w * η w = f w * η w := fun w => by
    by_cases hw : w ∈ D
    · rw [indicator_of_mem hw]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hw (hηD h), mul_zero, mul_zero]
  set g1 : Fin d → Vec d → ℝ := fun i => euclideanCoordDeriv i g with hg1
  have hg1c : ∀ i, ∀ w ∈ D, ContinuousAt (g1 i) w := fun i w hw =>
    ((hgat w hw).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  -- `v = η g` and its Laplacian
  set v : Vec d → ℝ := fun w => g w * η w with hv
  have hvC : ContDiff ℝ 1 v := sorepr_contDiff_mul fun w hw =>
    ⟨hgat w (hηD hw), hηC.contDiffAt.of_le (by norm_cast)⟩
  have hvc : HasCompactSupport v := η.hasCompactSupport.mul_left
  have T1 : AEStronglyMeasurable (fun w => f w * η w) volume := by
    simp only [← hηf]
    exact ((aestronglyMeasurable_indicator_iff hDm).2 hfm).mul hηC.continuous.aestronglyMeasurable
  have T1b : ∀ w, ‖f w * η w‖ ≤ B := fun w => by
    by_cases hw : w ∈ D
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg η.nonneg]
      exact (mul_le_mul (hB w hw) η.le_one η.nonneg hB0).trans_eq (mul_one B)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hw (hηD h), mul_zero, norm_zero]
      exact hB0
  have T2 : ∀ i, Continuous (fun w => g1 i w * η1 i w) := fun i =>
    sorepr_continuous_mul (fun w hw => hg1c i w (hηD (hη1s i hw))) (hη1C i).continuous
  have T3 : Continuous (fun w => g w * euclideanCoordLaplacian η w) :=
    sorepr_continuous_mul (fun w hw => (hgat w (hηD (hls hw))).continuousAt) hlc
  have T1c : HasCompactSupport (fun w => f w * η w) := η.hasCompactSupport.mul_left
  have T2c : ∀ i, HasCompactSupport (fun w => g1 i w * η1 i w) := fun i => (hη1c i).mul_left
  have T3c : HasCompactSupport (fun w => g w * euclideanCoordLaplacian η w) := hlcs.mul_left
  have T4 : ∀ i, Continuous (fun w => g w * euclideanCoordDeriv i (η1 i) w) := fun i =>
    sorepr_continuous_mul (fun w hw => (hgat w (hηD (hη1s i
      (tsupport_euclideanCoordDeriv_subset_tsupport i _ hw)))).continuousAt)
      (contDiff_euclideanCoordDeriv (hη1C i) i).continuous
  have T4c : ∀ i, HasCompactSupport (fun w => g w * euclideanCoordDeriv i (η1 i) w) := fun i =>
    (hasCompactSupport_euclideanCoordDeriv (hη1c i) i).mul_left
  set a : Vec d → ℝ := fun w => ∑ i, g1 i w * η1 i w with ha
  set b : Vec d → ℝ := fun w => g w * euclideanCoordLaplacian η w with hb
  have haC : Continuous a := continuous_finsetSum _ fun i _ => T2 i
  have hac : HasCompactSupport a := HasCompactSupport.intro η.hasCompactSupport fun w hw =>
    Finset.sum_eq_zero fun i _ => by
      rw [image_eq_zero_of_notMem_tsupport (f := η1 i) fun h => hw (hη1s i h), mul_zero]
  set h : Vec d → ℝ := fun w => f w * η w - 2 * a w - b w with hh
  have hhm : AEStronglyMeasurable h volume :=
    (T1.sub (continuous_const.mul haC).aestronglyMeasurable).sub T3.aestronglyMeasurable
  have hhc : HasCompactSupport h := (T1c.sub hac.mul_left).sub T3c
  obtain ⟨Bh, hBh⟩ : ∃ Bh, ∀ w, ‖h w‖ ≤ Bh := by
    obtain ⟨B₁, hB₁⟩ := (continuous_const.mul haC : Continuous fun w => 2 * a w)
      |>.bounded_above_of_compact_support hac.mul_left
    obtain ⟨B₂, hB₂⟩ := T3.bounded_above_of_compact_support T3c
    exact ⟨B + B₁ + B₂, fun w => (norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (T1b w) (hB₁ w))) (hB₂ w))⟩
  have heq : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ z, v z * euclideanCoordLaplacian φ z = -∫ z, h z * φ z := by
    intro φ hφ hφc
    have hφ1 : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (euclideanCoordDeriv i φ) := fun i =>
      contDiff_euclideanCoordDeriv hφ i
    have hηφ : ContDiff ℝ (⊤ : ℕ∞) (fun y => η y * φ y) := hηC.mul hφ
    have hηφs : tsupport (fun y => η y * φ y) ⊆ D := tsupport_mul_subset_left.trans hηD
    have hηφc : HasCompactSupport (fun y => η y * φ y) := η.hasCompactSupport.mul_right
    have hA := sorepr_weak hz hgae hηφ hηφc hηφs
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
        rw [sorepr_lap_zero fun h => hw (hηφs h), mul_zero],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
        have : η w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (hηD h)
        simp [this]] at hA
    have hq : ∀ i, ContDiff ℝ 1 (fun w => g w * η1 i w) := fun i =>
      sorepr_contDiff_mul fun w hw =>
        ⟨hgat w (hηD (hη1s i hw)), (hη1C i).contDiffAt.of_le (by norm_cast)⟩
    have hqc : ∀ i, HasCompactSupport (fun w => g w * η1 i w) := fun i => (hη1c i).mul_left
    have hI1 : Integrable (fun w => g w * euclideanCoordLaplacian (fun y => η y * φ y) w) :=
      sorepr_int (fun w hw => (hgat w (hηφs
          (tsupport_euclideanCoordLaplacian_subset_tsupport _ hw))).continuousAt)
        (contDiff_euclideanCoordLaplacian hηφ).continuous
        (hasCompactSupport_euclideanCoordLaplacian hηφc)
    have hI2 : ∀ i, Integrable (fun w => g w * η1 i w * euclideanCoordDeriv i φ w) := fun i =>
      sorepr_int (fun _ _ => (hq i).continuous.continuousAt) (hφ1 i).continuous
        (hasCompactSupport_euclideanCoordDeriv hφc i)
    have hI3 : Integrable (fun w => b w * φ w) :=
      sorepr_int (fun _ _ => T3.continuousAt) hφ.continuous hφc
    have hI4 : Integrable (fun w => f w * (η w * φ w)) :=
      ((hφ.continuous.integrable_of_hasCompactSupport hφc).bdd_mul T1
        (Eventually.of_forall T1b)).congr (Eventually.of_forall fun w => mul_assoc _ _ _)
    have hI5 : Integrable (fun w => a w * φ w) :=
      sorepr_int (fun _ _ => haC.continuousAt) hφ.continuous hφc
    have hI6 : ∀ i, Integrable (fun w =>
        (g1 i w * η1 i w + g w * euclideanCoordDeriv i (η1 i) w) * φ w) := fun i =>
      sorepr_int (fun _ _ => ((T2 i).add (T4 i)).continuousAt) hφ.continuous hφc
    have hB : ∀ i, ∫ w, g w * η1 i w * euclideanCoordDeriv i φ w =
        -∫ w, (g1 i w * η1 i w + g w * euclideanCoordDeriv i (η1 i) w) * φ w := by
      intro i
      have hpr : ∀ w, fderiv ℝ (fun y => g y * η1 i y) w (basisVec i) =
          g1 i w * η1 i w + g w * euclideanCoordDeriv i (η1 i) w := by
        intro w
        by_cases hw : w ∈ tsupport η
        · rw [fderiv_fun_mul ((hgat w (hηD hw)).differentiableAt one_ne_zero)
            ((hη1C i).differentiable (by simp) w)]
          simp only [add_apply, smul_apply, smul_eq_mul, hg1, euclideanCoordDeriv]
          ring
        have h1 : η1 i w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (hη1s i h)
        have h2 : euclideanCoordDeriv i (η1 i) w = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hw (hη1s i (tsupport_euclideanCoordDeriv_subset_tsupport i _ h))
        have h3 : w ∉ tsupport (fun y => g y * η1 i y) := fun h =>
          hw (hη1s i (tsupport_mul_subset_right h))
        rw [fderiv_of_notMem_tsupport ℝ h3, h1, h2]
        simp
      have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := volume)
        (f := fun y => g y * η1 i y) (g := φ) (v := basisVec i)
        (by simpa only [hpr] using hI6 i) (hI2 i)
        (sorepr_int (fun _ _ => (hq i).continuous.continuousAt) hφ.continuous hφc)
        (fun w _ => (hq i).differentiable one_ne_zero w) (fun w _ => hφ.differentiable (by simp) w)
      simp only [hpr] at h1
      exact h1
    have hBs : ∑ i, ∫ w, g w * η1 i w * euclideanCoordDeriv i φ w =
        -((∫ w, a w * φ w) + ∫ w, b w * φ w) := by
      simp only [hB, Finset.sum_neg_distrib]
      rw [← integral_finsetSum _ fun i _ => hI6 i, ← integral_add hI5 hI3]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← add_mul]
      rfl
    have hI7 := (integrable_finsetSum Finset.univ fun i _ => hI2 i).const_mul 2
    have hlhs : ∫ w, v w * euclideanCoordLaplacian φ w =
        (∫ w, g w * euclideanCoordLaplacian (fun y => η y * φ y) w) -
        2 * (∑ i, ∫ w, g w * η1 i w * euclideanCoordDeriv i φ w) - ∫ w, b w * φ w := by
      rw [← integral_finsetSum _ fun i _ => hI2 i, ← integral_const_mul,
        ← integral_sub (f := fun w => g w * euclideanCoordLaplacian (fun y => η y * φ y) w) hI1 hI7,
        ← integral_sub (f := fun w => g w * euclideanCoordLaplacian (fun y => η y * φ y) w -
          2 * ∑ i, g w * η1 i w * euclideanCoordDeriv i φ w) (hI1.sub hI7) hI3]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only
      rw [sorepr_laplacian_mul (hηC.contDiffAt.of_le (by norm_cast))
        (hφ.contDiffAt.of_le (by norm_cast))]
      simp only [hv, hb, hη1def, mul_assoc, ← Finset.mul_sum]
      ring
    have hrhs : ∫ w, h w * φ w = (∫ w, f w * (η w * φ w)) - 2 * (∫ w, a w * φ w) -
        ∫ w, b w * φ w := by
      rw [← integral_const_mul,
        ← integral_sub (f := fun w => f w * (η w * φ w)) hI4 (hI5.const_mul 2),
        ← integral_sub (f := fun w => f w * (η w * φ w) - 2 * (a w * φ w))
          (hI4.sub (hI5.const_mul 2)) hI3]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [hh]
      ring
    rw [hlhs, hrhs, hA, hBs]
    ring
  have hrep := sorepr_repr_of_bound hd k x hvC hvc hhm hBh hhc heq
  have hvg : v =ᶠ[𝓝 x] g := by
    filter_upwards [hη1] with y hy
    simp [hv, hy]
  rw [hvg.fderiv_eq] at hrep
  rw [hrep]
  -- the right side
  have hNd : ∀ w, w ≠ x → DifferentiableAt ℝ N w := fun w hw =>
    (sorepr_kernel_contDiffAt k hw (n := 1)).differentiableAt one_ne_zero
  set N1 : Fin d → Vec d → ℝ := fun i => euclideanCoordDeriv i N with hN1
  have hN1c : ∀ i, ∀ w, w ≠ x → ContinuousAt (N1 i) w := fun i w hw =>
    ((sorepr_kernel_contDiffAt k hw (n := 1)).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const
  have hΔM : ∀ w, euclideanCoordLaplacian M w =
      -(N w * euclideanCoordLaplacian η w) - 2 * ∑ i, η1 i w * N1 i w := by
    intro w
    by_cases hw : w = x
    · subst hw
      have h1 : M =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [hη1] with y hy
        simp [hM, hy]
      have h3 : ∀ i, η1 i w = 0 := fun i => (hη1x i).self_of_nhds
      have h4 : euclideanCoordLaplacian η w = 0 := Finset.sum_eq_zero fun i _ => by
        change fderiv ℝ (η1 i) w (basisVec i) = 0
        have : η1 i =ᶠ[𝓝 w] fun _ => 0 := hη1x i
        rw [this.fderiv_eq]
        simp
      simp [sorepr_lap_zero (notMem_tsupport_iff_eventuallyEq.2 h1), h3, h4]
    have ha : ContDiffAt ℝ 2 (fun y => 1 - η y) w :=
      contDiffAt_const.sub (hηC.contDiffAt.of_le (by norm_cast))
    have hd1 : ∀ i y, euclideanCoordDeriv i (fun y => 1 - η y) y = -η1 i y := fun i y => by
      change fderiv ℝ (fun y => 1 - η y) y (basisVec i) = _
      rw [fderiv_const_sub]
      rfl
    have hl1 : euclideanCoordLaplacian (fun y => 1 - η y) w = -euclideanCoordLaplacian η w := by
      unfold euclideanCoordLaplacian
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change fderiv ℝ (euclideanCoordDeriv i (fun y => 1 - η y)) w (basisVec i) = _
      rw [show euclideanCoordDeriv i (fun y => 1 - η y) = fun y => -η1 i y from funext (hd1 i),
        fderiv_fun_neg]
      rfl
    rw [hM, sorepr_laplacian_mul ha (sorepr_kernel_contDiffAt k hw (n := 2)),
      sorepr_kernel_harmonic k hw, hl1]
    simp only [hd1, neg_mul, Finset.sum_neg_distrib, mul_zero, zero_add, mul_neg]
    simp only [hN1]
    ring
  set c : Vec d → ℝ := fun w => ∑ i, N1 i w * (g w * η1 i w) with hc
  have hT5 : ∀ i, Continuous (fun w => N1 i w * (g w * η1 i w)) := fun i =>
    sorepr_continuous_mul (fun w hw => hN1c i w (hη1ne i w (tsupport_mul_subset_right hw)))
      (sorepr_continuous_mul (fun w hw => (hgat w (hηD (hη1s i hw))).continuousAt)
        (hη1C i).continuous)
  have hT5c : ∀ i, HasCompactSupport (fun w => N1 i w * (g w * η1 i w)) := fun i =>
    (hη1c i).mul_left.mul_left
  have hI1 : Integrable (fun w => N w * (f w * η w)) := sorepr_integrable_mul_of_bound hd k x T1 T1b T1c
  have hI2 : Integrable (fun w => N w * a w) := sorepr_integrable_mul hd k x haC hac
  have hI3 : Integrable (fun w => N w * b w) := sorepr_integrable_mul hd k x T3 T3c
  have hI4 : Integrable c := integrable_finsetSum _ fun i _ =>
    (hT5 i).integrable_of_hasCompactSupport (hT5c i)
  -- the integration by parts of `𝖭 g ∇η`
  have hibp : ∫ w, N w * a w = -(∫ w, c w) - ∫ w, N w * b w := by
    have hI5 : ∀ i, Integrable (fun w => N w * (g1 i w * η1 i w)) := fun i =>
      sorepr_integrable_mul hd k x (T2 i) (hη1c i).mul_left
    have hI6 : ∀ i, Integrable (fun w =>
        N1 i w * (g w * η1 i w) + N w * (g w * euclideanCoordDeriv i (η1 i) w)) := fun i =>
      ((hT5 i).integrable_of_hasCompactSupport (hT5c i)).add
        (sorepr_integrable_mul hd k x (T4 i) (T4c i))
    have h1 : ∀ i, ∫ w, N w * (g1 i w * η1 i w) =
        -∫ w, (N1 i w * (g w * η1 i w) + N w * (g w * euclideanCoordDeriv i (η1 i) w)) := by
      intro i
      set q : Vec d → ℝ := fun w => N w * η1 i w with hq
      have hsupp : tsupport q ⊆ tsupport (η1 i) := tsupport_mul_subset_right
      have hqC : ContDiff ℝ 1 q := by
        refine contDiff_iff_contDiffAt.2 fun w => ?_
        by_cases hw : w ∈ tsupport (η1 i)
        · exact (sorepr_kernel_contDiffAt k (hη1ne i w hw)).mul
            ((hη1C i).contDiffAt.of_le (by norm_cast))
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hw (hsupp h)] with y hy
        exact hy
      have hpr : ∀ w, fderiv ℝ q w (basisVec i) * g w =
          N1 i w * (g w * η1 i w) + N w * (g w * euclideanCoordDeriv i (η1 i) w) := by
        intro w
        by_cases hw : w ∈ tsupport (η1 i)
        · rw [hq, fderiv_fun_mul (hNd w (hη1ne i w hw)) ((hη1C i).differentiable (by simp) w)]
          simp only [add_apply, smul_apply, smul_eq_mul, hN1, euclideanCoordDeriv]
          ring
        have h1 : η1 i w = 0 := image_eq_zero_of_notMem_tsupport hw
        have h2 : euclideanCoordDeriv i (η1 i) w = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hw (tsupport_euclideanCoordDeriv_subset_tsupport i _ h)
        rw [fderiv_of_notMem_tsupport ℝ fun h => hw (hsupp h), h1, h2]
        simp
      have hpr' : ∀ w, q w * fderiv ℝ g w (basisVec i) = N w * (g1 i w * η1 i w) := fun w => by
        simp only [hq, hg1, euclideanCoordDeriv]
        ring
      have h0 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := volume)
        (f := q) (g := g) (v := basisVec i) (by simpa only [hpr] using hI6 i)
        (by simpa only [hpr'] using hI5 i)
        ((sorepr_int (a := g) (fun w hw => (hgat w (hηD (hη1s i (hsupp hw)))).continuousAt)
          hqC.continuous (hη1c i).mul_left).congr (Eventually.of_forall fun w => mul_comm _ _))
        (fun w _ => hqC.differentiable one_ne_zero w)
        (fun w hw => (hgat w (hηD (hη1s i (hsupp hw)))).differentiableAt one_ne_zero)
      simpa only [hpr, hpr'] using h0
    have h2 : ∫ w, N w * a w = ∑ i, ∫ w, N w * (g1 i w * η1 i w) := by
      rw [← integral_finsetSum _ fun i _ => hI5 i]
      simp only [ha, Finset.mul_sum]
    rw [h2, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_neg_distrib,
      ← integral_finsetSum _ fun i _ => hI6 i, ← neg_add', ← integral_add hI4 hI3]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  -- symmetry of `G_D`
  have hsymm : ∫ w in D, f w * g₀ w = ∫ w in D, euclideanCoordLaplacian M w * g w := by
    have h1 : ∫ w in D, f w * g₀ w = ∫ w in D, f w * u₀.toFun w := by
      refine integral_congr_ae ?_
      filter_upwards [hg₀u] with w hw
      rw [hw]
    have h2 : ∫ w in D, euclideanCoordLaplacian M w * g w =
        ∫ w in D, (∑ i, fderiv ℝ F₀ w (basisVec i) i) * z.toFun w := by
      refine integral_congr_ae ?_
      filter_upwards [hgae] with w hw
      rw [hw, hdiv]
    rw [h1, h2, ← hz u₀, ← hu₀ z]
    exact integral_congr_ae (Eventually.of_forall fun w =>
      Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have hlhs : ∫ w, N w * h w =
      (∫ w, N w * (f w * η w)) - 2 * (∫ w, N w * a w) - ∫ w, N w * b w := by
    rw [← integral_const_mul,
      ← integral_sub (f := fun w => N w * (f w * η w)) hI1 (hI2.const_mul 2),
      ← integral_sub (f := fun w => N w * (f w * η w) - 2 * (N w * a w))
        (hI1.sub (hI2.const_mul 2)) hI3]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hh]
    ring
  have hMg : ∫ w in D, euclideanCoordLaplacian M w * g w =
      -(∫ w, N w * b w) - 2 * (∫ w, c w) := by
    rw [← integral_const_mul, ← integral_neg,
      ← integral_sub (f := fun w => -(N w * b w)) hI3.neg (hI4.const_mul 2),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by rw [hg'0 w hw, mul_zero]]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have e : c w = g w * ∑ i, η1 i w * N1 i w := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [hΔM, e, hb]
    ring
  have hrhs : ∫ w in D, (N w + H w) * f w =
      (∫ w, N w * (f w * η w)) - ∫ w in D, f w * g₀ w := by
    have hfB : MemLp f ∞ (volume.restrict D) :=
      memLp_top_of_bound hfm B ((ae_restrict_iff' hDm).2 (Eventually.of_forall hB))
    have hfin : IsFiniteMeasure (volume.restrict D) :=
      ⟨by rw [Measure.restrict_apply_univ, hD]; exact measure_ball_lt_top⟩
    have hg₀m : MemLp g₀ ∞ (volume.restrict D) := by
      have hcpt : IsCompact (closure D) := by
        rw [hD, closure_ball _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]; exact isCompact_closedBall _ _
      obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hg₀C.continuousOn
      exact memLp_top_of_bound ((hg₀C.continuousOn.mono subset_closure).aestronglyMeasurable hDm) C
        ((ae_restrict_iff' hDm).2 (Eventually.of_forall fun w hw => hC w (subset_closure hw)))
    have hI7 : Integrable (fun w => f w * g₀ w) (volume.restrict D) :=
      (hfB.integrable le_top).mul_of_top_left hg₀m
    rw [show (∫ w, N w * (f w * η w)) = ∫ w in D, N w * (f w * η w) from
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hw (hηD h)), mul_zero, mul_zero]).symm,
      ← integral_sub (f := fun w => N w * (f w * η w)) hI1.restrict hI7]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hH, hM]
    ring
  change _ = ∫ w in D, (N w + H w) * f w
  rw [hlhs, hrhs, hsymm, hMg, hibp]
  ring

/-- **Lemma 13.2(ii).** For `x ∈ D` there is a Lipschitz function `H`, harmonic in `D` and equal to
`-𝖭` outside `D`, depending only on `d`, `k` and `x`, with `∂_k u(x) = ∫_D (𝖭 + H) f` for all
`F ∈ C¹(D̄)`, `f = ∇·F` and `u` the `C¹(D̄)` representative of `𝓡F`. -/
theorem sorepr_formula [NeZero d] (k : Fin d) {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) :
    ∃ H : Vec d → ℝ, (∃ L : ℝ≥0, LipschitzWith L H) ∧
      (∀ w ∉ cube (0 : Vec d) 0, H w = -sorepr_kernel k x w) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) H (cube (0 : Vec d) 0) ∧
      (∀ w ∈ cube (0 : Vec d) 0, euclideanCoordLaplacian H w = 0) ∧
      ∀ F : Vec d → Vec d, ContDiffOn ℝ 1 F (closure (cube (0 : Vec d) 0)) →
        ∀ g : Vec d → ℝ, IsShellResponseC1 F g →
          fderiv ℝ g x (basisVec k) = ∫ w in cube (0 : Vec d) 0,
            (sorepr_kernel k x w + H w) * ∑ i, fderiv ℝ F w (basisVec i) i := by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := sorepr_formula_of_weak k hx
  refine ⟨H, h1, h2, h3, h4, fun F hF g hg => ?_⟩
  obtain ⟨g', hg', hg'0⟩ := sogreen_c1 hF
  obtain rfl := hg.unique hg'
  rw [sofrac_cube_eq] at hF
  obtain ⟨z, hz1, -, hz⟩ := sogreen_response hF
  obtain ⟨⟨B, hB⟩, -⟩ := sgweak_bounds hF
  exact h5 _ (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_pi_apply i).comp (measurable_fderiv_apply_const ℝ F _)).aestronglyMeasurable B
    (fun w hw => hB w (sofrac_cube_eq ▸ hw)) z hz g hg.1 (hg.2.1.trans hz1.symm) hg'0

end IntermittentField
