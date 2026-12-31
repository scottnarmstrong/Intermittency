module

public import AZCondensed.Prelim.AffineFit.Formula
public import AZCondensed.Slopes.Matrix.AffineWeight
public import Homogenization.Sobolev.H1.Definitions
import Homogenization.Sobolev.Foundations.PoincareMeanZero
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Function.L2Space

/-! # Weighted gradient of the affine fit

Adapted from `AnomalousScaling/TwoLevel/Dipole/Representer.lean` (smooth integration by parts). The
convex-domain smooth approximation extends the identity to all of H¹. -/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Schauder
open scoped ENNReal Pointwise Topology

namespace AZCondensed.Prelim

variable {d : ℕ}

/-- Integration by parts against the weight `r² - (x - z)_i²`, which vanishes on the two faces
of the cube normal to `e_i`. -/
private theorem affineFit_byParts_smooth (z : Vec d) {r : ℝ} (hr : 0 < r) (i : Fin d)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ x in Metric.ball z r, (x i - z i) * ψ x =
      (1 / 2) * ∫ x in Metric.ball z r, (r ^ 2 - (x i - z i) ^ 2) * fderiv ℝ ψ x (basisVec i) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := i.pos; omega⟩
  set a : Vec (n + 1) := fun j => z j - r
  set b : Vec (n + 1) := fun j => z j + r
  have hab : a ≤ b := fun j => show z j - r ≤ z j + r by linarith
  set q : Vec (n + 1) → ℝ := fun x => r ^ 2 - (x i - z i) ^ 2 with hq
  have hqd : ∀ x, HasFDerivAt q
      (-((2 • (x i - z i) ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) => ℝ) i)) x := fun x =>
    (((hasFDerivAt_apply i x).sub_const (z i)).pow 2).const_sub (r ^ 2)
  set F : Vec (n + 1) → ℝ := fun x => q x * ψ x with hF
  have hFd : ∀ x, HasFDerivAt F (fderiv ℝ F x) x := fun x =>
    (((hqd x).differentiableAt).mul (hψ.differentiable one_ne_zero x)).hasFDerivAt
  have hFx : ∀ x, fderiv ℝ F x (Pi.single i 1) =
      q x * fderiv ℝ ψ x (basisVec i) - 2 * ((x i - z i) * ψ x) := by
    intro x
    have h := (hqd x).mul (hψ.differentiable one_ne_zero x).hasFDerivAt
    have hb : (basisVec i : Vec (n + 1)) = Pi.single i 1 := by
      funext j; simp [basisVec, Pi.single_apply]
    rw [show fderiv ℝ F x = _ from h.fderiv, hb]
    simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hqc : Continuous q := by fun_prop
  have hψ' : Continuous fun x => fderiv ℝ ψ x (basisVec i) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcont1 : Continuous fun x => q x * fderiv ℝ ψ x (basisVec i) := hqc.mul hψ'
  have hcont2 : Continuous fun x : Vec (n + 1) => (x i - z i) * ψ x :=
    ((continuous_apply i).sub continuous_const).mul hψ.continuous
  have hsum : ∀ x, (∑ j, (if j = i then fderiv ℝ F x else 0) (Pi.single j 1)) =
      fderiv ℝ F x (Pi.single i 1) := by
    intro x
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), ite_eq_left rfl]
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun j x => if j = i then F x else 0) (fun j x => if j = i then fderiv ℝ F x else 0) ∅
    Set.countable_empty
    (fun j => by
      split
      · exact (hqc.mul hψ.continuous).continuousOn
      · exact continuousOn_const)
    (fun x _ j => by
      split
      · exact hFd x
      · exact hasFDerivAt_const (0 : ℝ) x)
    (by
      simp only [hsum, hFx]
      exact (hcont1.sub (continuous_const.mul hcont2)).integrableOn_Icc)
  have hface : ∀ (j : Fin (n + 1)) (c : ℝ), c = z i - r ∨ c = z i + r → ∀ y : Fin n → ℝ,
      (if j = i then F (j.insertNth c y) else 0) = 0 := by
    intro j c hc y
    split
    next h =>
      subst h
      have : q (j.insertNth c y) = 0 := by
        simp only [hq, Fin.insertNth_apply_same]
        rcases hc with rfl | rfl <;> ring
      simp [hF, this]
    next => rfl
  have hzero : ∫ x in Set.Icc a b, (q x * fderiv ℝ ψ x (basisVec i)
      - 2 * ((x i - z i) * ψ x)) = 0 := by
    simp only [hsum, hFx] at hdiv
    rw [hdiv]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h : ∀ c : ℝ, (j = i → c = z i - r ∨ c = z i + r) →
        ∫ y in Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
          (if j = i then F (j.insertNth c y) else 0) = 0 := by
      intro c hc
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      by_cases hj : j = i
      · exact hface j c (hc hj) y
      · simp [hj]
    rw [h (b j) (fun hj => Or.inr (by rw [hj])), h (a j) (fun hj => Or.inl (by rw [hj])),
      sub_self]
  have hae : (Metric.ball z r : Set (Vec (n + 1))) =ᵐ[volume] Set.Icc a b := by
    rw [ball_pi z hr]
    simp only [Real.ball_eq_Ioo]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  have h1 : IntegrableOn (fun x => q x * fderiv ℝ ψ x (basisVec i)) (Set.Icc a b) :=
    hcont1.integrableOn_Icc
  have h2 : IntegrableOn (fun x => 2 * ((x i - z i) * ψ x)) (Set.Icc a b) :=
    (continuous_const.mul hcont2).integrableOn_Icc
  rw [integral_sub h1 h2, integral_const_mul] at hzero
  rw [setIntegral_congr_set hae, setIntegral_congr_set hae]
  linarith

private theorem affineFit_memLp_ball {z : Vec d} {r : ℝ} {g : Vec d → ℝ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Metric.ball z r)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball z r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨B, hB⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hB x (Metric.ball_subset_closedBall hx)

private theorem affineFit_pairing_eq {μ : Measure (Vec d)} {f g : Vec d → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

private theorem affineFit_byParts_h1 (z : Vec d) {r : ℝ} (hr : 0 < r)
    (u : H1Function (Metric.ball z r)) (l : Fin d) :
    ∫ x in Metric.ball z r, (x l - z l) * u x =
      (1 / 2) * ∫ x in Metric.ball z r,
        (r ^ 2 - (x l - z l) ^ 2) * u.grad x l := by
  let U := Metric.ball z r
  let hU := isOpenBoundedConvexDomain_ball z hr
  have hr' : 0 < r / 2 := half_pos hr
  have hball : Metric.closedBall z (r / 2) ⊆ U :=
    Metric.closedBall_subset_ball (by linarith)
  let ψ : ℕ → H1Function U := H1Function.convexApproxSmoothH1 hU u z hr'
  let a : Vec d → ℝ := fun x ↦ x l - z l
  let b : Vec d → ℝ := fun x ↦ r ^ 2 - (x l - z l) ^ 2
  have ha : MemLp a 2 (volume.restrict U) :=
    affineFit_memLp_ball ((continuous_apply l).sub continuous_const)
  have hb : MemLp b 2 (volume.restrict U) :=
    affineFit_memLp_ball (by dsimp [b]; fun_prop)
  have hval := H1Function.tendsto_convexApproxSmoothH1_toScalarL2 hU u hball hr'
  have hgrad := H1Function.tendsto_convexApproxSmoothH1_gradCoordToScalarL2 hU u hball hr' l
  have hpair1 (w : H1Function U) :
      inner ℝ (ha.toLp a) w.toScalarL2 = ∫ x in U, a x * w x :=
    affineFit_pairing_eq ha w.memL2
  have hpair2 (w : H1Function U) :
      inner ℝ (hb.toLp b) (w.gradCoordToScalarL2 l) = ∫ x in U, b x * w.grad x l :=
    affineFit_pairing_eq hb (w.gradMemL2 l)
  have hleft := (tendsto_const_nhds (x := ha.toLp a)).inner (𝕜 := ℝ) hval
  have hright := ((tendsto_const_nhds (x := hb.toLp b)).inner (𝕜 := ℝ) hgrad).const_mul (1/2 : ℝ)
  change Tendsto (fun n ↦ inner ℝ (ha.toLp a) (ψ n).toScalarL2) atTop
    (𝓝 (inner ℝ (ha.toLp a) u.toScalarL2)) at hleft
  change Tendsto (fun n ↦ (1 / 2 : ℝ) * inner ℝ (hb.toLp b) ((ψ n).gradCoordToScalarL2 l))
    atTop (𝓝 ((1 / 2 : ℝ) * inner ℝ (hb.toLp b) (u.gradCoordToScalarL2 l))) at hright
  simp only [hpair1] at hleft
  simp only [hpair2] at hright
  exact tendsto_nhds_unique hleft (hright.congr fun n ↦ by
    have hc := contDiff_convexApproxSmoothRepresentative
      (U := U) (ρ := unitConvexApproxKernel (d := d)) (u := u.toFun)
      (p := (2 : ENNReal)) (x0 := z) (r := r / 2) (ε := unitConvexApproxScale n)
      hU.isOpen.measurableSet (isConvexApproxKernel_unitConvexApproxKernel (d := d))
      (by norm_num : (1 : ENNReal) ≤ 2) u.memL2 hr'
      (H1Function.unitConvexApproxScale_pos_meanZero n)
    have h := affineFit_byParts_smooth z hr l (hc.of_le (by simp))
    change (1 / 2 : ℝ) * (∫ x in U, b x * (ψ n).grad x l) = ∫ x in U, a x * ψ n x
    simp only [ψ, H1Function.convexApproxSmoothH1_toFun, H1Function.convexApproxSmoothH1_grad]
    exact h.symm)

/-- Equation (8.18). The coordinate slope of the best affine approximation is the centred moment of
the function, and equivalently the polynomially weighted mean of its derivative. -/
theorem affineMinimizerPair_cube_weighted_grad (z : Vec d) (c : ℤ)
    (f : H1Function (cube z c)) (l : Fin d) :
    (affineMinimizerPair (cube z c) f).2 l =
      12 * (3 : ℝ) ^ (-2 * c) * volumeAverage (cube z c) (fun x ↦ (x l - z l) * f x) ∧
    (affineMinimizerPair (cube z c) f).2 l =
      volumeAverage (cube z c) (fun x ↦ AZCondensed.Slopes.affineFitWeight z c l x * f.grad x l) := by
  have hformula := (affineMinimizerPair_cube_formula z c f f.memL2).2.1 l
  refine ⟨hformula, ?_⟩
  let s : ℝ := (3 : ℝ) ^ c
  have hs : 0 < s := by dsimp [s]; positivity
  have hU : cube z c = Metric.ball z (s / 2) := by
    ext x
    rw [mem_cube_iff_coord, Metric.mem_ball, dist_pi_lt_iff (half_pos hs)]
    simp only [Real.dist_eq]
    dsimp [s]
    ring_nf
  have h : ∫ x in cube z c, (x l - z l) * f x =
      (1 / 2) * ∫ x in cube z c, ((s / 2) ^ 2 - (x l - z l) ^ 2) * f.grad x l := by
    generalize hQ : cube z c = Q at f ⊢
    rw [hQ] at hU
    subst Q
    exact affineFit_byParts_h1 z (half_pos hs) f l
  have hp : (3 : ℝ) ^ (-2 * c) = (s ^ 2)⁻¹ := by
    rw [show -2 * c = -(c * 2) by ring, zpow_neg, zpow_mul, zpow_ofNat]
  have hw (x : Vec d) : AZCondensed.Slopes.affineFitWeight z c l x * f.grad x l =
      (6 * (s ^ 2)⁻¹) * (((s / 2) ^ 2 - (x l - z l) ^ 2) * f.grad x l) := by
    rw [AZCondensed.Slopes.affineFitWeight, hp]
    field_simp
    ring
  rw [hformula, volumeAverage, volumeAverage, h, hp]
  simp only [hw, integral_const_mul]
  ring

end AZCondensed.Prelim
