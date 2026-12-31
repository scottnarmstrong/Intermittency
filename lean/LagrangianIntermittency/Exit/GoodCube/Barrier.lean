module

public import SpontaneousStochasticity.Viscous.Exist.Representative
import AnomalousScaling.Weighted.Basic.Affine
import AnomalousScaling.Fresh.Shell.Matrix
import SpontaneousStochasticity.Localexit.PoissonComparison

/-!
# Torsion bounds on an axis-parallel cube (Lemma 10.3, 07:98)

For the solution `v ∈ H¹₀(U)` of `-σ Δv = 1` on a cube `U` of side `r`, comparison with the
quadratic barriers `(s - |x - c|²)/(2d)` gives `σ v ≤ r²/8` on `U` and `σ v ≥ r²/(18 d)` on the
concentric cube of side `r/3`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form SpontaneousStochasticity Set
open Algsuperdiff.Section5.Support (vecFieldDiv)

namespace LagrangianIntermittency.Exit

variable {d : ℕ}

private noncomputable def ljgoodBarrier (c : Vec d) (s : ℝ) (x : Vec d) : ℝ :=
  (s - ∑ i, (x i - c i) ^ 2) / (2 * d)

private theorem ljgoodBarrier_contDiff (c : Vec d) (s : ℝ) :
    ContDiff ℝ 2 (ljgoodBarrier c s) := by
  unfold ljgoodBarrier
  fun_prop

private theorem ljgoodBarrier_fderiv (c : Vec d) (s : ℝ) (x : Vec d) (i : Fin d) :
    fderiv ℝ (ljgoodBarrier c s) x (basisVec i) = -(x i - c i) / d := by
  have h : HasFDerivAt (ljgoodBarrier c s)
      ((2 * d : ℝ)⁻¹ • -∑ j, (2 * (x j - c j)) • ContinuousLinearMap.proj (R := ℝ) j) x := by
    have hj (j : Fin d) : HasFDerivAt (fun y : Vec d => (y j - c j) ^ 2)
        ((2 * (x j - c j)) • ContinuousLinearMap.proj (R := ℝ) j) x := by
      have h := ((hasFDerivAt_apply (𝕜 := ℝ) j x).sub_const (c j)).pow 2
      simpa using h
    have hs := ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hj j).const_sub s).const_mul
      (2 * d : ℝ)⁻¹
    refine hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [ljgoodBarrier, div_eq_inv_mul]
  rw [h.fderiv]
  simp [basisVec_apply, Finset.sum_ite_eq']
  ring

/-- The barrier solves `-Δφ = 1`. -/
private theorem ljgoodBarrier_weak [NeZero d] {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (c : Vec d) (s : ℝ) (ψ : H10Function U) :
    ∫ x in U, vecDot ((H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU
        ((ljgoodBarrier_contDiff c s).of_le one_le_two)).grad x) (ψ.toH1Function.grad x) =
      ∫ x in U, ψ.toH1Function.toFun x := by
  have h := (SpontaneousStochasticity.Localexit.localexit_smooth_poisson hU
    (ljgoodBarrier_contDiff c s)).2 ψ
  have hdiv (x : Vec d) : -vecFieldDiv
      (fun y i => fderiv ℝ (ljgoodBarrier c s) y (basisVec i)) x = 1 := by
    have hi (i : Fin d) : fderiv ℝ (fun y => -(y i - c i) / (d : ℝ)) x (basisVec i) =
        -(d : ℝ)⁻¹ := by
      have h : HasFDerivAt (fun y : Vec d => -(y i - c i) / (d : ℝ))
          ((d : ℝ)⁻¹ • -ContinuousLinearMap.proj (R := ℝ) i) x := by
        have h := (((hasFDerivAt_apply (𝕜 := ℝ) i x).sub_const (c i)).neg).const_mul (d : ℝ)⁻¹
        refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
        simp only [div_eq_inv_mul, Pi.neg_apply]
      rw [h.fderiv]
      simp [basisVec_apply]
    simp only [vecFieldDiv, ljgoodBarrier_fderiv, hi, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [NeZero.ne d]
  simp only [hdiv, one_mul, matVecMul_one] at h
  exact h

/-- **Torsion bounds** (07:98). If `v ∈ H¹₀(U)` solves `-σ Δv = 1` on the cube `U` of side `r`
and `V` is a continuous representative, then `σ V ≤ r²/8` on `U` and `σ V ≥ r²/(18 d)` on the
concentric cube of side `r/3`. -/
theorem ljgood_torsion_bounds [NeZero d] (z : Vec d) {r σ : ℝ} (hr : 0 < r)
    (v : H10Function (openCube z r))
    (hv : ∀ ψ : H10Function (openCube z r),
      σ * ∫ x in openCube z r, vecDot (v.toH1Function.grad x) (ψ.toH1Function.grad x) =
        ∫ x in openCube z r, ψ.toH1Function.toFun x)
    {V : Vec d → ℝ} (hVc : ContinuousOn V (openCube z r))
    (hV : V =ᵐ[volume.restrict (openCube z r)] v.toH1Function.toFun) :
    (∀ x ∈ openCube z r, σ * V x ≤ r ^ 2 / 8) ∧
      ∀ x ∈ openCube z (r / 3), r ^ 2 / (18 * d) ≤ σ * V x := by
  have hU : IsOpenBoundedConvexDomain (openCube z r) :=
    Viscous.viscousCube_domain z r
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hmemU (x : Vec d) : x ∈ (openCube z r) ↔ ∀ i, |x i - z i| < r / 2 := by
    simp only [openCube, mem_univ_pi, mem_Ioo, abs_sub_lt_iff]
    exact forall_congr' fun i => by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  let S (c : Vec d) (s : ℝ) : H1Function (openCube z r) :=
    H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU
    ((ljgoodBarrier_contDiff c s).of_le one_le_two)
  have hS (c : Vec d) (s : ℝ) : (S c s).toFun = ljgoodBarrier c s := rfl
  have hint (a b : H1Function (openCube z r)) :
      Integrable (fun x => vecDot (a.grad x) (b.grad x)) (volume.restrict (openCube z r)) := by
    simp only [vecDot]
    exact integrable_finsetSum _ fun i _ => (a.gradMemL2 i).integrable_mul (b.gradMemL2 i)
  -- `σ v - φ` is harmonic
  have hharm (c : Vec d) (s : ℝ) (ψ : H10Function (openCube z r)) :
      ∫ x in (openCube z r), vecDot (matVecMul (1 : Mat d) ((σ • v.toH1Function - S c s).grad x))
        (ψ.toH1Function.grad x) = 0 := by
    have he : (fun x => vecDot (matVecMul (1 : Mat d) ((σ • v.toH1Function - S c s).grad x))
          (ψ.toH1Function.grad x)) =
        fun x => σ * vecDot (v.toH1Function.grad x) (ψ.toH1Function.grad x) -
          vecDot ((S c s).grad x) (ψ.toH1Function.grad x) := by
      funext x
      simp only [matVecMul_one, H1Function.sub_grad, H1Function.smul_grad, Pi.sub_apply,
        Pi.smul_apply, vecDot, smul_eq_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib,
        Finset.mul_sum]
    rw [he, integral_sub ((hint _ _).const_mul σ) (hint _ _), integral_const_mul, hv ψ,
      ljgoodBarrier_weak hU c s ψ, sub_self]
  have hσv : MemH10 (openCube z r) (fun x => σ * v.toH1Function.toFun x) := (σ • v).memH10
  have hpt {f g : Vec d → ℝ} (hf : ContinuousOn f (openCube z r))
      (hg : ContinuousOn g (openCube z r))
      (h : ∀ᵐ x ∂volume.restrict (openCube z r), f x ≤ g x) : ∀ x ∈ (openCube z r), f x ≤ g x :=
    DivergenceFormProcess.Form.le_of_ae_le_of_continuousOn hU.isOpen hf hg h
  constructor
  · have hnn : ∀ x ∈ (openCube z r), 0 ≤ ljgoodBarrier z (d * r ^ 2 / 4) x := by
      intro x hx
      refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
      refine (Finset.sum_le_card_nsmul _ _ (r ^ 2 / 4) fun i _ => ?_).trans_eq (by
        simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      have h := (hmemU x).1 hx i
      rw [show r ^ 2 / 4 = (r / 2) ^ 2 by ring]
      exact sq_le_sq' (abs_lt.1 h).1.le (abs_lt.1 h).2.le
    have h := AnomalousScaling.Weighted.ae_le_of_matched_trace hU
      (AnomalousScaling.Fresh.isUniformlyElliptic_one (openCube z r)) (hharm z (d * r ^ 2 / 4))
      (v := -S z (d * r ^ 2 / 4)) (M := 0) (by
        convert hσv using 1
        funext x
        simp [sub_eq_add_neg]) (fun x hx => by
        simpa only [H1Function.neg_toFun, hS] using neg_nonpos.2 (hnn x hx))
    intro x hx
    refine (hpt (f := fun x => σ * V x) (g := ljgoodBarrier z (d * r ^ 2 / 4))
      (continuousOn_const.mul hVc) (ljgoodBarrier_contDiff _ _).continuous.continuousOn
      ?_ x hx).trans ?_
    · filter_upwards [h, hV] with y hy hVy
      rw [H1Function.sub_toFun, H1Function.smul_toFun] at hy
      simp only [hS] at hy
      rw [hVy]
      linarith only [hy]
    · unfold ljgoodBarrier
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ ∑ i, (x i - z i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      linear_combination this
  · intro x hx
    have hx6 (i : Fin d) : |x i - z i| < r / 6 := by
      have h := hx i (mem_univ _)
      rw [abs_sub_lt_iff]
      constructor <;> linarith [h.1, h.2]
    have hxU : x ∈ (openCube z r) := (hmemU x).2 fun i => (hx6 i).trans (by linarith)
    let s : ℝ := (r / 3) ^ 2
    obtain ⟨p, hp, -⟩ := exists_h1_max_sub_const hU (S x s) 0
    simp only [sub_zero, hS] at hp
    let K : Set (Vec d) := {y | ∑ i, (y i - x i) ^ 2 ≤ s}
    have hKb (y : Vec d) (hy : y ∈ K) (i : Fin d) : |y i - x i| ≤ r / 3 :=
      abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun i => (y i - x i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans hy) (by positivity)
    have hK : IsCompact K := by
      refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
        ((Metric.isBounded_closedBall (x := x) (r := r / 3)).subset fun y hy => ?_)
      rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
      exact fun i => hKb y hy i
    have hKU : K ⊆ (openCube z r) := fun y hy => (hmemU y).2 fun i => by
      have h := abs_sub_le (y i) (x i) (z i)
      linarith [hKb y hy i, hx6 i]
    have hpH : MemH10 (openCube z r) p.toFun := memH10_of_compactSupport hU p hK hKU fun y hy => by
      rw [hp]
      exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_le.1 hy).le)
        (by positivity))
    have h := AnomalousScaling.Weighted.ae_le_of_matched_trace hU
      (AnomalousScaling.Fresh.isUniformlyElliptic_one (openCube z r))
      (u := -(σ • v.toH1Function - S x s)) (fun ψ => by
        have h := hharm x s ψ
        simp only [matVecMul_one] at h ⊢
        simp only [H1Function.neg_grad, Pi.neg_apply, vecDot, neg_mul, Finset.sum_neg_distrib,
          integral_neg, neg_eq_zero]
        exact h)
      (v := S x s - p) (M := 0) (by
        convert memH10_sub hpH hσv using 1
        funext y
        simp only [H1Function.neg_toFun, H1Function.sub_toFun, H1Function.smul_toFun]
        ring) (fun y _ => by
        rw [H1Function.sub_toFun, hp, hS]
        exact sub_nonpos.2 (le_max_left _ _))
    refine le_trans (le_of_eq ?_) (hpt (f := ljgoodBarrier x s) (g := fun y => σ * V y)
      (ljgoodBarrier_contDiff _ _).continuous.continuousOn (continuousOn_const.mul hVc)
      ?_ x hxU)
    · simp only [ljgoodBarrier, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, sub_zero, s]
      ring
    · filter_upwards [h, hV] with y hy hVy
      rw [H1Function.neg_toFun] at hy
      simp only [H1Function.sub_toFun, H1Function.smul_toFun, hS, neg_sub] at hy
      rw [hVy]
      linarith only [hy]

end LagrangianIntermittency.Exit
