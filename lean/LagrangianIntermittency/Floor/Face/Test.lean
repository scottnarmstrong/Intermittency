module

public import LagrangianIntermittency.Floor.Face.Bump
public import AnomalousScaling.Weighted.Basic.Affine

/-! # The box test functions (`sections/06-floor.tex:29-31`)

`lifaceTest y r δ x = ∏ₖ lifaceBump (yₖ - r) (yₖ + r) δ (xₖ)` is a smooth compactly supported
function with values in `[0, 1]`, equal to `1` on the closed cube `closedBall y r`, supported in
`closedBall y (r + δ)`. Its derivative in the direction `eᵢ` is the product of the derivative of the
`i`-th factor and the remaining factors. -/

public section

open MeasureTheory Set Metric Homogenization

namespace LagrangianIntermittency

variable {d : ℕ}

/-- The product of the one-dimensional bumps around the cube `closedBall y r`. -/
@[expose] noncomputable def lifaceTest (y : Vec d) (r δ : ℝ) (x : Vec d) : ℝ :=
  ∏ k, lifaceBump (y k - r) (y k + r) δ (x k)

variable {y : Vec d} {r δ : ℝ}

private theorem liface_mem_closedBall {ρ : ℝ} (hρ : 0 ≤ ρ) {x : Vec d} :
    x ∈ closedBall y ρ ↔ ∀ k, y k - ρ ≤ x k ∧ x k ≤ y k + ρ := by
  rw [mem_closedBall, dist_pi_le_iff hρ]
  refine forall_congr' fun k ↦ ?_
  rw [Real.dist_eq, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem lifaceTest_contDiff : ContDiff ℝ (⊤ : ℕ∞) (lifaceTest y r δ) :=
  contDiff_prod fun k _ ↦ lifaceBump_contDiff.comp (contDiff_apply ℝ ℝ k)

theorem lifaceTest_nonneg (hr : 0 ≤ r) (hδ : 0 < δ) (x : Vec d) : 0 ≤ lifaceTest y r δ x :=
  Finset.prod_nonneg fun k _ ↦ lifaceBump_nonneg hδ (by linarith) _

theorem lifaceTest_le_one (hr : 0 ≤ r) (hδ : 0 < δ) (x : Vec d) : lifaceTest y r δ x ≤ 1 :=
  Finset.prod_le_one₀ (fun k _ ↦ lifaceBump_nonneg hδ (by linarith) _) fun k _ ↦ lifaceBump_le_one _

theorem lifaceTest_of_mem (hr : 0 ≤ r) (hδ : 0 < δ) {x : Vec d} (hx : x ∈ closedBall y r) :
    lifaceTest y r δ x = 1 :=
  Finset.prod_eq_one fun k _ ↦ lifaceBump_of_mem hδ (by linarith [((liface_mem_closedBall hr).1 hx k).1])
    (by linarith [((liface_mem_closedBall hr).1 hx k).2])

theorem lifaceTest_of_notMem (hr : 0 ≤ r) (hδ : 0 < δ) {x : Vec d} (hx : x ∉ closedBall y (r + δ)) :
    lifaceTest y r δ x = 0 := by
  rw [liface_mem_closedBall (by linarith)] at hx
  push Not at hx
  obtain ⟨k, hk⟩ := hx
  refine Finset.prod_eq_zero (Finset.mem_univ k) (lifaceBump_of_notMem hδ (by linarith) ?_)
  simp only [mem_Icc, not_and_or, not_le]
  by_cases h : y k - (r + δ) ≤ x k
  · exact Or.inr (by linarith [hk h])
  · exact Or.inl (by linarith)

theorem lifaceTest_tsupport_subset (hr : 0 ≤ r) (hδ : 0 < δ) :
    tsupport (lifaceTest y r δ) ⊆ closedBall y (r + δ) :=
  closure_minimal (fun _ hx ↦ by_contra fun h ↦ hx (lifaceTest_of_notMem hr hδ h)) isClosed_closedBall

theorem lifaceTest_hasCompactSupport (hr : 0 ≤ r) (hδ : 0 < δ) :
    HasCompactSupport (lifaceTest y r δ) :=
  HasCompactSupport.intro (isCompact_closedBall y (r + δ)) fun _ hx ↦ lifaceTest_of_notMem hr hδ hx

/-- The derivative of the test function in the direction `eᵢ`. -/
theorem lifaceTest_fderiv (i : Fin d) (x : Vec d) :
    fderiv ℝ (lifaceTest y r δ) x (basisVec i) =
      (lifaceDens (y i - r - δ) δ (x i) - lifaceDens (y i + r) δ (x i)) *
        ∏ k ∈ Finset.univ.erase i, lifaceBump (y k - r) (y k + r) δ (x k) := by
  have hφ : DifferentiableAt ℝ (lifaceTest y r δ) x :=
    (lifaceTest_contDiff.differentiable (by simp)) x
  have hL : HasDerivAt (fun t : ℝ ↦ x + t • basisVec i) (basisVec i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec i)).const_add x
  have h1 := hφ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp)
  have h2 : HasDerivAt (fun t : ℝ ↦ lifaceTest y r δ (x + t • basisVec i))
      ((lifaceDens (y i - r - δ) δ (x i) - lifaceDens (y i + r) δ (x i)) *
        ∏ k ∈ Finset.univ.erase i, lifaceBump (y k - r) (y k + r) δ (x k)) 0 := by
    have hfun : (fun t : ℝ ↦ lifaceTest y r δ (x + t • basisVec i)) = fun t ↦
        lifaceBump (y i - r) (y i + r) δ (x i + t) *
          ∏ k ∈ Finset.univ.erase i, lifaceBump (y k - r) (y k + r) δ (x k) := by
      funext t
      rw [lifaceTest, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp [basisVec]
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        simp [basisVec, Finset.ne_of_mem_erase hk]
    rw [hfun]
    have := (lifaceBump_hasDerivAt (a := y i - r) (b := y i + r) (δ := δ) (x i + 0)).comp_const_add
      (x i) (0 : ℝ)
    simpa using this.mul_const _
  simpa using h1.unique h2

end LagrangianIntermittency
