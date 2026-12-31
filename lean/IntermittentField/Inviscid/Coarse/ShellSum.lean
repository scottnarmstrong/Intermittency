module

public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.Frozen.Defs.coeffField

/-!
# The skew size of a finite sum of shells

Deterministic estimates behind (e.inv.upper) of *The intermittent field*
(`sections/07-inviscid.tex`, Lemma 7.2): the oscillation `a_0 - a_n` is the finite shell sum
`∑_{n < i ≤ 0} j_i` off the exceptional set and vanishes on it, and the `skewSize` of a finite shell
sum is controlled by the suprema of the shell weights `|j_i| + 3^i |∇j_i| + 3^{2i} |∇²j_i|`, that is
by `Root.shellSize`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Frozen.Assumptions
  Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

private theorem ivcoarse_frozen_mdn_le (D : Vec d →L[ℝ] Mat d) :
    Algsuperdiff.Frozen.Section24.matrixDerivativeNorm D ≤
      ShellField.matrixDerivativeNorm D := by
  refine csSup_le ⟨_, ⟨⟨0, by simp [Homogenization.Book.Ch02.vecNorm]⟩, rfl⟩⟩ ?_
  rintro _ ⟨v, rfl⟩
  have := ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm D v.1 v.2
  simpa [Homogenization.Book.Ch02.matrixNorm_eq_matrixOperatorNorm] using this

private theorem ivcoarse_frozen_msdn_le (H : Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) :
    Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm H ≤
      ShellField.matrixSecondDerivativeNorm H := by
  refine csSup_le ⟨_, ⟨⟨0, by simp [Homogenization.Book.Ch02.vecNorm]⟩, rfl⟩⟩ ?_
  rintro _ ⟨v, rfl⟩
  exact (ivcoarse_frozen_mdn_le _).trans
    (ShellField.matrixDerivativeNorm_apply_le_matrixSecondDerivativeNorm H v.1 v.2)


private theorem ivcoarse_mdn_zero : ShellField.matrixDerivativeNorm (0 : Vec d →L[ℝ] Mat d) = 0 := by
  refine le_antisymm (csSup_le ⟨0, none, rfl⟩ ?_) (ShellField.matrixDerivativeNorm_nonneg _)
  rintro _ ⟨o, rfl⟩
  cases o with
  | none => exact le_rfl
  | some v => simp [ShellField.matrixDerivativeNormValue, Homogenization.Book.Ch02.matrixOperatorNorm]

private theorem ivcoarse_msdn_zero :
    ShellField.matrixSecondDerivativeNorm (0 : Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) = 0 := by
  refine le_antisymm (csSup_le ⟨0, none, rfl⟩ ?_) (ShellField.matrixSecondDerivativeNorm_nonneg _)
  rintro _ ⟨o, rfl⟩
  cases o with
  | none => exact le_rfl
  | some v => simp only [ShellField.matrixSecondDerivativeNormValue]; exact ivcoarse_mdn_zero.le

private theorem ivcoarse_mdn_sum_le {ι : Type*} (s : Finset ι) (D : ι → Vec d →L[ℝ] Mat d) :
    ShellField.matrixDerivativeNorm (∑ i ∈ s, D i) ≤ ∑ i ∈ s, ShellField.matrixDerivativeNorm (D i) :=
  Finset.le_sum_of_subadditive _ ivcoarse_mdn_zero.le ShellField.matrixDerivativeNorm_add_le s D

private theorem ivcoarse_msdn_sum_le {ι : Type*} (s : Finset ι) (D : ι → Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) :
    ShellField.matrixSecondDerivativeNorm (∑ i ∈ s, D i) ≤
      ∑ i ∈ s, ShellField.matrixSecondDerivativeNorm (D i) :=
  Finset.le_sum_of_subadditive _ ivcoarse_msdn_zero.le ShellField.matrixSecondDerivativeNorm_add_le s D


/-- Derivatives of a finite sum of shells. -/
private theorem ivcoarse_hasFDerivAt_shellSum (s : Finset ℤ) (ω : ℤ → ShellField d) (y : Vec d) :
    HasFDerivAt (fun z ↦ ∑ i ∈ s, ω i z) (∑ i ∈ s, ShellField.deriv (ω i) y) y := by
  have := HasFDerivAt.fun_sum (u := s) (A := fun i ↦ (ω i : Vec d → Mat d))
    (A' := fun i ↦ ShellField.deriv (ω i) y) (x := y) fun i _ ↦ (ShellField.hasFDerivAt (ω i) y)
  exact this

private theorem ivcoarse_fderiv_shellSum (s : Finset ℤ) (ω : ℤ → ShellField d) :
    fderiv ℝ (fun z ↦ ∑ i ∈ s, ω i z) = fun y ↦ ∑ i ∈ s, ShellField.deriv (ω i) y :=
  funext fun y ↦ (ivcoarse_hasFDerivAt_shellSum s ω y).fderiv

private theorem ivcoarse_fderiv_fderiv_shellSum (s : Finset ℤ) (ω : ℤ → ShellField d) (y : Vec d) :
    fderiv ℝ (fderiv ℝ (fun z ↦ ∑ i ∈ s, ω i z)) y = ∑ i ∈ s, ShellField.secondDeriv (ω i) y := by
  rw [ivcoarse_fderiv_shellSum]
  have := HasFDerivAt.fun_sum (u := s) (A := fun i ↦ (ShellField.deriv (ω i) : Vec d → Vec d →L[ℝ] Mat d))
    (A' := fun i ↦ ShellField.secondDeriv (ω i) y) (x := y) fun i _ ↦ (ShellField.deriv_hasFDerivAt (ω i) y)
  exact this.fderiv


private theorem ivcoarse_weight_nonneg (i : ℤ) (j : ShellField d) (y : Vec d) : 0 ≤ Root.shellWeight i j y :=
  add_nonneg (add_nonneg (Homogenization.Book.Ch02.matrixOperatorNorm_nonneg _)
    (mul_nonneg (zpow_nonneg zero_le_three _) (ShellField.matrixDerivativeNorm_nonneg _)))
    (mul_nonneg (zpow_nonneg zero_le_three _) (ShellField.matrixSecondDerivativeNorm_nonneg _))

private theorem ivcoarse_mdn_le_weight (i : ℤ) (j : ShellField d) (y : Vec d) :
    ShellField.matrixDerivativeNorm (ShellField.deriv j y) ≤
      (3 : ℝ) ^ (-i) * Root.shellWeight i j y := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ i := zpow_pos three_pos _
  rw [zpow_neg, ← div_eq_inv_mul, le_div_iff₀ h3, mul_comm]
  unfold Root.shellWeight
  have := Homogenization.Book.Ch02.matrixOperatorNorm_nonneg (j y)
  have := ShellField.matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv j y)
  have : 0 ≤ (3 : ℝ) ^ (2 * i) := zpow_nonneg zero_le_three _
  nlinarith [mul_nonneg ‹0 ≤ (3 : ℝ) ^ (2 * i)› (ShellField.matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv j y))]

private theorem ivcoarse_msdn_le_weight (i : ℤ) (j : ShellField d) (y : Vec d) :
    ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j y) ≤
      (3 : ℝ) ^ (-(2 * i)) * Root.shellWeight i j y := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (2 * i) := zpow_pos three_pos _
  rw [zpow_neg, ← div_eq_inv_mul, le_div_iff₀ h3, mul_comm]
  unfold Root.shellWeight
  have := Homogenization.Book.Ch02.matrixOperatorNorm_nonneg (j y)
  have : 0 ≤ (3 : ℝ) ^ i := zpow_nonneg zero_le_three _
  nlinarith [mul_nonneg ‹0 ≤ (3 : ℝ) ^ i› (ShellField.matrixDerivativeNorm_nonneg (ShellField.deriv j y))]


/-- Bound on a finite sum of shells by the suprema of the shell weights. -/
private theorem ivcoarse_skewSize_shellSum_le (σ : ℝ) (n : ℤ) (U : Set (Vec d)) (hU : MeasurableSet U)
    (ω : ℤ → ShellField d) (hn : ∀ i ∈ Finset.Ioc n 0, n < i) :
    skewSize σ n U (fun y ↦ ∑ i ∈ Finset.Ioc n 0, ω i y) ≤
      ENNReal.ofReal σ⁻¹ * ∑ i ∈ Finset.Ioc n 0, ENNReal.ofReal (2 * (3 : ℝ) ^ (n - i)) *
        ⨆ y ∈ U, ENNReal.ofReal (Root.shellWeight i (ω i) y) := by
  set W : ℤ → ℝ≥0∞ := fun i ↦ ⨆ y ∈ U, ENNReal.ofReal (Root.shellWeight i (ω i) y) with hW
  have hsw : ∀ i, ∀ y ∈ U, ENNReal.ofReal (Root.shellWeight i (ω i) y) ≤ W i :=
    fun i y hy ↦ le_iSup₂ (f := fun y (_ : y ∈ U) ↦ ENNReal.ofReal (Root.shellWeight i (ω i) y)) y hy
  have h1 : essSup (fun y ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixDerivativeNorm
      (fderiv ℝ (fun z ↦ ∑ i ∈ Finset.Ioc n 0, ω i z) y))) (volume.restrict U) ≤
      ∑ i ∈ Finset.Ioc n 0, ENNReal.ofReal ((3 : ℝ) ^ (-i)) * W i := by
    refine essSup_le_of_ae_le _ ((ae_restrict_iff' hU).2 (Filter.Eventually.of_forall fun y hy ↦ ?_))
    beta_reduce
    rw [ivcoarse_fderiv_shellSum]
    have hle : Algsuperdiff.Frozen.Section24.matrixDerivativeNorm (∑ i ∈ Finset.Ioc n 0, ShellField.deriv (ω i) y) ≤
        ∑ i ∈ Finset.Ioc n 0, (3 : ℝ) ^ (-i) * Root.shellWeight i (ω i) y :=
      (ivcoarse_frozen_mdn_le _).trans ((ivcoarse_mdn_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ivcoarse_mdn_le_weight i (ω i) y))
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (zpow_nonneg zero_le_three _)
      (ivcoarse_weight_nonneg i (ω i) y)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [ENNReal.ofReal_mul (zpow_nonneg zero_le_three _)]
    exact mul_le_mul' le_rfl (hsw i y hy)
  have h2 : essSup (fun y ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm
      (fderiv ℝ (fderiv ℝ (fun z ↦ ∑ i ∈ Finset.Ioc n 0, ω i z)) y))) (volume.restrict U) ≤
      ∑ i ∈ Finset.Ioc n 0, ENNReal.ofReal ((3 : ℝ) ^ (-(2 * i))) * W i := by
    refine essSup_le_of_ae_le _ ((ae_restrict_iff' hU).2 (Filter.Eventually.of_forall fun y hy ↦ ?_))
    beta_reduce
    have hF := ivcoarse_fderiv_fderiv_shellSum (Finset.Ioc n 0) ω y
    have hle : Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm
        (fderiv ℝ (fderiv ℝ (fun z ↦ ∑ i ∈ Finset.Ioc n 0, ω i z)) y) ≤
        ∑ i ∈ Finset.Ioc n 0, (3 : ℝ) ^ (-(2 * i)) * Root.shellWeight i (ω i) y :=
      (ivcoarse_frozen_msdn_le _).trans ((congrArg ShellField.matrixSecondDerivativeNorm hF).le.trans
        ((ivcoarse_msdn_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ivcoarse_msdn_le_weight i (ω i) y)))
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (zpow_nonneg zero_le_three _)
      (ivcoarse_weight_nonneg i (ω i) y)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [ENNReal.ofReal_mul (zpow_nonneg zero_le_three _)]
    exact mul_le_mul' le_rfl (hsw i y hy)
  unfold skewSize
  gcongr
  calc _ ≤ ENNReal.ofReal ((3 : ℝ) ^ n) * ∑ i ∈ Finset.Ioc n 0, ENNReal.ofReal ((3 : ℝ) ^ (-i)) * W i +
        ENNReal.ofReal ((3 : ℝ) ^ (2 * n)) * ∑ i ∈ Finset.Ioc n 0, ENNReal.ofReal ((3 : ℝ) ^ (-(2 * i))) * W i := by
        gcongr
    _ = ∑ i ∈ Finset.Ioc n 0, (ENNReal.ofReal ((3 : ℝ) ^ (n - i)) + ENNReal.ofReal ((3 : ℝ) ^ (2 * (n - i)))) * W i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, ← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (zpow_nonneg zero_le_three _),
          ← ENNReal.ofReal_mul (zpow_nonneg zero_le_three _), ← zpow_add₀ (by norm_num),
          ← zpow_add₀ (by norm_num)]
        ring_nf
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hni : (3 : ℝ) ^ (2 * (n - i)) ≤ (3 : ℝ) ^ (n - i) := by
          refine zpow_le_zpow_right₀ (by norm_num) ?_
          have := hn i hi
          omega
        rw [← ENNReal.ofReal_add (zpow_nonneg zero_le_three _) (zpow_nonneg zero_le_three _)]
        gcongr
        linarith


theorem ivcoarse_skewSize_zero (σ : ℝ) (l : ℤ) (U : Set (Vec d)) :
    skewSize σ l U (fun _ ↦ (0 : Mat d)) = 0 := by
  have h1 : (fun y : Vec d ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixDerivativeNorm
      (fderiv ℝ (fun _ : Vec d ↦ (0 : Mat d)) y))) = fun _ ↦ 0 := by
    funext y
    rw [fderiv_fun_const]
    exact ENNReal.ofReal_of_nonpos ((ivcoarse_frozen_mdn_le _).trans (ivcoarse_mdn_zero.le))
  have h2 : (fun y : Vec d ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm
      (fderiv ℝ (fderiv ℝ (fun _ : Vec d ↦ (0 : Mat d))) y))) = fun _ ↦ 0 := by
    funext y
    have e : fderiv ℝ (fun _ : Vec d ↦ (0 : Mat d)) = fun _ ↦ (0 : Vec d →L[ℝ] Mat d) :=
      fderiv_fun_const _
    rw [e, fderiv_fun_const]
    exact ENNReal.ofReal_of_nonpos ((ivcoarse_frozen_msdn_le _).trans (ivcoarse_msdn_zero.le))
  unfold skewSize
  have e0 : essSup (fun _ : Vec d ↦ (0 : ℝ≥0∞)) (volume.restrict U) = 0 :=
    le_antisymm (essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun _ ↦ le_rfl)) bot_le
  rw [h1, h2, e0]
  simp

/-- Off the exceptional set the difference of cutoffs is the finite shell sum; on it, it vanishes. -/
theorem ivcoarse_diff_cases (ν : ℝ) (n : ℤ) (hn : n ≤ 0) (ω : ℤ → ShellField d) :
    (Cutoff.LowerTailGood ω ∧ ∀ y, coeffField ν 0 ω y - coeffField ν n ω y =
        ∑ i ∈ Finset.Ioc n 0, ω i y) ∨
      (¬ Cutoff.LowerTailGood ω ∧ ∀ y, coeffField ν 0 ω y - coeffField ν n ω y = 0) := by
  classical
  by_cases h : Cutoff.LowerTailGood ω
  · refine Or.inl ⟨h, fun y ↦ ?_⟩
    have h1 := congrArg (fun f : RegCoeffField d ↦ f y)
      (Cutoff.cutoff_add_finiteShellIncrement ⟨ω, h⟩ hn)
    ext i j
    have h2 : Cutoff.cutoff n ⟨ω, h⟩ y i j + Cutoff.finiteShellIncrement ω n 0 y i j =
        Cutoff.cutoff 0 ⟨ω, h⟩ y i j := congrFun (congrFun h1 i) j
    rw [Cutoff.finiteShellIncrement_apply_entry] at h2
    simp only [coeffField, dite_eq_left h, Cutoff.coefficientCutoff_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.sum_apply]
    linarith only [h2]
  · exact Or.inr ⟨h, fun y ↦ by simp only [coeffField, dite_eq_right h, sub_self]⟩


/-- The unnormalised shell supremum in terms of `Root.shellSize`. -/
private theorem ivcoarse_shellSize_scale (γ : ℝ) (i : ℤ) (U : Set (Vec d)) (j : ShellField d) :
    ENNReal.ofReal ((3 : ℝ) ^ (γ * (i : ℝ))) * Root.shellSize γ i U j =
      ⨆ y ∈ U, ENNReal.ofReal (Root.shellWeight i j y) := by
  unfold Root.shellSize
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
    add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- Pointwise bound of the skew size of a finite shell sum by the rescaled shell sizes. -/
theorem ivcoarse_skewSize_le_shells (γ σ : ℝ) (hσ : 0 < σ) (n : ℤ) (U : Set (Vec d))
    (hU : MeasurableSet U) (ω : ℤ → ShellField d) (hn : ∀ i ∈ Finset.Ioc n 0, n < i) :
    skewSize σ n U (fun y ↦ ∑ i ∈ Finset.Ioc n 0, ω i y) ≤
      ∑ i ∈ Finset.Ioc n 0, ENNReal.ofReal (σ⁻¹ * (2 * (3 : ℝ) ^ (n - i) *
        (3 : ℝ) ^ (γ * (i : ℝ)))) * Root.shellSize γ i U (ω i) := by
  refine (ivcoarse_skewSize_shellSum_le σ n U hU ω hn).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ivcoarse_shellSize_scale γ i U (ω i)]
  have h3 : (0 : ℝ) ≤ 2 * (3 : ℝ) ^ (n - i) := by positivity
  conv_rhs => rw [ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), ENNReal.ofReal_mul h3]
  rw [mul_assoc, mul_assoc]

end IntermittentField
