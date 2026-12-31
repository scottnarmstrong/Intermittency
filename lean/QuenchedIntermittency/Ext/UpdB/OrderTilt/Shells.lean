module

public import QuenchedIntermittency.Ext.UpdB.OrderTilt.Truncation
import AnomalousScaling.Prelim.Shell.ScaleLaw
import QuenchedIntermittency.Ext.UpdB.OrderTilt.LogMGF
import QuenchedIntermittency.Ext.UpdB.OrderTilt.ProductTilt

/-! # The product tilt of the shells

Section 11, Step 6b (`12-order.tex:269–280`). The strain `X_k` of the shell `k` at `x₀` is the
truncated strain of the normalized shell `y ↦ 3^{-γk} j_k(x₀ + 3^k y)`, whose law is that of the
shell zero. Under the tilt by `∑_{k ∈ I} K X_k` the shells are independent, those outside `I` keep
their laws, and for `k ∈ I` the normalized shell has the tilted law of Step 1; in particular its
mean is the tilted field, moved to the scale `3^k` and to the point `x₀`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.SubGaussian
open scoped ENNReal Real

namespace QuenchedIntermittency.OrderTilt

variable {d : ℕ}

/-- The normalized shell `y ↦ 3^{-γk} j(x₀ + 3^k y)`. -/
@[expose] noncomputable def normalizedShell (γ : ℝ) (k : ℤ) (x₀ : Vec d) (j : ShellField d) :
    ShellField d :=
  ShellField.translate (((3 : ℝ) ^ k)⁻¹ • x₀)
    (ShellField.rescale ((3 : ℝ) ^ (γ * (k : ℝ)))⁻¹ ((3 : ℝ) ^ k) j)

theorem normalizedShell_apply (γ : ℝ) (k : ℤ) (x₀ : Vec d) (j : ShellField d) (y : Vec d) :
    normalizedShell γ k x₀ j y = ((3 : ℝ) ^ (γ * (k : ℝ)))⁻¹ • j (x₀ + (3 : ℝ) ^ k • y) := by
  have h : (3 : ℝ) ^ k ≠ 0 := by positivity
  change ((3 : ℝ) ^ (γ * (k : ℝ)))⁻¹ • j ((3 : ℝ) ^ k • (y + ((3 : ℝ) ^ k)⁻¹ • x₀)) = _
  rw [smul_add, smul_inv_smul₀ h, add_comm]

/-- The values of the shell, recovered from the normalized shell. -/
theorem eq_smul_normalizedShell (γ : ℝ) (k : ℤ) (x₀ : Vec d) (j : ShellField d) (x : Vec d) :
    j x = (3 : ℝ) ^ (γ * (k : ℝ)) • normalizedShell γ k x₀ j (((3 : ℝ) ^ k)⁻¹ • (x - x₀)) := by
  have h : (3 : ℝ) ^ k ≠ 0 := by positivity
  have h' : (3 : ℝ) ^ (γ * (k : ℝ)) ≠ 0 := by positivity
  rw [normalizedShell_apply, smul_inv_smul₀ h', smul_inv_smul₀ h, add_sub_cancel]

theorem measurable_normalizedShell (γ : ℝ) (k : ℤ) (x₀ : Vec d) :
    Measurable (normalizedShell γ k x₀) :=
  (ShellField.measurable_translate _).comp (ShellField.continuous_rescale _ _).measurable

/-- The normalized shell has the law of the shell zero. -/
theorem map_normalizedShell (M : ABKModel d) (k : ℤ) (x₀ : Vec d) :
    (M.P.toMeasure.map fun ω ↦ ω k).map (normalizedShell M.gamma k x₀) =
      (ShellField.zeroShellLaw M.P).toMeasure := by
  have hk : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have hR := (ShellField.continuous_rescale (d := d) ((3 : ℝ) ^ (M.gamma * (k : ℝ)))⁻¹
    ((3 : ℝ) ^ k)).measurable
  have h := AnomalousScaling.Prelim.Shell.map_normalizedShell_eq_zero M k
  rw [Measure.map_map (measurable_normalizedShell _ _ _) hk]
  refine Eq.trans ?_ (M.J1.stationary (((3 : ℝ) ^ k)⁻¹ • x₀))
  change _ = (M.P.toMeasure.map fun ω ↦ ω 0).map _
  rw [← h]
  exact (Measure.map_map (ShellField.measurable_translate _) (hR.comp hk)).symm

variable [NeZero d]

/-- The strain `X_k` of the shell `k` at `x₀`, defined as the truncated strain of the normalized
shell. By the scaling of the one-shell matrices, which is not used here, this is
`c*^{-1/2} 3^{-γk} e₁·𝚿_{k,B_k}(x₀)e₁`, where `B_k` is the Euclidean ball of radius `3^{k+r}` about
`x₀`. -/
@[expose] noncomputable def shellStrain (cstar γ : ℝ) (r : ℕ) (x₀ : Vec d) (k : ℤ)
    (j : ShellField d) : ℝ :=
  truncatedStrain cstar r (normalizedShell γ k x₀ j)

theorem measurable_shellStrain (cstar γ : ℝ) (r : ℕ) (x₀ : Vec d) (k : ℤ) :
    Measurable (shellStrain cstar γ r x₀ k) :=
  (measurable_truncatedStrain cstar r).comp (measurable_normalizedShell γ k x₀)

/-- The strain of the shell `k` is sub-Gaussian and symmetric, and its logarithmic moment generating
function is that of the truncated strain of the shell zero. -/
theorem exists_shellStrain_law (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ b : ℝ, 0 < b ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar →
      ∀ (r : ℕ) (x₀ : Vec d) (k : ℤ),
      let X := shellStrain cstar M.gamma r x₀ k
      let P := M.P.toMeasure.map fun ω ↦ ω k
      psi2Norm X P ≤ ENNReal.ofReal b ∧ IdentDistrib X (fun j ↦ -X j) P P ∧
        ∀ K, cgf X P K = cgf (truncatedStrain cstar r) (ShellField.zeroShellLaw M.P).toMeasure K := by
  obtain ⟨b, hb, h⟩ := exists_psi2Norm_truncatedStrain_le d cstar hcstar
  refine ⟨b, hb, fun M γ hM r x₀ k ↦ ?_⟩
  intro X P
  have hN := measurable_normalizedShell (d := d) M.gamma k x₀
  have hY := measurable_truncatedStrain (d := d) cstar r
  have hlaw : P.map (normalizedShell M.gamma k x₀) = (ShellField.zeroShellLaw M.P).toMeasure :=
    map_normalizedShell M k x₀
  refine ⟨?_, ⟨(hY.comp hN).aemeasurable, (hY.comp hN).neg.aemeasurable, ?_⟩, fun K ↦ ?_⟩
  · have := ((h M γ hM).2 r).1
    rwa [← hlaw, psi2Norm_map hN hY] at this
  · have hneg : Measurable fun j : ShellField d ↦ -truncatedStrain cstar r j := hY.neg
    have := (identDistrib_truncatedStrain_neg M cstar r).map_eq
    rwa [← hlaw, Measure.map_map hY hN, Measure.map_map hneg hN] at this
  · rw [cgf, cgf, mgf, mgf, ← hlaw, integral_map hN.aemeasurable
      (hY.const_mul K).exp.aestronglyMeasurable]
    rfl

/-- The tilted law `P_K` of the shells, `dP_K/dP = exp ∑_{k ∈ I} (K X_k - Λ_r(K))`. -/
@[expose] noncomputable def shellTilt (M : ABKModel d) (cstar : ℝ) (r : ℕ) (x₀ : Vec d) (I : Finset ℤ)
    (K : ℝ) : Measure (ℤ → ShellField d) :=
  M.P.toMeasure.tilted fun ω ↦ ∑ k ∈ I, K * shellStrain cstar M.gamma r x₀ k (ω k)

private theorem integrable_exp_shellStrain (cstar : ℝ) (hcstar : 0 < cstar) (M : ABKModel d) {γ : ℝ}
    (hM : IsShellModel M γ cstar) (r : ℕ) (x₀ : Vec d) (K : ℝ) (k : ℤ) :
    Integrable (fun ω : ℤ → ShellField d ↦ Real.exp (K * shellStrain cstar M.gamma r x₀ k (ω k)))
      M.P.toMeasure := by
  obtain ⟨b, hb, h⟩ := exists_shellStrain_law d cstar hcstar
  have hX := measurable_shellStrain (d := d) cstar M.gamma r x₀ k
  have := integrable_exp_mul_of_psi2Norm hX.aemeasurable hb.le (h M γ hM r x₀ k).1 K
  exact this.comp_measurable (measurable_pi_apply k)

/-- The density of the tilted law of the shells. -/
theorem shellTilt_eq_withDensity (cstar : ℝ) (hcstar : 0 < cstar) (M : ABKModel d) {γ : ℝ}
    (hM : IsShellModel M γ cstar) (r : ℕ) (x₀ : Vec d) (I : Finset ℤ) (K : ℝ) :
    shellTilt M cstar r x₀ I K = M.P.toMeasure.withDensity fun ω ↦ ENNReal.ofReal
      (Real.exp (∑ k ∈ I, (K * shellStrain cstar M.gamma r x₀ k (ω k) -
        cgf (truncatedStrain cstar r) (ShellField.zeroShellLaw M.P).toMeasure K))) := by
  obtain ⟨b, hb, h⟩ := exists_shellStrain_law d cstar hcstar
  have hX (k : ℤ) := (measurable_shellStrain (d := d) cstar M.gamma r x₀ k).const_mul K
  refine (tilted_sum_eq_withDensity (X := fun (k : ℤ) (ω : ℤ → ShellField d) ↦ ω k)
    (φ := fun k j ↦ K * shellStrain cstar M.gamma r x₀ k j) (fun k ↦ measurable_pi_apply k)
    M.shellPrefix.independent hX
    fun k _ ↦ integrable_exp_shellStrain cstar hcstar M hM r x₀ K k).trans ?_
  congr 1
  funext ω
  refine congrArg (fun t ↦ ENNReal.ofReal (Real.exp t)) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← (h M γ hM r x₀ k).2.2 K, cgf, mgf,
    integral_map (measurable_pi_apply k).aemeasurable (hX k).exp.aestronglyMeasurable]

/-- **The tilted law of the shells.** It is a probability measure under which the shells are
independent; the shells outside `I` keep their laws, and for `k ∈ I` the law of the shell is tilted
by its own strain. -/
theorem shellTilt_spec (cstar : ℝ) (hcstar : 0 < cstar) (M : ABKModel d) {γ : ℝ}
    (hM : IsShellModel M γ cstar) (r : ℕ) (x₀ : Vec d) (I : Finset ℤ) (K : ℝ) :
    let Q := shellTilt M cstar r x₀ I K
    IsProbabilityMeasure Q ∧ iIndepFun (fun (k : ℤ) (ω : ℤ → ShellField d) ↦ ω k) Q ∧
      (∀ k ∈ I, Q.map (fun ω ↦ ω k) = (M.P.toMeasure.map fun ω ↦ ω k).tilted
        fun j ↦ K * shellStrain cstar M.gamma r x₀ k j) ∧
      ∀ k ∉ I, Q.map (fun ω ↦ ω k) = M.P.toMeasure.map fun ω ↦ ω k :=
  productTilt (X := fun (k : ℤ) (ω : ℤ → ShellField d) ↦ ω k)
    (φ := fun k j ↦ K * shellStrain cstar M.gamma r x₀ k j) (fun k ↦ measurable_pi_apply k)
    M.shellPrefix.independent
    (fun k ↦ (measurable_shellStrain (d := d) cstar M.gamma r x₀ k).const_mul K)
    fun k _ ↦ integrable_exp_shellStrain cstar hcstar M hM r x₀ K k

/-- For `k ∈ I` the normalized shell has the tilted law of Step 1. -/
theorem map_normalizedShell_shellTilt (cstar : ℝ) (hcstar : 0 < cstar) (M : ABKModel d) {γ : ℝ}
    (hM : IsShellModel M γ cstar) (r : ℕ) (x₀ : Vec d) (I : Finset ℤ) (K : ℝ) {k : ℤ} (hk : k ∈ I) :
    (shellTilt M cstar r x₀ I K).map (fun ω ↦ normalizedShell M.gamma k x₀ (ω k)) =
      (ShellField.zeroShellLaw M.P).toMeasure.tilted fun j ↦ K * truncatedStrain cstar r j := by
  have hN := measurable_normalizedShell (d := d) M.gamma k x₀
  have hp : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have hY := (measurable_truncatedStrain (d := d) cstar r).const_mul K
  refine (Measure.map_map hN hp).symm.trans ?_
  rw [(shellTilt_spec cstar hcstar M hM r x₀ I K).2.2.1 k hk, ← map_normalizedShell M k x₀]
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hN hA, tilted_apply' _ _ (hN hA), tilted_apply' _ _ hA,
    integral_map hN.aemeasurable hY.exp.aestronglyMeasurable,
    setLIntegral_map hA (hY.exp.div_const _).ennreal_ofReal hN]
  rfl

/-- The mean of the shell `k ∈ I` under the tilted law is `F_k(x) = 3^{γk} f(3^{-k}(x - x₀))`, where
`f` is the mean of the tilted shell zero. -/
theorem integral_shellTilt_eq (cstar : ℝ) (hcstar : 0 < cstar) (M : ABKModel d) {γ : ℝ}
    (hM : IsShellModel M γ cstar) (r : ℕ) (x₀ : Vec d) (I : Finset ℤ) (K : ℝ) {k : ℤ} (hk : k ∈ I)
    {f : ShellField d}
    (hf : ∀ x i m, Integrable (fun j : ShellField d ↦ j x i m)
        ((ShellField.zeroShellLaw M.P).toMeasure.tilted fun j ↦ K * truncatedStrain cstar r j) ∧
      f x i m = ∫ j, j x i m
        ∂(ShellField.zeroShellLaw M.P).toMeasure.tilted fun j ↦ K * truncatedStrain cstar r j)
    (x : Vec d) (i m : Fin d) :
    Integrable (fun ω : ℤ → ShellField d ↦ ω k x i m) (shellTilt M cstar r x₀ I K) ∧
      ∫ ω, ω k x i m ∂shellTilt M cstar r x₀ I K =
        (3 : ℝ) ^ (M.gamma * (k : ℝ)) * f (((3 : ℝ) ^ k)⁻¹ • (x - x₀)) i m := by
  have hN : Measurable fun ω : ℤ → ShellField d ↦ normalizedShell M.gamma k x₀ (ω k) :=
    (measurable_normalizedShell (d := d) M.gamma k x₀).comp (measurable_pi_apply k)
  have he := ShellField.measurable_eval_entry (d := d) (((3 : ℝ) ^ k)⁻¹ • (x - x₀)) i m
  have hval (ω : ℤ → ShellField d) : ω k x i m = (3 : ℝ) ^ (M.gamma * (k : ℝ)) *
      normalizedShell M.gamma k x₀ (ω k) (((3 : ℝ) ^ k)⁻¹ • (x - x₀)) i m :=
    congrFun (congrFun (eq_smul_normalizedShell M.gamma k x₀ (ω k) x) i) m
  obtain ⟨h₁, h₂⟩ := hf (((3 : ℝ) ^ k)⁻¹ • (x - x₀)) i m
  rw [← map_normalizedShell_shellTilt cstar hcstar M hM r x₀ I K hk] at h₁ h₂
  simp only [hval]
  refine ⟨(h₁.comp_measurable hN).const_mul _, ?_⟩
  rw [integral_const_mul, h₂, integral_map hN.aemeasurable he.aestronglyMeasurable]

end QuenchedIntermittency.OrderTilt
