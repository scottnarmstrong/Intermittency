module

public import AnomalousScaling.Weighted.Defs.ShellSums
public import IntermittentField.Exponents.Projections.Tail

/-! # The shell sum of a window split at a scale (Section 14.2, Steps 2c and 2e)

Source: `sections/14b-one.tex:304, 315`. The discounted sum `ψ_w` of the shell sizes of a window `w`
of scale `s ≤ l` is the sum over the scales `s < k ≤ l`, plus the sum `farShellSum` over the scales
`l < k ≤ 0`, which is at most `3^{-(1-γ)(l-s)} H̃` with
`H̃ = ∑_{l<k≤0} 3^{-(1-γ)(k-l)} ζ_k(U)` (`exprojShellPsi`), if the neighbourhood of `w` lies in `U`. -/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open IntermittentField Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace ScalarMultifractal.One.Diff.Moments

variable {d : ℕ}

/-- The shell size increases with the set. -/
theorem exprojShellSize_mono (γ : ℝ) {A B : Set (Vec d)} (hAB : A ⊆ B) (hB : Bornology.IsBounded B)
    (k : ℤ) (ω : ℤ → ShellField d) : exprojShellSize γ A k ω ≤ exprojShellSize γ B k ω := by
  have bound {f : Vec d → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
      sSup (f '' A) ≤ sSup (f '' B) := by
    have hbdd : BddAbove (f '' B) :=
      (hB.isCompact_closure.bddAbove_image hf.continuousOn).mono (Set.image_mono subset_closure)
    exact Real.sSup_le (fun _ hx ↦ le_csSup hbdd (Set.image_mono hAB hx))
      (Real.sSup_nonneg fun _ ⟨x, _, he⟩ ↦ he ▸ hn x)
  unfold exprojShellSize
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.rpow_nonneg three_pos.le _)
  · exact mul_le_mul_of_nonneg_left (bound (ShellField.matrixDerivativeNorm_continuous.comp
      (ShellField.deriv (ω k)).continuous) fun _ ↦ ShellField.matrixDerivativeNorm_nonneg _)
      (zpow_nonneg three_pos.le _)
  · exact mul_le_mul_of_nonneg_left (bound (ShellField.matrixSecondDerivativeNorm_continuous.comp
      (ShellField.secondDeriv (ω k)).continuous)
      fun _ ↦ ShellField.matrixSecondDerivativeNorm_nonneg _) (zpow_nonneg three_pos.le _)

/-- The part of the discounted shell sum of the window `w` over the scales `l < k ≤ 0`. -/
@[expose] noncomputable def farShellSum (γ : ℝ) (l : ℤ) (w : Window d) (ω : ℤ → ShellField d) : ℝ :=
  ∑ k ∈ Finset.Ioc l 0, (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - w.scale))) * windowShellSize γ k w (ω k)

theorem farShellSum_nonneg (γ : ℝ) (l : ℤ) (w : Window d) (ω : ℤ → ShellField d) :
    0 ≤ farShellSum γ l w ω :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg zero_le_three _) (windowShellSize_nonneg _ _ _ _)

/-- `ψ_w` is the sum of its parts below and above the scale `l`. -/
theorem windowShellSum_eq_add (γ : ℝ) {l : ℤ} {w : Window d} (hl : w.scale ≤ l) (hl0 : l ≤ 0)
    (ω : ℤ → ShellField d) :
    windowShellSum γ 0 w ω = windowShellSum γ l w ω + farShellSum γ l w ω := by
  have hdisj : Disjoint (Finset.Ioc w.scale l) (Finset.Ioc l 0) :=
    Finset.disjoint_left.2 fun k hk hk' ↦ by
      simp only [Finset.mem_Ioc] at hk hk'
      omega
  unfold windowShellSum farShellSum
  rw [← Finset.sum_union hdisj, Finset.Ioc_union_Ioc_eq_Ioc hl hl0]

/-- The part above `l` depends on the shells of scale above `l`. -/
theorem measurable_farShellSum (M : ABKModel d) (γ : ℝ) (l : ℤ) (w : Window d) :
    Measurable[sigmaGT M l] fun ω ↦ farShellSum γ l w ω := by
  refine Finset.measurable_fun_sum (m := sigmaGT M l) _ fun k hk ↦ Measurable.const_mul ?_ _
  refine (measurable_windowShellSize γ k w).comp (measurable_iff_comap_le.2 ?_)
  unfold sigmaGT completion
  exact (le_iSup₂ (f := fun k (_ : l < k) ↦
    MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance)
      k (Finset.mem_Ioc.1 hk).1).trans le_sup_left

/-- **The part above `l`** is at most `3^{-(1-γ)(l-s)} H̃`. -/
theorem farShellSum_le (γ : ℝ) (l : ℤ) {w : Window d} {U : Set (Vec d)}
    (hU : w.nbhd (rhoC d + 3) ⊆ U) (hUb : Bornology.IsBounded U) (ω : ℤ → ShellField d) :
    farShellSum γ l w ω ≤
      (3 : ℝ) ^ (-((1 - γ) * ((l : ℝ) - w.scale))) * exprojShellPsi γ U l 0 ω := by
  unfold farShellSum exprojShellPsi
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have e : (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - w.scale))) =
      (3 : ℝ) ^ (-((1 - γ) * ((l : ℝ) - w.scale))) * (3 : ℝ) ^ (-(1 - γ) * ((k - l : ℤ) : ℝ)) := by
    rw [← Real.rpow_add three_pos]
    congr 1
    push_cast
    ring
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg three_pos.le _))
    (Real.rpow_nonneg three_pos.le _)
  exact exprojShellSize_mono γ hU hUb k ω

/-- The shell sum of the cube of a window is at most that of the window. -/
theorem exprojShellPsi_carrier_le (γ : ℝ) (w : Window d) (hc : w.carrier ⊆ w.nbhd (rhoC d + 3))
    (hb : Bornology.IsBounded (w.nbhd (rhoC d + 3))) (top : ℤ) (ω : ℤ → ShellField d) :
    exprojShellPsi γ w.carrier w.scale top ω ≤ windowShellSum γ top w ω := by
  unfold exprojShellPsi windowShellSum
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [show -(1 - γ) * ((k - w.scale : ℤ) : ℝ) = -((1 - γ) * ((k : ℝ) - w.scale)) by push_cast; ring]
  exact mul_le_mul_of_nonneg_left (exprojShellSize_mono γ hc hb k ω) (Real.rpow_nonneg three_pos.le _)

end ScalarMultifractal.One.Diff.Moments
