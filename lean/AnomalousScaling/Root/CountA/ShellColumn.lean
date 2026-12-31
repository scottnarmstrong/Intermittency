module

public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.Root.Defs.Windows
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Weighted.TransferB.Measurability

/-!
# The shell column for hereditary counts

The normalized weighted column `𝔪` in `sections/07-root.tex:365–367` uses
all the shells above the child scale through the parent cutoff, with a
geometric discount above the parent scale.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.Root

/-- The weighted shell column on the parent count's path region. -/
@[expose] noncomputable def countA_shellColumn {d : ℕ} (γ : ℝ) (V₀ : Window d) (l₁ c₀ : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  Real.sqrt γ * ∑ k ∈ Finset.Ioc l₁ c₀,
    (3 : ℝ) ^ (-(1 - γ) * max ((k - V₀.scale : ℤ) : ℝ) 0) *
      (shellSize γ k (V₀.nbhd (rhoC d + 1)) (ω k)).toReal

private theorem countA_measurable_shellSize {d : ℕ} (M : ABKModel d) (V₀ V₁ : Window d)
    {k c₀ : ℤ} (hk : k ∈ Finset.Ioc V₁.scale c₀) :
    Measurable[outsideSigma M V₁ ⊓ localSigma M V₀ c₀] fun ω ↦
      shellSize M.gamma k (V₀.nbhd (rhoC d + 1)) (ω k) := by
  refine @Weighted.measurable_shellSize_of_eval d _ (outsideSigma M V₁ ⊓ localSigma M V₀ c₀)
    M.gamma k _ _ (rootNear_isOpen_nbhd V₀ (rhoC d + 3)) (V₀.nbhd_mono (by linarith))
    (· k) (fun x hx i j ↦ ?_)
  exact Weighted.transferB_measurable_inf
    (Weighted.measurable_shell_outsideSigma M V₁ (Finset.mem_Ioc.1 hk).1 x i j)
    (Weighted.measurable_shell_sigmaLE M (Finset.mem_Ioc.1 hk).2 hx i j)

/-- The shell column is measurable for both σ-algebras of the outside contribution. -/
theorem measurable_countA_shellColumn {d : ℕ} (M : ABKModel d) (V₀ V₁ : Window d) (c₀ : ℤ) :
    Measurable[outsideSigma M V₁ ⊓ localSigma M V₀ c₀]
      (countA_shellColumn M.gamma V₀ V₁.scale c₀) := by
  let : MeasurableSpace (ℤ → ShellField d) := outsideSigma M V₁ ⊓ localSigma M V₀ c₀
  unfold countA_shellColumn
  exact Measurable.const_mul (Finset.measurable_fun_sum _ fun k hk ↦
    (countA_measurable_shellSize M V₀ V₁ hk).ennreal_toReal.const_mul _) _

end AnomalousScaling.Root
