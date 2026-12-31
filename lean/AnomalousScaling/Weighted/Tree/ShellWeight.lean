module

public import AnomalousScaling.Weighted.Weights.Bounds
public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Weighted.Defs.Window
public import AnomalousScaling.Frozen.Defs.IsShellModel
import AnomalousScaling.Weighted.Shells.Measurability
import AnomalousScaling.Weighted.Shells.Tails
import AnomalousScaling.Weighted.Shells.Transfer
import Mathlib.Tactic.FunProp

/-!
# Conditional shell weight on a tree edge

The weight in `sections/08-weighted.tex:586–588` uses the independent
fresh band on the edge and the parent shell sum.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- The window weight is measurable for the window's outside σ-algebra. -/
theorem measurable_tree_phiWeight {d : ℕ} (M : ABKModel d) (w : Window d)
    (γ csg θ CΦ p : ℝ) (top : ℤ) :
    Measurable[outsideSigma M w] fun ω ↦
      ENNReal.ofReal (phiWeight csg θ CΦ p (windowShellSum γ top w ω)) := by
  have H : Measurable (phiWeight csg θ CΦ p) := by
    unfold phiWeight psiWeight
    exact (by fun_prop : Measurable fun x : ℝ ↦
      Real.exp (csg / 128 * max (x ^ 2 - θ ^ 2) 0)).add
        (Measurable.ite (measurableSet_lt measurable_const measurable_id)
          measurable_const measurable_const)
  exact (ENNReal.measurable_ofReal.comp H).comp
    (measurable_windowShellSum_outsideSigma M γ top w)

/-- The conditional eighth-moment bound specialized to a tree edge. -/
theorem tree_edge_phiWeight_le {d : ℕ} (M : ABKModel d) (hM : PointRangeDependence M)
    {n top : ℤ} {h r : ℕ} {V w : Window d} {cV : ℤ}
    (hcV : V.scale ≤ cV) (hw : IsTreeWindow n h r V w)
    (htop : w.scale ≤ top) (hh : rhoC d + 3 ≤ (3 : ℝ) ^ h)
    {z : Fin d → ℤ} (hz : z ∈ cellIndex d 0 h)
    {csg csg₀ θ₀ θ CΦ p : ℝ} (hcsg : 0 ≤ csg) (hcsg₀ : csg ≤ csg₀)
    (hθ : 0 < θ) (hC : 1 ≤ CΦ) (hp : 0 ≤ p)
    (hq : shellRatio M.gamma h ≤ 1 / 4) (hθ₀ : θ₀ = θ / (2 * shellRatio M.gamma h))
    (hRare : CΦ ^ p * 2 * Real.exp (-(csg * θ ^ 2 / 32)) ≤ 1)
    (hmoment : ∀ (v : Window d) (k : ℤ),
      (∫⁻ ω, ENNReal.ofReal (Real.exp (csg₀ * windowShellSum M.gamma k v ω ^ 2))
          ∂M.P.toMeasure) ≤ 2) :
    let v := childWindow h w z
    let Φ := fun η ↦ ENNReal.ofReal (phiWeight csg θ CΦ p (windowShellSum M.gamma top v η))
    ∀ᵐ ω ∂completedLaw M,
      (condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ Φ η ^ (8 : ℝ)) ω) ^
        (1 / 8 : ℝ) ≤
          ENNReal.ofReal (phiBarWeight csg θ₀ θ CΦ p (windowShellSum M.gamma top w ω)) := by
  intro v Φ
  let Z := fun ω ↦ windowShellSum M.gamma (v.scale + h) v ω
  obtain ⟨_, hind⟩ := childBand_measurable_indep M hM hcV hw hh hz
  have hmZ : Measurable Z := measurable_windowShellSum M.gamma fun k _ ↦
    (measurable_windowShellSize M.gamma k v).comp (measurable_pi_apply k)
  have hind' : @Indep _ (MeasurableSpace.comap Z inferInstance) (outsideSigma M w)
      (completedSigma M) (completedLaw M) :=
    (Indep_iff _ _ _).2 ((Indep_iff _ _ _).1 hind)
  have hmExp : Measurable fun ω ↦ ENNReal.ofReal (Real.exp (csg * Z ω ^ 2)) := by fun_prop
  have htrim : (completedLaw M).trim (pi_le_completedSigma M) = M.P.toMeasure :=
    Measure.ext fun s hs ↦ by
      rw [trim_measurableSet_eq _ hs]
      rfl
  have hm : (∫⁻ ω, ENNReal.ofReal (Real.exp (csg * Z ω ^ 2)) ∂completedLaw M) ≤ 2 := by
    rw [← lintegral_trim (pi_le_completedSigma M) hmExp, htrim]
    exact (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hcsg₀ (sq_nonneg (Z ω))))).trans (hmoment v _)
  have H := condLExp_phiWeight_le_phiBarWeight (mΩ := completedSigma M) (μ := completedLaw M)
    (outsideSigma_le_completedSigma M w)
    hcsg hθ hC hp (Real.rpow_pos_of_pos (by norm_num) _) hq hθ₀ hRare
    (measurable_windowShellSum_outsideSigma M M.gamma top w)
    (hmZ.mono (pi_le_completedSigma M) le_rfl) hind'
    (Y := fun ω ↦ windowShellSum M.gamma top v ω)
    (ae_of_all _ fun ω ↦ ⟨windowShellSum_nonneg _ _ _ _, windowShellSum_nonneg _ _ _ _,
      windowShellSum_nonneg _ _ _ _⟩)
    (ae_of_all _ (windowShellSum_child_le M.gamma htop hh hz)) hm
  have he : (fun η ↦ Φ η ^ (8 : ℝ)) = fun η ↦
      ENNReal.ofReal (phiWeight csg θ CΦ p (windowShellSum M.gamma top v η) ^ (8 : ℕ)) := by
    funext η
    have hpos : 0 ≤ phiWeight csg θ CΦ p (windowShellSum M.gamma top v η) := by
      unfold phiWeight psiWeight
      split_ifs <;> positivity
    rw [ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow hpos]
  rw [he]
  exact H

end AnomalousScaling.Weighted
