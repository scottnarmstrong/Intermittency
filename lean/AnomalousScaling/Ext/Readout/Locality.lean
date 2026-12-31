module

public import AnomalousScaling.Prelim.Defs.Paths
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Model.Core.Model
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.Weighted.Defs.Bad

/-! # Local cutoff readouts on rotated windows

The completed local shell σ-algebra from AZ Lemma 5.1(c) also carries the
centered errors of the count in §5.5.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Readout

variable {d : ℕ} [NeZero d]

/-- At fixed viscosity, the response on a cube only uses shells through its cutoff on its closure. -/
theorem measurable_cutoff_responseJ (M : ABKModel d) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (l : ℤ)
    {m L : ℤ} (hm : m ≤ L) {U : Set (Vec d)} (hU : closure (rotCube R x l) ⊆ U)
    (p q : Vec d) :
    Measurable[sigmaLE M L U] fun ω ↦ ResponseJ (rotCube R x l) p q (coeffField M.nu m ω).toFun := by
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L U
  exact measurable_responseJ_of M.nu_pos (isOpenBoundedConvexDomain_rotCube hR x l)
    (rotCube_isDomain hR x l).2.2 (fun ω i j ↦ (continuous_coeffField M.nu m ω).matrix_elem i j)
    (coeffField_add_swap M.nu m) (fun y hy i j ↦ Root.measurable_coeffField_sigmaLE M M.nu hm (hU hy) i j)
    p q

/-- Local shell measurability for the centered error, including when the centering
cube and the testing cube differ. -/
theorem measurable_cutoff_centered_error (M : ABKModel d) {R S : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hS : S ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x y : Vec d) (l j : ℤ) {m k L : ℤ} (hm : m ≤ L) (hk : k ≤ L)
    {U : Set (Vec d)} (hU : closure (rotCube R x l) ⊆ U)
    (hV : closure (rotCube S y j) ⊆ U) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    Measurable[sigmaLE M L U] fun ω ↦ homogErrorS s R x l (fun z ↦ coeffField M.nu m ω z -
      volumeAverageMat (rotCube S y j) (fun w ↦ coeffField M.nu m ω w - coeffField M.nu k ω w)) σ := by
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L U
  exact Weighted.measurable_homogErrorS_centered M.nu_pos hR x l m k hS y j hs hσ
    (fun z hz i j ↦ Root.measurable_coeffField_sigmaLE M M.nu hm (hU hz) i j)
    (fun z hz i j ↦ Root.measurable_coeffField_sigmaLE M M.nu hm (hV hz) i j)
    (fun z hz i j ↦ Root.measurable_coeffField_sigmaLE M M.nu hk (hV hz) i j)

/-- Local shell measurability for the entire excess count on a window containing
the closures of its testing cubes. The spatial set of starting points is arbitrary. -/
theorem measurable_badScaleCount_sigmaLE (M : ABKModel d) (σbar : ℤ → ℝ)
    (hσ : ∀ l, 0 < σbar l) (T : Finset ℤ) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {l₁ m L : ℤ} (hl : l₁ ≤ L) (hm : m ≤ L) (Z U : Set (Vec d)) (ϑ : ℝ) (ε : ℤ → ℝ)
    (hU : ∀ x ∈ Z, ∀ l ≤ l₁, closure (rotCube R (pathCentre T l x) l) ⊆ U) :
    Measurable[sigmaLE M L U] fun ω ↦ badScaleCount M.nu σbar T R ω l₁ m Z ϑ ε := by
  classical
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L U
  refine Measurable.iSup fun l₀ ↦ Measurable.iSup fun _ ↦ Measurable.iSup fun z ↦
    Measurable.iSup fun hz ↦ ENNReal.measurable_ofReal.comp (Measurable.sub_const ?_ _)
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine Finset.measurable_fun_sum _ fun l hlmem ↦
    Measurable.ite (measurableSet_lt measurable_const ?_) measurable_const measurable_const
  have hll := (Finset.mem_Icc.1 hlmem).2
  exact measurable_cutoff_centered_error M hR hR _ _ l l hm (hll.trans hl)
    (hU _ hz l hll) (hU _ hz l hll) (by norm_num) (hσ l)

end AnomalousScaling.Readout
