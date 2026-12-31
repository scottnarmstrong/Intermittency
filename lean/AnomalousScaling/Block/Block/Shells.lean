module

public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Model.Core.Model
public import AnomalousScaling.Prelim.Shared.ShellSigma
import AnomalousScaling.Prelim.Pullback.Independence
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Measurability.Cutoff

/-!
# Blocks of shells

The `σ`-algebra facts of AZ Proposition 3.13(a) (`sections/10-block.tex:19-23`): disjoint
blocks of shells are independent, also after completion, and the field `a_l` on `closure U` is
`𝓕_{≤l}(U)`-measurable because the shells are continuous.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Topology Matrix.Norms.Elementwise

namespace AnomalousScaling.Block

variable {d : ℕ}

/-- The completed `σ`-algebra of the shells with scales in `S`. -/
@[expose, instance_reducible]
noncomputable def blkShellSigma (M : ABKModel d) (S : Set ℤ) :
    MeasurableSpace (ℤ → ShellField d) :=
  completion M.P.toMeasure (shellsSigma d S)

theorem blk_indep_shellSigma (M : ABKModel d) {S T : Set ℤ} (h : Disjoint S T) :
    Indep (blkShellSigma M S) (blkShellSigma M T) M.P.toMeasure :=
  indep_completion (indep_shellsSigma M h)

theorem blk_shellSigma_mono (M : ABKModel d) {S T : Set ℤ} (h : S ⊆ T) :
    blkShellSigma M S ≤ blkShellSigma M T :=
  sup_le_sup_right (biSup_mono fun _ hk ↦ h hk) _

theorem blk_measurable_shell (M : ABKModel d) {S : Set ℤ} {k : ℤ} (hk : k ∈ S) :
    Measurable[blkShellSigma M S] fun ω : ℤ → ShellField d ↦ ω k :=
  Measurable.of_comap_le (le_trans (comap_le_shellsSigma hk) le_sup_left)

theorem blk_sigmaLE_le_shellSigma (M : ABKModel d) (l : ℤ) (U : Set (Vec d)) :
    sigmaLE M l U ≤ blkShellSigma M (Set.Iic l) := by
  refine sup_le_sup_right (iSup₂_le fun k hk ↦ iSup₂_le fun x _ ↦
    le_iSup₂_of_le k (Set.mem_Iic.2 hk) ?_) _
  rw [show (fun ω : ℤ → ShellField d ↦ ω k x) = (fun j : ShellField d ↦ j x) ∘ (· k) from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (ShellField.measurable_eval x).comap_le

/-- `a_l(x)`, `x ∈ closure U`, is `𝓕_{≤l}(U)`-measurable. -/
theorem blk_measurable_coeffField_closure (M : ABKModel d) (ν : ℝ) (l : ℤ) {U : Set (Vec d)}
    {x : Vec d} (hx : x ∈ closure U) (i j : Fin d) :
    Measurable[sigmaLE M l U] fun ω : ℤ → ShellField d ↦ coeffField ν l ω x i j := by
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1 hx
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M l U
  refine measurable_of_tendsto_metrizable (f := fun q ω ↦ coeffField ν l ω (u q) i j)
    (fun q ↦ measurable_coeffField_entry_sigmaLE M ν l (hu q) i j)
    (tendsto_pi_nhds.2 fun ω ↦ ?_)
  exact (((continuous_coeffField ν l ω).matrix_elem i j).tendsto x).comp hux

end AnomalousScaling.Block
