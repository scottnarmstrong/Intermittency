module

public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Exports.ABKTheoremBP3
import AnomalousScaling.Prelim.Shell.Independence
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! # Independence within each spatial colour

For the Chernoff argument at `sections/10-bounded.tex:63`, use AZ's colour separation on enlarged
cubes. Evaluations on the closed testing cube are integral-local in its open enlargement.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.BadEvents Algsuperdiff.Section4
open AnomalousScaling AnomalousScaling.Prelim.Shell

namespace QuenchedIntermittency

variable {d : ℕ}

private theorem sigmaLE_le_lowerShellLocalCompletion (M : ABKModel d) (k : ℤ)
    {U V : Set (Vec d)} (hV : IsOpen V) (hUV : U ⊆ V) :
    sigmaLE M k U ≤ Cutoff.lowerShellLocalCompletion M k V := by
  unfold sigmaLE completion
  apply sup_le
  · apply le_trans _ (Cutoff.lowerShellLocalSigma_le_completion M k V)
    refine iSup₂_le fun l hl ↦ iSup₂_le fun x hx ↦ ?_
    have hball := Metric.isOpen_iff.1 hV x (hUV hx)
    obtain ⟨r, hr, hsub⟩ := hball
    have hc : Metric.closedBall x (r / 2) ⊆ V :=
      (Metric.closedBall_subset_ball (by linarith)).trans hsub
    let r₀ := (k - l).toNat
    have hindex : k - (r₀ : ℤ) = l := by dsimp only [r₀]; omega
    rw [← hindex]
    have hm : Measurable[ShellField.lihLocalSigma V] fun j : ShellField d ↦ j x := by
      let : MeasurableSpace (ShellField d) := ShellField.lihLocalSigma V
      exact Measurable.of_eval fun i ↦ Measurable.of_eval fun b ↦
        measurable_entry_eval_lihLocalSigma (half_pos hr) hc i b
    exact (hm.comp (Cutoff.measurable_lowerShellLocal_coordinate k V r₀)).comap_le
  · apply MeasurableSpace.generateFrom_le
    intro N hN
    exact ⟨∅, @MeasurableSet.empty _ (Cutoff.lowerShellLocalSigma k V), ae_eq_empty.2 hN⟩

private theorem closure_small_cube_subset {x : Vec d} (k : ℤ) :
    closure (cube x k) ⊆ cube x (k + 1) := by
  intro y hy
  rw [mem_cube_iff_norm_sub_lt]
  have hle : ‖y - x‖ ≤ (3 : ℝ) ^ k / 2 := by
    refine le_on_closure (f := fun z ↦ ‖z - x‖) (g := fun _ ↦ (3 : ℝ) ^ k / 2)
      (fun z hz ↦ ?_) (continuous_id.sub continuous_const).norm.continuousOn
      continuousOn_const hy
    exact (mem_cube_iff_norm_sub_lt.1 hz).le
  rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
  have hk : 0 < (3 : ℝ) ^ k := zpow_pos (by norm_num) _
  linarith only [hle, hk]

/-- The colour of a lattice cell, indexed by its coordinate residues. -/
@[expose] def cellColour (z : Fin d → ℤ) : Fin d → Fin (d + 3) :=
  fun i ↦ ⟨(z i % (d + 3 : ℤ)).toNat, by
    have hD : 0 < (d + 3 : ℤ) := by positivity
    have hlt := Int.emod_lt_of_pos (z i) hD
    have h0 := Int.emod_nonneg (z i) (ne_of_gt hD)
    omega⟩

/-- All observables from the closed cells of one colour, reading shells through
the cell scale, are jointly independent. -/
theorem iIndepFun_of_cellColour (M : ABKModel d) (k : ℤ) {ι : Type*} (z : ι → Fin d → ℤ)
    (hz : Function.Injective z) (b : Fin d → Fin (d + 3)) (hb : ∀ i, cellColour (z i) = b)
    {β : Type*} [MeasurableSpace β] (F : ι → (ℤ → ShellField d) → β)
    (hF : ∀ i, Measurable[sigmaLE M k (closure (cube (latticePt k (z i)) k))] (F i)) :
    iIndepFun F M.P.toMeasure := by
  let U (i : ι) := cube (latticePt k (z i)) (k + 1)
  have ho (i : ι) : IsOpen (U i) := (compare_cube_domain _ _).1.isOpen
  have hs : Pairwise fun i j =>
      Probability.SeparatedBy (Real.sqrt d * (3 : ℝ) ^ (min k k)) (U i) (U j) := by
    intro i j hij x y hx hy
    rw [min_self]
    apply shellCube_separated_of_emod_eq k (fun he ↦ hij (hz he)) _ hx hy
    intro a
    have he := congrArg (fun c : Fin d → Fin (d + 3) ↦ (c a).val) ((hb i).trans (hb j).symm)
    change ((z i a) % (d + 3 : ℤ)).toNat = ((z j a) % (d + 3 : ℤ)).toNat at he
    have hD : (d + 3 : ℤ) ≠ 0 := by positivity
    have hi := Int.emod_nonneg (z i a) hD
    have hj := Int.emod_nonneg (z j a) hD
    omega
  have hind := Probability.iIndep_lowerShellLocalCompletion_of_iIndep M (fun _ : ι ↦ k) U
    (Probability.iIndep_lowerShellLocalSigma_of_varyingLevel M (fun _ : ι ↦ k)
      (fun i ↦ (ho i).measurableSet) hs)
  rw [iIndepFun_iff_iIndep]
  exact iIndep_of_iIndep_of_le hind fun i ↦ (hF i).comap_le.trans
    (sigmaLE_le_lowerShellLocalCompletion M k (ho i) (closure_small_cube_subset k))

end QuenchedIntermittency
