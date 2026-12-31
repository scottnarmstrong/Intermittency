module

public import AZCondensed.Slopes.BandRowA2.CenteredPairing
public import AZCondensed.Frozen.Defs.sigmaLE
public import AZCondensed.Frozen.Defs.observationVector
public import AZCondensed.Frozen.Defs.cellIndex
public import AZCondensed.Frozen.Defs.observationTilt
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Model.Obs2.Measurable
import all AZCondensed.Model.Meas.Pullback
import AZCondensed.Model.Law.Completion
import AZCondensed.Prelim.Grid.Partition
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty

/-! Independence of the deleted product and the fine readout from a single shell. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ}

theorem band_row_observation_measurable_sigmaLE
    (M : ABKModel d) (n c : ℤ) (hc : n + 2 ≤ c) (e' : Vec d) (he' : vecNorm e' = 1)
    (obs : Observation d n) (a b : Fin d → ℤ) (hb : b ∈ cellIndex d n (c - 2)) :
    let z := triadicLatticePoint (c - 2) a
    let y := z + triadicLatticePoint n b
    Measurable[sigmaLE M c] (observationVector M n e' obs z c y) := by
  intro z y
  have hy : y ∈ Set.range (triadicLatticePoint n) := by
    rw [← Prelim.range_latticePoint_add_eq (by omega : n ≤ c - 2) a]
    exact ⟨b, rfl⟩
  have H := Model.observationVectors_measurable M n c z y e' hc ⟨a, rfl⟩
    (by obtain ⟨j, hj⟩ := hy; exact ⟨j, hj.symm⟩) (Set.mem_vadd_set.2 ⟨_, hb, rfl⟩)
  have hσ : Model.localShellSigma M c (cube z c) ≤ sigmaLE M c := by
    change ((⨆ k ≤ c, ⨆ x ∈ cube z c, MeasurableSpace.comap
      (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
      MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}) ≤ _
    rw [sigmaLE]
    refine sup_le_sup (iSup₂_le fun k hk ↦ iSup₂_le fun x _ ↦ ?_) le_rfl
    exact ((ShellField.measurable_eval x).comp
      (Cutoff.measurable_shellCoordinate_shellIndexSigma (I := Set.Iic c) hk)).comap_le
  cases obs with
  | none => exact H.1.mono hσ le_rfl
  | some rv =>
    let x : cube (0 : Vec d) 0 := ⟨rv.1.2, rv.2.2.2⟩
    have hpair : @Measurable _ _ (Model.localShellSigma M c (cube z c))
        ((Model.localShellSigma M c (cube z c)).prod inferInstance) (fun ω : ℤ → ShellField d ↦ (ω, x)) := by
      let _ := Model.localShellSigma M c (cube z c)
      exact measurable_id.prodMk measurable_const
    exact ((H.2 he' rv.1.1 rv.2.1 rv.2.2.1).comp hpair).mono hσ le_rfl

private theorem band_row_shell_sigma_mono {I J : Set ℤ} (h : I ⊆ J) :
    Cutoff.shellIndexSigma (d := d) I ≤ Cutoff.shellIndexSigma J := by
  unfold Cutoff.shellIndexSigma Algsuperdiff.Probability.indexSigma
  exact iSup₂_le fun k hk ↦ le_iSup_of_le k (le_iSup_of_le (h hk) le_rfl)

/-- A readout depending on the completed past is independent of every
measurable function of fresh shells. -/
theorem band_row_indep_fresh_past (M : ABKModel d) {c : ℤ} {I : Set ℤ}
    (hI : I ⊆ Set.Ioi c) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {F : (ℤ → ShellField d) → X} {G : (ℤ → ShellField d) → Y}
    (hF : Measurable[Cutoff.shellIndexSigma I] F) (hG : Measurable[sigmaLE M c] G) :
    IndepFun F G M.P.toMeasure := by
  have hi := Cutoff.indep_shellIndexSigma_of_disjoint M
    (show Disjoint I (Set.Iic c) from Set.disjoint_left.2 fun _ hi hc ↦ (Set.mem_Ioi.1 (hI hi)).not_ge (Set.mem_Iic.1 hc))
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left (indep_ambientCompletion hi)
    (hF.comap_le.trans le_sup_left)) hG.comap_le

/-- Deleting an index separates the transformed fine readout from the
centered matrix of that shell. -/
theorem band_row_cancel_single_shell (M : ABKModel d) (p : ℝ) (hp : 2 ≤ p) {c l : ℤ}
    (hcl : c < l) {Q : (ℤ → ShellField d) → Mat d} {v : (ℤ → ShellField d) → Vec d}
    (hQ : Measurable[Cutoff.shellIndexSigma (Set.Ioi c \ {l})] Q)
    (hv : Measurable[sigmaLE M c] v) (hv' : Measurable v)
    (hIQ : Integrable (fun ω ↦ matrixOperatorNorm (Q ω) ^ (p - 1)) M.P.toMeasure)
    (hIv : Integrable (fun ω ↦ vecNorm (v ω) ^ p) M.P.toMeasure)
    (S : ShellField d → Mat d) (hSm : Measurable S)
    (hSI : Integrable (fun ω : ℤ → ShellField d ↦ S (ω l)) M.P.toMeasure)
    (hS : (∫ ω : ℤ → ShellField d, S (ω l) ∂M.P.toMeasure) = 0) :
    let F (ω : ℤ → ShellField d) :=
      let b := matVecMul (Q ω).transpose (v ω)
      vecDot (vecNorm b ^ (p - 2) • b) (matVecMul (S (ω l)).transpose (v ω))
    Integrable F M.P.toMeasure ∧ (∫ ω, F ω ∂M.P.toMeasure) = 0 := by
  apply integral_radial_pairing_eq_zero_of_indepFun p hp
    (hQ.mono (Cutoff.shellIndexSigma_le_borel _) le_rfl) hv' hIQ hIv
    (band_row_indep_fresh_past M Set.sdiff_subset hQ hv) _ hSI hS
  let I : Set ℤ := {l}ᶜ
  have hV : Measurable[Cutoff.shellIndexSigma (d := d) I ⊔
    MeasurableSpace.generateFrom {t | M.P.toMeasure t = 0}] v := hv.mono
    (sup_le_sup (band_row_shell_sigma_mono (fun k hk ↦ fun h ↦ hcl.not_ge
      (by simpa only [Set.mem_singleton_iff.mp h] using Set.mem_Iic.1 hk))) le_rfl) le_rfl
  have hQ' : Measurable[Cutoff.shellIndexSigma (d := d) I ⊔
    MeasurableSpace.generateFrom {t | M.P.toMeasure t = 0}] Q := hQ.mono ((band_row_shell_sigma_mono fun _ hk ↦ hk.2).trans le_sup_left) le_rfl
  have hShell := hSm.comp (Cutoff.measurable_shellCoordinate_shellIndexSigma (Set.mem_singleton l))
  have hi := Cutoff.indep_shellIndexSigma_of_disjoint M
    (show Disjoint I ({l} : Set ℤ) from disjoint_compl_left)
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left (indep_ambientCompletion hi)
    (hQ'.prodMk hV).comap_le) (hShell.comap_le.trans le_sup_left)

/-- Each observation in the finite readout grid has a finite power moment
if the normalized observation weight is integrable. -/
theorem band_row_integrable_readout_power (M : ABKModel d) (n c : ℤ)
    (hc : n + 2 ≤ c) (e' z : Vec d) (obs : Observation d n) (p : ℝ)
    (j : Fin d → ℤ) (hj : j ∈ cellIndex d n (c - 2))
    (hS : 0 < (observationMoment M n e' obs p c 0).toReal)
    (hv : Measurable (observationVector M n e' obs z c (z + triadicLatticePoint n j)))
    (hZ : Integrable (observationTilt M n e' obs p z c) M.P.toMeasure) :
    Integrable (fun ω ↦ vecNorm (observationVector M n e' obs z c
      (z + triadicLatticePoint n j) ω) ^ p) M.P.toMeasure := by
  classical
  let S := (observationMoment M n e' obs p c 0).toReal
  let A := cellIndex d n (c - 2)
  have hpos : 0 < A.ncard := by
    change 0 < (cellIndex d n (c - 2)).ncard
    rw [Prelim.ncard_cellIndex (by omega)]
    positivity
  have hA := Set.finite_of_ncard_ne_zero hpos.ne'
  let X (j' : Fin d → ℤ) (ω : ℤ → ShellField d) :=
    vecNorm (observationVector M n e' obs z c (z + triadicLatticePoint n j') ω) ^ p
  let C := (A.ncard : ℝ) * S
  have hXm : Measurable (X j) :=
    (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable.comp hv).pow_const _)
  refine (hZ.const_mul C).mono' hXm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (vecNorm_nonneg _) _)]
  have he : C * observationTilt M n e' obs p z c ω = ∑ i ∈ hA.toFinset, X i ω := by
    change C * (latticeAverage z n (c - 2) (fun y ↦
      vecNorm (observationVector M n e' obs z c y ω) ^ p) / S) = _
    change (A.ncard : ℝ) * S * ((∑ᶠ i ∈ A, X i ω) / A.ncard / S) = _
    rw [finsum_mem_eq_finite_toFinset_sum _ hA]
    have hcard : (A.ncard : ℝ) ≠ 0 := (Nat.cast_pos.2 hpos).ne'
    have hS0 : S ≠ 0 := hS.ne'
    field_simp
  rw [he]
  exact Finset.single_le_sum (f := fun i ↦ X i ω) (fun i _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
    (hA.mem_toFinset.2 hj)

theorem band_row_integrable_matrix_power [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {P Q : Ω → Mat d} {r : ℝ} (hr : 0 < r) (hQ : Measurable Q)
    (hP : MemLp (fun ω ↦ matrixOperatorNorm (P ω - 1)) (ENNReal.ofReal r) μ)
    (hD : MemLp (fun ω ↦ matrixOperatorNorm (P ω - Q ω)) (ENNReal.ofReal r) μ) :
    Integrable (fun ω ↦ matrixOperatorNorm (Q ω) ^ r) μ := by
  let D := fun ω ↦ matrixOperatorNorm (P ω - Q ω)
  let X := fun ω ↦ matrixOperatorNorm (Q ω)
  have hX : MemLp X (ENNReal.ofReal r) μ := by
    refine ((memLp_const (1 : ℝ)).add (hP.add hD)).mono'
      (ShellField.continuous_matrixOperatorNorm.measurable.comp hQ).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
    have hrev : matrixOperatorNorm (Q ω - P ω) = D ω := by
      exact (by
        change matrixOperatorNorm (Q ω - P ω) = matrixOperatorNorm (P ω - Q ω)
        rw [← neg_sub, ← neg_one_smul ℝ, Algsuperdiff.Section3.Provider.Stream.matrixOperatorNorm_smul_real]
        norm_num)
    have h₁ := matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub (Q ω) (P ω)
    have h₂ := matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub (P ω) (1 : Mat d)
    rw [hrev] at h₁
    rw [matrixOperatorNorm_one] at h₂
    exact h₁.trans ((add_le_add h₂ (le_rfl (a := D ω))).trans_eq (by simp only [Pi.add_apply]; ring))
  simpa only [X, ENNReal.toReal_ofReal hr.le, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)] using
    hX.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top

end AZCondensed.Slopes
