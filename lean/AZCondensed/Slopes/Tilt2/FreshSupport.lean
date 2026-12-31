module

public import AZCondensed.Frozen.Defs.freshPairMatrix
public import AZCondensed.Frozen.Defs.sigmaLE
import AZCondensed.Slopes.Tilt2.FreshTransport
import AZCondensed.Slopes.SecondRemainder.FreshMeasurable
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Model.Law.Completion

/-! # The finite shell band read by a fresh matrix. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AZCondensed.Slopes

variable {d : ℕ}

private theorem tilt_fresh_congr_band (M : ABKModel d) (x z : Vec d) (m L : ℤ)
    (hLm : L ≤ m) {ω ω' : ℤ → ShellField d}
    (h : ∀ k ∈ Set.Ioc L m, ω k = ω' k) :
    freshPairMatrix M x z m L ω = freshPairMatrix M x z m L ω' := by
  let g := (m - L).toNat
  have hL : m - (g : ℤ) = L := by
    rw [Int.toNat_of_nonneg (sub_nonneg.2 hLm)]
    omega
  have he : ShellField.sum (Finset.Ioc (m - (g : ℤ)) m) ω =
      ShellField.sum (Finset.Ioc (m - (g : ℤ)) m) ω' := by
    apply ShellField.ext
    intro y
    simp only [ShellField.sum_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [h k (by simpa only [hL, Finset.mem_Ioc, Set.mem_Ioc] using hk)]
  have hs (ξ : Vec d) :
      freshSolutionZeroTrace M x m g ω ξ = freshSolutionZeroTrace M x m g ω' ξ := by
    unfold freshSolutionZeroTrace
    dsimp only
    congr 1
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun y ↦ by rw [he]
  have hT : freshTensor M x m g ω = freshTensor M x m g ω' := by
    funext y i j
    unfold freshTensor
    rw [hs]
  exact congrArg (fun T ↦ 1 + volumeAverageMat (cube z (L - 2)) T) hT

/-- A fresh pair matrix is measurable in the shells with indices in `(L,m]`. -/
theorem freshPairMatrix_measurable_band (M : ABKModel d) (x z : Vec d) (m L : ℤ)
    (hLm : L ≤ m) (hsub : cube z (L - 2) ⊆ cube x m) :
    Measurable[Cutoff.shellIndexSigma (Set.Ioc L m)] (freshPairMatrix M x z m L) := by
  have hsub₀ : cube (z - x) (L - 2) ⊆ cube (0 : Vec d) m := by
    intro y hy
    have hz : y + x ∈ cube z (L - 2) := Prelim.mem_cube_iff_coord.2 fun i ↦ by
      have h := Prelim.mem_cube_iff_coord.1 hy i
      simpa only [Pi.add_apply, Pi.sub_apply, show y i + x i - z i = y i - (z i - x i) by ring] using h
    apply Prelim.mem_cube_iff_coord.2
    intro i
    simpa only [Pi.add_apply, Pi.zero_apply, add_sub_cancel_right, sub_zero] using
      Prelim.mem_cube_iff_coord.1 (hsub hz) i
  have hmeas : Measurable (freshPairMatrix M x z m L) := by
    have he (ω : ℤ → ShellField d) : freshPairMatrix M x z m L ω =
        freshPairMatrix M 0 (z - x) m L (ShellField.translateSequence x ω) := by
      simpa only [zero_add, sub_add_cancel] using freshPairMatrix_shift M x 0 (z - x) m L hsub₀ ω
    rw [funext he]
    exact (measurable_freshPairMatrix_centered M (z - x) m L hsub₀).comp
      (ShellField.measurable_translateSequence x)
  classical
  let cut (ω : ℤ → ShellField d) (k : ℤ) :=
    if k ∈ Set.Ioc L m then ω k else ShellField.zero d
  have hcut : Measurable[Cutoff.shellIndexSigma (Set.Ioc L m)] cut := by
    let mΩ := Cutoff.shellIndexSigma (d := d) (Set.Ioc L m)
    have hcoord (k : ℤ) : Measurable[mΩ] (fun ω ↦ cut ω k) := by
      by_cases hk : k ∈ Set.Ioc L m
      · simpa only [cut, hk, ite_true] using Cutoff.measurable_shellCoordinate_shellIndexSigma (d := d) hk
      · have hzero : Measurable[mΩ] (fun _ : ℤ → ShellField d ↦ ShellField.zero d) := measurable_const
        simpa only [cut, hk, ite_false] using hzero
    let _ : MeasurableSpace (ℤ → ShellField d) := mΩ
    exact (measurable_pi_iff.mpr hcoord :
      @Measurable _ _ mΩ MeasurableSpace.pi cut)
  have he (ω : ℤ → ShellField d) : freshPairMatrix M x z m L ω = freshPairMatrix M x z m L (cut ω) :=
    tilt_fresh_congr_band M x z m L hLm (fun k hk ↦ by simp only [cut, hk, ite_true])
  rw [funext he]
  exact hmeas.comp hcut

/-- Measurability in whole shells is monotone in the index set. -/
theorem tilt_shellIndexSigma_mono {I J : Set ℤ} (h : I ⊆ J) :
    Cutoff.shellIndexSigma (d := d) I ≤ Cutoff.shellIndexSigma J := by
  unfold Cutoff.shellIndexSigma Algsuperdiff.Probability.indexSigma
  exact iSup₂_le fun k hk ↦ le_iSup_of_le k
    (le_iSup (fun _ : k ∈ J ↦ MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance)
      (h hk))

/-- A fresh shell band above a past cutoff is independent of every observable
measurable in the ambient completion of that past. -/
theorem tilt_indep_upper_band_past (M : ABKModel d) {L : ℤ}
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {X : (ℤ → ShellField d) → E} {Y : (ℤ → ShellField d) → F}
    (hX : Measurable[Cutoff.shellIndexSigma (Set.Ioi L)] X)
    (hY : Measurable[sigmaLE M L] Y) :
    IndepFun X Y M.P.toMeasure := by
  have hind := Cutoff.indep_shellIndexSigma_of_disjoint M
    (I := Set.Ioi L) (J := Set.Iic L)
    (Set.disjoint_left.2 fun k hi hj ↦ (not_le_of_gt (show L < k from hi)) (show k ≤ L from hj))
  exact indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (indep_ambientCompletion hind) (hX.comap_le.trans le_sup_left))
    hY.comap_le

/-- Finite matrix-vector multiplication preserves ambient a.e. measurability. -/
theorem tilt_aemeasurable_transpose_mulVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → Mat d} {v : Ω → Vec d} (hA : AEMeasurable A μ) (hv : AEMeasurable v μ) :
    AEMeasurable (fun ω ↦ matVecMul (matTranspose (A ω)) (v ω)) μ := by
  apply aemeasurable_pi_iff.2
  intro i
  change AEMeasurable (fun ω ↦ ∑ j : Fin d, A ω j i * v ω j) μ
  have he : (fun ω ↦ ∑ j : Fin d, A ω j i * v ω j) =
      ∑ j : Fin d, (fun ω ↦ A ω j i * v ω j) := by
    funext ω
    rw [Finset.sum_apply]
  rw [he]
  exact Finset.aemeasurable_sum (Finset.univ : Finset (Fin d)) (f := fun j ω ↦ A ω j i * v ω j)
      (fun j _ ↦ ((measurable_pi_apply i).comp_aemeasurable
        ((measurable_pi_apply j).comp_aemeasurable hA)).mul ((measurable_pi_apply j).comp_aemeasurable hv))

end AZCondensed.Slopes
