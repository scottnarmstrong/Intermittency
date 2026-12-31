module

public import AnomalousScaling.Root.Moments.Centre
public import AnomalousScaling.Root.ExpA.Dilution
public import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Model.Basic.Elliptic
import AnomalousScaling.LocalStability.Defs.Field
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # Outside measurability of the far contribution -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

variable {d : ℕ}

private theorem expA_good_outside (M : ABKModel d) (V : Window d) :
    MeasurableSet[outsideSigma M V] {ω | Cutoff.LowerTailGood ω} := by
  apply (show MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0} ≤ outsideSigma M V from
    le_trans (le_sup_right : _ ≤ sigmaGT M V.scale) le_sup_left) _
  exact (MeasurableSpace.measurableSet_generateFrom
    (ae_iff.1 (Cutoff.ae_lowerTailGood M) : M.P.toMeasure {ω | Cutoff.LowerTailGood ω}ᶜ = 0)).of_compl

/-- The average of the difference of two cutoff fields is measurable outside the window
when both cutoffs are at or above its scale. -/
theorem measurable_rootCutoffDiff_average_outside (M : ABKModel d) (V : Window d)
    {i L : ℤ} (hi : V.scale ≤ i) (h : i ≤ L) (ν : ℝ) {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (hQb : Bornology.IsBounded Q) (a b : Fin d) :
    Measurable[outsideSigma M V] fun ω ↦ volumeAverageMat Q
      (fun z ↦ coeffField ν L ω z - coeffField ν i ω z) a b := by
  classical
  let G (ω : ℤ → ShellField d) := ∑ k ∈ Finset.Ioc i L, volumeAverage Q (fun y ↦ ω k y a b)
  have hG : Measurable[outsideSigma M V] G :=
    Finset.measurable_fun_sum _ fun k hk ↦ measurable_volumeAverage_shell_outsideSigma M V
      (hi.trans_lt (Finset.mem_Ioc.1 hk).1) hQ hQb a b
  have hEq : (fun ω ↦ volumeAverageMat Q (fun z ↦ coeffField ν L ω z - coeffField ν i ω z) a b) =
      fun ω ↦ if Cutoff.LowerTailGood ω then G ω else 0 := by
    funext ω
    by_cases hg : Cutoff.LowerTailGood ω
    · rw [ite_eq_left hg]
      have hDiff : (fun y ↦ (coeffField ν L ω y - coeffField ν i ω y) a b) =
          fun y ↦ ∑ k ∈ Finset.Ioc i L, ω k y a b := by
        funext y
        simp only [AnomalousScaling.LocalStability.coeffField_sub_coeffField hg h, Matrix.sum_apply]
      simp only [volumeAverageMat, volumeAverage, hDiff, G]
      rw [integral_finsetSum, Finset.mul_sum]
      intro k _
      have hc : Continuous (fun y ↦ ω k y) :=
        continuous_iff_continuousAt.2 fun y ↦ (ShellField.hasFDerivAt (ω k) y).continuousAt
      exact ((hc.matrix_elem a b).continuousOn.integrableOn_compact
        hQb.isCompact_closure).mono_set subset_closure
    · simp [coeffField, hg, volumeAverageMat, volumeAverage]
  rw [hEq]
  exact Measurable.ite (expA_good_outside M V) hG measurable_const

/-- The shift H_{Q,L} is measurable outside the window. -/
theorem measurable_rootCutoffShift_outside (M : ABKModel d) (V : Window d) (x : Vec d)
    {i : ℤ} (hi : V.scale ≤ i) (L : ℤ) (ν : ℝ) (a b : Fin d) :
    Measurable[outsideSigma M V] fun ω ↦ rootCutoffShift ν (V.rot : Mat d) x i L ω a b := by
  by_cases h : i ≤ L
  · have hQ := rotCube_isDomain V.rot.2 x i
    simpa only [rootCutoffShift, ite_eq_left h] using
      measurable_rootCutoffDiff_average_outside M V hi h ν hQ.1.measurableSet hQ.2.1 a b
  · simp only [rootCutoffShift, ite_eq_right h, Matrix.zero_apply]
    exact measurable_const

private theorem expA_measurable_coeff_closure (M : ABKModel d) (V : Window d) (ν : ℝ)
    (L : ℤ) {Q : Set (Vec d)} (hQ : IsOpen Q) (hfar : Disjoint Q (V.nbhd (rho2 d)))
    {y : Vec d} (hy : y ∈ closure Q) (a b : Fin d) :
    Measurable[outsideSigma M V] fun ω ↦ coeffField ν L ω y a b := by
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.1 hy
  let : MeasurableSpace (ℤ → ShellField d) := outsideSigma M V
  exact measurable_of_tendsto_metrizable
    (fun n ↦ measurable_coeffField_outsideSigma M ν V L
      (notMem_closure_nbhd_of_disjoint V hQ hfar (hz n)) a b)
    (tendsto_pi_nhds.2 fun ω ↦
      (((continuous_coeffField ν L ω).matrix_elem a b).continuousAt.tendsto.comp ht))

private theorem expA_shift_swap (ν : ℝ) (R : Mat d) (x : Vec d) (i L : ℤ)
    (ω : ℤ → ShellField d) (a b : Fin d) :
    rootCutoffShift ν R x i L ω a b + rootCutoffShift ν R x i L ω b a = 0 := by
  by_cases h : i ≤ L
  · have he : (fun z ↦ (coeffField ν L ω z - coeffField ν i ω z) b a) =
        fun z ↦ -(coeffField ν L ω z - coeffField ν i ω z) a b := by
      funext z
      simp only [Matrix.sub_apply]
      linarith only [coeffField_add_swap ν L ω z a b, coeffField_add_swap ν i ω z a b]
    simp only [rootCutoffShift, ite_eq_left h, volumeAverageMat, volumeAverage]
    rw [he, integral_neg, mul_neg, add_neg_cancel]
  · simp [rootCutoffShift, h]

/-- The shift H_{Q,L} is skew. -/
theorem rootCutoffShift_isSkew (ν : ℝ) (R : Mat d) (x : Vec d) (i L : ℤ)
    (ω : ℤ → ShellField d) : matTranspose (rootCutoffShift ν R x i L ω) =
      -rootCutoffShift ν R x i L ω := by
  ext a b
  exact eq_neg_of_add_eq_zero_left (expA_shift_swap ν R x i L ω b a)

/-- Uniform ellipticity of the adjusted field on any bounded observation set. -/
theorem rootAdjusted_elliptic_on {ν : ℝ} (hν : 0 < ν) (R : Mat d) (x : Vec d) (i L : ℤ)
    (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    IsUniformlyElliptic U (fun z ↦ coeffField ν L ω z - rootCutoffShift ν R x i L ω) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  have h : IsUniformlyElliptic U (fun x ↦ coeffField ν L ω x) :=
    coeffField_isUniformlyElliptic hν L ω hU
  have hskew : matTranspose (-rootCutoffShift ν R x i L ω) =
      -(-rootCutoffShift ν R x i L ω) := by
    change Matrix.transpose (-_) = _
    rw [Matrix.transpose_neg]
    exact congrArg Neg.neg (rootCutoffShift_isSkew ν R x i L ω)
  simpa only [← sub_eq_add_neg] using h.add_constant_skew hskew

/-- The far series in (e.root.dilution) is measurable outside the root window. -/
theorem measurable_farError_outside [NeZero d] (M : ABKModel d) (V : Window d)
    (x : Vec d) {i : ℤ} (hi : V.scale ≤ i) (L : ℤ) (s σ : ℝ) :
    Measurable[outsideSigma M V] fun ω ↦ farError V x i s
      (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu (V.rot : Mat d) x i L ω) σ := by
  let R : Mat d := V.rot
  have hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := V.rot.2
  let : MeasurableSpace (ℤ → ShellField d) := outsideSigma M V
  refine Measurable.pow_const (Measurable.tsum fun n ↦ Measurable.const_mul ?_ _) _
  have hf : (triadicSubcubes R x i (i - n)).Finite := by
    convert (finite_cellIndex d (i - n) i).image
      (fun z : Fin d → ℤ ↦ rotCube R (x + (3 : ℝ) ^ (i - n : ℤ) • fun a ↦ (z a : ℝ)) (i - n)) using 1
    ext Q
    simp only [triadicSubcubes, Set.mem_ofPred_eq, Set.mem_image, eq_comm]
  refine Measurable.biSup _ hf.countable fun Q hQ ↦ Measurable.iSup fun hn ↦ ?_
  obtain ⟨z, -, rfl⟩ := hQ
  let y := x + (3 : ℝ) ^ (i - n : ℤ) • fun a ↦ (z a : ℝ)
  let A := fun ω w ↦ coeffField M.nu L ω w - rootCutoffShift M.nu R x i L ω
  have hdom := rotCube_isDomain hR y (i - n)
  have hdisj : Disjoint (rotCube R y (i - n)) (V.nbhd (rho2 d)) :=
    Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hn)
  refine ENNReal.measurable_ofReal.comp (measurable_coarseJ_of (A := A) M.nu_pos
    (isOpenBoundedConvexDomain_rotCube hR y (i - n)) hdom.2.2
    (fun ω a b ↦ ((continuous_coeffField M.nu L ω).sub continuous_const).matrix_elem a b)
    (fun ω w a b ↦ ?_) (fun w hw a b ↦ ?_) σ)
  · change (coeffField M.nu L ω w a b - rootCutoffShift M.nu R x i L ω a b) +
        (coeffField M.nu L ω w b a - rootCutoffShift M.nu R x i L ω b a) = _
    linarith only [coeffField_add_swap M.nu L ω w a b, expA_shift_swap M.nu R x i L ω a b]
  · exact (expA_measurable_coeff_closure M V M.nu L hdom.1 hdisj hw a b).sub
      (measurable_rootCutoffShift_outside M V x hi L M.nu a b)

/-- The adjusted error of a far cube is measurable in the outside σ-algebra. -/
theorem measurable_rootAdjustedError_outside [NeZero d] (M : ABKModel d) (V : Window d)
    (x : Vec d) {i : ℤ} (hi : V.scale ≤ i) (L : ℤ) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    (hfar : ¬ V.IsNear (rotCube (V.rot : Mat d) x i)) :
    Measurable[outsideSigma M V] fun ω ↦ homogErrorS s (V.rot : Mat d) x i
      (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu (V.rot : Mat d) x i L ω) σ := by
  let R : Mat d := V.rot
  have hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := V.rot.2
  have hdisj : Disjoint (rotCube R x i) (V.nbhd (rho2 d)) :=
    Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hfar)
  let : MeasurableSpace (ℤ → ShellField d) := outsideSigma M V
  refine measurable_homogErrorS_of M.nu_pos hR x i
    (fun ω a b ↦ ((continuous_coeffField M.nu L ω).sub continuous_const).matrix_elem a b)
    (fun ω z a b ↦ ?_) (fun _ Q hQ z hz a b ↦ ?_)
    (rootAdjusted_elliptic M.nu_pos hR x i L) hs hσ
  · change (coeffField M.nu L ω z a b - rootCutoffShift M.nu R x i L ω a b) +
        (coeffField M.nu L ω z b a - rootCutoffShift M.nu R x i L ω b a) = _
    linarith only [coeffField_add_swap M.nu L ω z a b, expA_shift_swap M.nu R x i L ω a b]
  · have htop := (rotCube_isDomain hR x i).1
    have hsub : Q ⊆ rotCube R x i := by
      obtain ⟨j, hj, rfl⟩ := hQ
      exact perturb_subcube_subset R x (by omega) hj
    exact (expA_measurable_coeff_closure M V M.nu L htop hdisj (closure_mono hsub hz) a b).sub
      (measurable_rootCutoffShift_outside M V x hi L M.nu a b)

end AnomalousScaling.Root
